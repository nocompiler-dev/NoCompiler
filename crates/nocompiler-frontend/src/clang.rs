use crate::{Result, build, llvm, target::Target};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(clap::Args)]
pub struct ClangArgs {
    /// C or C++ translation unit; repeat for several. Clang selects the language by
    /// file extension. The units are linked into one LLVM module.
    #[arg(long, required = true)]
    pub source: Vec<PathBuf>,
    /// An object or archive to link into the checked image, such as a C library built
    /// for the checked profile. Its functions need contracts (`--extern-contracts`).
    #[arg(long = "link", value_name = "FILE")]
    pub link: Vec<PathBuf>,
    /// The C/C++ compiler.
    #[arg(long, default_value = "clang")]
    compiler: PathBuf,
    /// Add a header search directory.
    #[arg(short = 'I', value_name = "DIR")]
    include: Vec<PathBuf>,
    /// Define a preprocessor macro.
    #[arg(short = 'D', value_name = "MACRO")]
    define: Vec<String>,
    /// Thumb: memory-mapped device blocks, one `NAME BASE SIZE rw|ro` line each (`#` comments).
    /// A function that forms an address inside a block with `movw`/`movt` (or calls one that
    /// does) is lent the whole block by its contract; the checker checks each access against it.
    #[arg(long = "device-regions", value_name = "FILE")]
    pub device_regions: Option<PathBuf>,
    /// Clang optimization level: `1`, `2`, `3`, `s` (size, as most firmware is built) or `z`.
    /// `s` and `z` mark the functions `optsize`/`minsize`, which the backend also honours.
    #[arg(long = "opt-level", value_name = "LEVEL", default_value = "2",
          value_parser = ["1", "2", "3", "s", "z"])]
    pub opt_level: String,
}

pub fn compile(args: &ClangArgs, debug: bool, dir: &Path, target: Target) -> Result<build::Build> {
    let (_, sysroot, llvm_bin) = build::toolchain()?;
    let version = build::output(Command::new(&args.compiler).arg("--version"))?;
    let ir = dir.join("clang.ll");
    let mut units = vec![];
    for (index, source) in args.source.iter().enumerate() {
        let unit = if args.source.len() == 1 {
            ir.clone()
        } else {
            dir.join(format!("clang-{index}.ll"))
        };
        compile_unit(args, debug, source, &unit, target)?;
        units.push(unit);
    }
    if units.len() > 1 {
        build::output(
            Command::new(llvm_bin.join("llvm-link"))
                .arg("-S")
                .arg("-o")
                .arg(&ir)
                .args(&units),
        )?;
    }

    let assembly = dir.join("clang.s");
    let object = dir.join("clang.o");
    // Use the same backend and options as post-allocation hint capture.
    // The checker compares the selected assembly against the linked ELF.
    for (kind, path) in [("asm", &assembly), ("obj", &object)] {
        build::output(
            Command::new(llvm_bin.join("llc"))
                .args(["-O3", "--asm-verbose=false"])
                .args(target.llc_flags())
                .arg(format!("--filetype={kind}"))
                .arg("-o")
                .arg(path)
                .arg(&ir),
        )?;
    }
    let image = dir.join("linked.elf");
    build::output(
        Command::new(llvm_bin.join("rust-lld"))
            .args(["-flavor", "gnu"])
            .args(target.lld_flags())
            .arg("-o")
            .arg(&image)
            .arg(object)
            .args(&args.link),
    )?;
    let mut assembly = fs::read_to_string(assembly)?;
    let mut data = BTreeMap::new();
    if target == Target::Thumb {
        let nm = build::output(
            Command::new(llvm_bin.join("llvm-nm"))
                .args(["--defined-only", "--print-size", "--format=posix"])
                .arg(&image),
        )?;
        let globals = crate::thumb_data::data_symbols(&nm);
        let devices = match &args.device_regions {
            Some(path) => crate::thumb_data::device_regions(&fs::read_to_string(path)?)?,
            None => Vec::new(),
        };
        let (resolved, uses) = crate::thumb_data::resolve(&assembly, &globals, &devices);
        data = crate::thumb_data::reached(&uses, &crate::thumb_data::calls(&resolved));
        assembly = resolved;
    }
    Ok(build::Build {
        assembly,
        data,
        noreturn: crate::llvm_ir::noreturn_functions(&sysroot, &fs::read_to_string(&ir)?)?,
        dependencies: Default::default(),
        annotations: crate::llvm_ir::function_annotations(&sysroot, &fs::read_to_string(&ir)?)?,
        symbols: build::symbols(&llvm_bin, &image)?,
        llvm_hints: llvm::capture(&sysroot, &llvm_bin, &ir, dir, target)?,
        image,
        version: version.lines().next().unwrap_or_default().into(),
        target_triple: target.clang_target().into(),
    })
}

/// Compile one translation unit to optimized LLVM IR in the checked profile.
fn compile_unit(
    args: &ClangArgs,
    debug: bool,
    source: &Path,
    ir: &Path,
    target: Target,
) -> Result<()> {
    let mut clang = Command::new(&args.compiler);
    clang
        .args(["-target", target.clang_target()])
        .args(target.clang_arch_flags())
        .args([
            "-ffreestanding",
            "-fno-pic",
            // A switch lowered to a table is a computed jump, outside the checked profile
            // (S1); branch trees are checked like any other conditional code.
            "-fno-jump-tables",
            "-S",
            "-emit-llvm",
            "-fno-discard-value-names",
        ]);
    clang.arg(format!("-O{}", args.opt_level));
    // Debug information describes the parameters' C types; it does not change the code.
    let _ = debug;
    clang.arg("-g");
    for path in &args.include {
        clang.arg("-I").arg(path);
    }
    for definition in &args.define {
        clang.arg("-D").arg(definition);
    }
    build::output(clang.arg("-o").arg(ir).arg("--").arg(source))?;
    Ok(())
}
