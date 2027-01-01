"""Replay Lean from source and optionally compare the measured AArch64 ELF."""
import hashlib
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean"
REPORTS = {
    "Heap": ("push_equiv", "pop_equiv"),
    "Select": ("quad_pop", "insert_same", "extract_same"),
    "Search": ("total_equiv", "london_equiv", "improve", "trace_word"),
    "PopSteps": (), "PopMemory": (), "PopBinary": ("binary_loop",),
    "PopQuad": ("quad_loop",), "PopEntry": (),
    "PopEquiv": ("pop_total", "pop_equiv"),
    "PushSteps": (), "PushLoop": ("bin_loop", "four_loop"),
    "PushEquiv": ("push_total", "push_equiv"),
    "RelaxSteps": (), "RelaxEquiv": ("relax_total", "relax_equiv"),
    "RelaxPush": ("insert_after_relax",),
    "CSRSteps": (), "CSREquiv": ("edge_total", "edge_equiv", "row_total", "row_equiv",
                                  "advance_total", "advance_equiv"),
    "TableSteps": (), "TableEquiv": ("readback", "init_total", "init_equiv", "stale_total", "stale_equiv",
                                      "event_total", "event_equiv", "path_total", "path_equiv",
                                      "output_total", "output_equiv"),
    "Boundary": ("output_partial", "observed_word", "init_obstruction", "retained_source"),
    "ScratchProof": ("NoCompiler.ISA.AArch64.Rel.scratch_empty_iff",
                     "NoCompiler.ISA.AArch64.Rel.Obs.EqScratch.protectedByte",
                     "NoCompiler.ISA.AArch64.Rel.PartialEquivWithScratch.continueWith",
                     "London.Pop.paired", "London.Pop.pop_scratch", "London.Tables.init_scratch"),
    "RelaxScratch": ("insert_scratch", "London.Relax.Result.protected_bytes", "skip_scratch"),
    "CSRJoin": ("join", "inserted", "skipped", "after_insert", "last_skip", "last_insert"),
    "CSRLoop": ("London.CSR.Access.entry", "preserve_records", "round_inv",
                "repair_inv", "load_inv", "rows_equiv"),
    "CSRRow": ("row_scratch",),
    "CSRSplit": ("split_run",),
    "CSRWhole": ("split_round", "decompose"),
    "CSRContract": ("whole_row", "common_row"),
    "CSRBack": ("row_pop", "back_total", "row_back"),
    "CSRRegion": ("region_pop", "common_region", "back_read", "region_split", "region_equiv"),
    "FilterSteps": (), "Query": ("goal_of_obligations",),
    "QueryLoop": ("row_ok", "header_ok"), "QueryPop": ("pop_ok",),
    "QueryFilter": ("filter_ok",), "QueryInit": ("init_ok",),
    "ResultBase": (), "ResultSteps": (), "QueryFinal": ("result_ok", "final_equiv", "completed"),
    "Machine": ("selector_total", "selector_refines", "short_total", "short_refines"),
}


def check_elf(path, digest, images):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected ELF {path}")
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    words = {}
    for module, name in images:
        source = (HERE / f"{module}.lean").read_text()
        match = re.search(rf"def {name} : Code := ⟨(0x[0-9a-f]+), #\[([^\]]+)\]⟩", source)
        pc = int(match[1], 16)
        code = b"".join(struct.pack("<I", int(w, 16))
                        for w in re.findall(r"0x([a-f0-9]+)#32", match[2]))
        if module == "TableSteps":
            extension = re.search(
                rf"def {name} : Code := ⟨Tables\.{name}\.base, Tables\.{name}\.words \+\+\s*#\[([^\]]+)\]⟩",
                (HERE / "Query.lean").read_text())
            tail = re.findall(r"0x([a-f0-9]+)#32", extension[1]) if extension else []
            if pc + len(code) != 0x225b38 or len(tail) != 4:
                raise ValueError(f"Unexpected result sequence for {name}")
            code += b"".join(struct.pack("<I", int(w, 16)) for w in tail)
        offsets = []
        for i in range(count):
            kind, flags, off, va, _, size = struct.unpack_from("<IIQQQQ", data, phoff + i*stride)
            if kind == 1 and flags & 1 and va <= pc and pc+len(code) <= va+size:
                offsets.append(off + pc - va)
        if not code or len(offsets) != 1 or data[offsets[0]:offsets[0]+len(code)] != code:
            raise ValueError(f"{name} differs from executable segment")
        words.update({pc+i: code[i:i+4] for i in range(0, len(code), 4)})
        print(f"{module}.{name} matches {path.name} at {pc:#x} ({len(code)} bytes)")
    return words


def audit_sites(original, patched):
    # Source inventory only. A decode site alone says nothing about reachability.
    changed = {pc for pc in original if original[pc] != patched[pc]}
    padding = set(range(0x2258f0, 0x225900, 4)) | set(range(0x225a74, 0x225a84, 4))
    if len(changed) != 87 or any(patched[pc] != bytes(4) for pc in padding):
        raise ValueError("Unexpected diff or padding")
    for names, skip in [("orig|rust|left", set()), ("opt|packed|right", padding)]:
        pattern = rf"instrAt (?:{names}) (0x[0-9a-f]+) ="
        sites = {int(m, 16) for module in REPORTS
                 for m in re.findall(pattern, (HERE / f"{module}.lean").read_text())}
        if changed - sites != skip:
            raise ValueError(f"Review decode sites for {names}: {changed - sites}")
    print("87 changed words, 87 original and 79 patched decode sites, 8 padding words")


def replay(tmp):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(tmp), str(LEAN / ".lake/build/lib/lean")])
    for module, names in REPORTS.items():
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", "-o", tmp / f"{module}.olean", f"{module}.lean"],
            cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        ns = {"Boundary": "Tables", "TableEquiv": "Tables", "Machine": "QuadISA"}.get(
            module, next((p for p in ("Pop", "Push", "Relax", "CSR", "Query") if module.startswith(p)), "Quad"))
        for name in names:
            theorem = name if "." in name else f"London.{ns}.{name}"
            label = re.escape(f"'{theorem}' depends on axioms: ")
            report = re.search(label + r"\[([^\]]*)\]", result.stdout)
            if not report or set(re.split(r",\s*", report[1])) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"Unexpected dependencies for {module}.{name}")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("Usage: python3 verify.py [path/to/quad]")
    if len(sys.argv) == 2:
        quad = Path(sys.argv[1])
        patched = check_elf(quad, "034548c4dbd34b6d8e5cef3f8ef3e3a1d9c42d2727936e256bc4f016fd0d6b1b",
                  [("Machine", "code2"), ("Machine", "code4"), ("PopSteps", "opt"),
                   ("PushSteps", "right"), ("RelaxSteps", "packed"),
                   ("CSRSteps", "packed"), ("TableSteps", "packed")])
        original = check_elf(quad.with_name("a-rust"),
                  "21e028275e8b85753119e9a842897ab10dd96fff71855697ea8336904d50a1e6",
                  [("PopSteps", "orig"), ("PushSteps", "left"), ("RelaxSteps", "rust"),
                   ("CSRSteps", "rust"), ("TableSteps", "rust")])
        audit_sites(original, patched)
    else:
        print("Lean only, no ELF supplied")
    os.environ["ELAN_TOOLCHAIN"] = (LEAN / "lean-toolchain").read_text().strip()
    with tempfile.TemporaryDirectory() as folder:
        replay(Path(folder))
