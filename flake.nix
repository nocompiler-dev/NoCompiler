{
  description = "NoCompiler CLI and Rust/Lean development shell";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";

  inputs.rust-overlay = {
    url = "github:oxalica/rust-overlay";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs = { self, nixpkgs, rust-overlay }:
    let
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-linux"
      ];
      forEachSystem = f: nixpkgs.lib.genAttrs systems (system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ rust-overlay.overlays.default ];
          };
          rust = pkgs.rust-bin.stable.latest.minimal.override {
            extensions = [ "clippy" "rustfmt" ];
          };
        in
        f { inherit system pkgs rust; });
    in
    {
      packages = forEachSystem ({ pkgs, rust, ... }:
        let
          rustPlatform = pkgs.makeRustPlatform {
            cargo = rust;
            rustc = rust;
          };
          manifest = builtins.fromTOML (builtins.readFile ./Cargo.toml);
          # The listing test expects fewer than 1,000 functions in true.
          # By default, true is a symlink to the entire coreutils executable.
          coreutils = pkgs.coreutils.override { singleBinary = false; };
          nocompiler = rustPlatform.buildRustPackage {
            pname = "nocompiler";
            version = manifest.workspace.package.version;
            src = ./.;
            cargoLock.lockFile = ./Cargo.lock;
            cargoBuildFlags = [ "-p" "nocompiler-cli" ];
            cargoTestFlags = [ "-p" "nocompiler-cli" ];

            # The sandbox lacks /bin/true, and stdenv's Bash lacks completion builtins.
            preCheck = ''
              export PATH="${pkgs.bashInteractive}/bin:$PATH"
              substituteInPlace crates/nocompiler-cli/tests/analyze.rs \
                --replace-fail /bin/true "${coreutils}/bin/true"
            '';

            meta = {
              mainProgram = "nocompiler";
              license = pkgs.lib.licenses.asl20;
              platforms = systems;
            };
          };
        in
        {
          inherit nocompiler;
          default = nocompiler;
        });

      devShells = forEachSystem ({ system, pkgs, rust }:
        {
          default = pkgs.mkShell {
            packages = with pkgs; [
              self.packages.${system}.nocompiler
              rust
              elan
              llvmPackages.clang-unwrapped
              llvmPackages.lld

              # Download, checksum and extraction tools used by install.sh.
              curl
              coreutils
              gnugrep
              gnused
              gnutar
              gzip
              git
              zstd
            ];

            ELAN_TOOLCHAIN = pkgs.lib.removeSuffix "\n" (builtins.readFile ./lean/lean-toolchain);
            shellHook = ''
              export NOCOMPILER_ROOT="$(git rev-parse --show-toplevel)"
            '';
          };
        });
    };
}
