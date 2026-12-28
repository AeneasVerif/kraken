use std::env;
use std::fs;
use std::path::PathBuf;

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let link_dir = manifest_dir.join("link");

    for script in ["bao1x.x", "bao1x_sram.x"] {
        let src = link_dir.join(script);
        println!("cargo:rerun-if-changed={}", src.display());
        fs::copy(&src, out_dir.join(script)).expect("failed to copy linker script to OUT_DIR");
    }

    println!("cargo:rustc-link-search={}", out_dir.display());
    println!("cargo:rerun-if-env-changed=CARGO_CFG_TARGET_ARCH");
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_SRAM_BOOT");

    if env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("riscv32") {
        let script = if env::var("CARGO_FEATURE_SRAM_BOOT").is_ok() {
            "bao1x_sram.x"
        } else {
            "bao1x.x"
        };
        println!("cargo:rustc-link-arg=-T{script}");
    }
}
