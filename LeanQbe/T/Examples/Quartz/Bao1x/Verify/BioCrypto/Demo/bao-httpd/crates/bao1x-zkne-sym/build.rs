use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

const BLOB: &str = "ghash_shoup22_dma_c3.bin";

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let local_blob = manifest_dir.join("blobs").join(BLOB);

    if local_blob.is_file() {
        println!("cargo:rerun-if-changed={}", local_blob.display());
        fs::copy(&local_blob, out_dir.join(BLOB)).expect("failed to copy local GHASH BIO blob");
        return;
    }

    let script = manifest_dir.join("../../tools/build_bio_blobs.py");
    let status = Command::new("python3")
        .arg(&script)
        .args(["--family", "ghash", "--out-dir"])
        .arg(&out_dir)
        .arg("--cargo-rerun")
        .status()
        .expect("failed to invoke python3 tools/build_bio_blobs.py");
    assert!(status.success(), "build_bio_blobs.py --family ghash failed");
}
