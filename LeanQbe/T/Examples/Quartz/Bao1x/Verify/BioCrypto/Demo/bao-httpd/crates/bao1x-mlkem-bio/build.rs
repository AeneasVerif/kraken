use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

const BLOBS: &[&str] = &[
    "baoweb_2k1p_768_c0.bin",
    "baoweb_2k1p_768_c1.bin",
    "baoweb_2k1p_768_c2.bin",
];

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let local_blobs = manifest_dir.join("blobs");

    if BLOBS.iter().all(|b| local_blobs.join(b).is_file()) {
        for b in BLOBS {
            let src = local_blobs.join(b);
            println!("cargo:rerun-if-changed={}", src.display());
            fs::copy(&src, out_dir.join(b)).expect("failed to copy local ML-KEM BIO blob");
        }
        return;
    }

    let script = manifest_dir.join("../../tools/build_bio_blobs.py");
    let status = Command::new("python3")
        .arg(&script)
        .args(["--family", "mlkem", "--out-dir"])
        .arg(&out_dir)
        .arg("--cargo-rerun")
        .status()
        .expect("failed to invoke python3 tools/build_bio_blobs.py");
    assert!(status.success(), "build_bio_blobs.py --family mlkem failed");
}
