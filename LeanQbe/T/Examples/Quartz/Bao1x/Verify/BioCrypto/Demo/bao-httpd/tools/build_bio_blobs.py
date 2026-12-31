#!/usr/bin/env python3
"""Assemble the 7 BaoWeb BIO RV32IMC binaries directly from canonical leanqbe `.S` sources.

Reuses the exact `assemble_from_source` ELF32 relocator and pinned SHA-256 manifests from
`scripts/check_bao1x_bio_{p256,pqc,ghash}_sha256.py` so zero opaque `.bin` blobs are checked
into git while preserving 100% byte-for-byte parity with the Lean formal verification pins.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path


def find_leanqbe_root(start: Path) -> Path | None:
    cur = start.resolve()
    for parent in (cur, *cur.parents):
        if (
            (parent / "scripts" / "check_bao1x_bio_p256_sha256.py").is_file()
            and (parent / "LeanQbe" / "T" / "Examples" / "Quartz" / "Bao1x" / "Bio" / "Firmware").is_dir()
        ):
            return parent
    return None


def _emit_rerun(path: Path, cargo_rerun: bool) -> None:
    if cargo_rerun:
        print(f"cargo:rerun-if-changed={path}")


def _write_verified(out_dir: Path, name: str, image: bytes, expected_sha256: str) -> None:
    got = hashlib.sha256(image).hexdigest()
    if got != expected_sha256:
        raise RuntimeError(
            f"SHA-256 mismatch for {name}: got {got}, expected {expected_sha256}"
        )
    out_dir.mkdir(parents=True, exist_ok=True)
    dst = out_dir / name
    if not dst.is_file() or dst.read_bytes() != image:
        dst.write_bytes(image)


def build_p256(root: Path, out_dir: Path, cargo_rerun: bool) -> None:
    from check_bao1x_bio_p256_sha256 import assemble_from_source  # type: ignore

    fw_dir = root / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P256"
    manifest_path = fw_dir / "bao1x_p256_manifest.json"
    _emit_rerun(manifest_path, cargo_rerun)
    manifest = json.loads(manifest_path.read_text())

    wanted = {"p256_3core_c0.bin", "p256_3core_c1.bin", "p256_3core_c2.bin"}
    built: set[str] = set()
    for target in manifest.get("targets", {}).values():
        for inc_rel in target.get("includes", {}):
            inc_path = fw_dir / inc_rel
            if inc_path.is_file():
                _emit_rerun(inc_path, cargo_rerun)
        for entry in target.get("binaries", []):
            bin_name = entry.get("bin")
            if bin_name not in wanted:
                continue
            asm_path = fw_dir / entry["source"]
            _emit_rerun(asm_path, cargo_rerun)
            has_rodata = int(entry.get("rodata_bytes", 0)) > 0
            _, _, _, _, image, _ = assemble_from_source(
                asm_path, fw_dir, has_rodata=has_rodata, rodata_align=4
            )
            _write_verified(out_dir, bin_name, image, entry["bin_sha256"])
            built.add(bin_name)
    if built != wanted:
        raise RuntimeError(f"Missing P256 entries in manifest: {sorted(wanted - built)}")


def build_mlkem(root: Path, out_dir: Path, cargo_rerun: bool) -> None:
    from check_bao1x_bio_pqc_sha256 import assemble_from_source  # type: ignore

    fw_dir = root / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Pqc"
    manifest_path = fw_dir / "bao1x_pqc_manifest_mlkem_baoweb_2k1p.json"
    _emit_rerun(manifest_path, cargo_rerun)
    manifest = json.loads(manifest_path.read_text())

    wanted = {"baoweb_2k1p_768_c0.bin", "baoweb_2k1p_768_c1.bin", "baoweb_2k1p_768_c2.bin"}
    built: set[str] = set()
    for target in manifest.get("targets", {}).values():
        for entry in target.get("binaries", []):
            bin_name = entry.get("bin")
            if bin_name not in wanted:
                continue
            asm_path = fw_dir / entry["source"]
            _emit_rerun(asm_path, cargo_rerun)
            defs = list(entry.get("preprocessor_defs", []))
            _, _, _, _, image, _ = assemble_from_source(asm_path, defs, rodata_align=4)
            _write_verified(out_dir, bin_name, image, entry["bin_sha256"])
            built.add(bin_name)
    if built != wanted:
        raise RuntimeError(f"Missing ML-KEM entries in manifest: {sorted(wanted - built)}")


def build_ghash(root: Path, out_dir: Path, cargo_rerun: bool) -> None:
    from check_bao1x_bio_pqc_sha256 import assemble_from_source  # type: ignore

    fw_dir = root / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/Ghash"
    manifest_path = fw_dir / "bao1x_ghash_manifest.json"
    _emit_rerun(manifest_path, cargo_rerun)
    manifest = json.loads(manifest_path.read_text())

    entry = manifest["binaries"][0]
    asm_path = fw_dir / entry["source"]
    _emit_rerun(asm_path, cargo_rerun)
    _, _, _, _, image, _ = assemble_from_source(asm_path, [], rodata_align=4)
    _write_verified(out_dir, entry["bin"], image, entry["bin_sha256"])


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build BaoWeb BIO blobs from leanqbe .S sources")
    ap.add_argument("--family", choices=("p256", "mlkem", "ghash", "all"), required=True)
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--cargo-rerun", action="store_true")
    args = ap.parse_args(argv)

    root = find_leanqbe_root(Path(__file__).parent)
    if root is None:
        print("ERROR: leanqbe repository root not found above build_bio_blobs.py", file=sys.stderr)
        return 2

    scripts_dir = str(root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)

    _emit_rerun(Path(__file__).resolve(), args.cargo_rerun)
    if args.family in ("p256", "all"):
        build_p256(root, args.out_dir, args.cargo_rerun)
    if args.family in ("mlkem", "all"):
        build_mlkem(root, args.out_dir, args.cargo_rerun)
    if args.family in ("ghash", "all"):
        build_ghash(root, args.out_dir, args.cargo_rerun)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
