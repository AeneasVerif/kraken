#!/usr/bin/env python3
"""Prepare Arm's A64 ASL for KrakenASL: fetch, verify, bundle, slice, check.

Arm's machine-readable release may not be redistributed, so nothing this
script produces is committed: everything lands in `bugfinders/KrakenASL/.cache/` and
`bugfinders/KrakenASL/Generated/` (both git-ignored). The steps:

1. Find the three pinned tarballs in `$KRAKEN_ASL_DIR`, or download them from
   Arm's site into the cache, and check their SHA-256 (`RELEASE` below).
2. Clone herdtools7 at the pinned commit (BSD-3-Clause `asllib`) and build
   `aslref` and our tools (`ocaml/`: the slicer and the lowering) with dune.
3. Bundle the XML into ASL with herdtools7's `bundler.py`.
4. Slice: keep what the roots reach (`roots.txt`, and `extra-roots.txt` for
   what our replacements call), leave out what we replace
   (`replaced.txt`, defined in `asl/replacements.asl`), stub what we cut
   (`cuts.txt`).
5. Type-check the slice strictly with `aslref`, and check its `recurselimit`s, which the
   lowering ignores, against the pinned ones (`check-recurselimit.py --pin`).
6. Lower it to Lean (`bugfinders/KrakenASL/Generated/Spec.lean`), and write each class's encodings
   from the instruction XML (`Generated/Encodings.lean`, by `encodings.py`).

Usage: bugfinders/KrakenASL/translate/prepare.py [--offline]
"""

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
KRAKEN_ASL = HERE.parent
CACHE = KRAKEN_ASL / ".cache"

BASE_URL = "https://developer.arm.com/-/cdn-downloads/permalink"
RELEASE = "2026-12_na"
TARBALLS = {
    "isa": (
        "Exploration-Tools-A64-ISA/ISA_A64",
        f"ISA_A64_xml_A_profile-{RELEASE}.tar.gz",
        "a056287cab4c8d0482e1521b8e4a768d59fbccab375d2e80e1f8459c6f389fd8",
    ),
    "sysreg": (
        "Exploration-Tools-Arm-Architecture-System-Registers/SysReg",
        f"SysReg_xml_A_profile-{RELEASE}.tar.gz",
        "751f04d74c98d3f38a05218568c6a5c199ca3e6af27791a446b3fa9bc67e4611",
    ),
    "features": (
        "Exploration-Tools-Arm-Architecture-Features/AARCHMRS",
        f"AARCHMRS_A_profile-{RELEASE}.tar.gz",
        "a1c8c7b39d72b7b942f5733219b2cafb0a5fb6b46ce67c7c0d3bdfc18a984014",
    ),
}

HERDTOOLS_URL = "https://github.com/herd/herdtools7.git"
HERDTOOLS_COMMIT = "ec1267466"

# Features the release's pseudocode tests but `Features.json` does not list.
EXTRA_FEATURES = ["FEAT_GCIE", "FEAT_GCIE_LEGACY"]

# How herdtools7's bundler represents registers whose fields depend on a
# condition; herdtools7's own lists (its asl-pseudocode Makefile).
BUNDLER_REG_OPTIONS = {
    "--allow-optional-fields-for": "CONTEXTIDR,EDVIDSR,MPAM0_EL1,MPAM1_EL1,MPAM2_EL2,MPAM3_EL3,"
    "MPAMHCR_EL2,MPAMSM_EL1,PAR_EL1,PMCNTENSET_EL0,PMINTENSET_EL1,PMCR_EL0,TFSRE0_EL1,"
    "TFSR_EL1,TFSR_EL2,TFSR_EL3,TCR2_EL2,TCR2MASK_EL2,TTBCR,TTBR0,TTBR0_EL1,TTBR0_EL2,"
    "TTBR0_EL3,TTBR1,TTBR1_EL1,TTBR1_EL2,VSESR_EL2,VSTTBR_EL2,VTTBR_EL2",
    "--allow-moving-fields-for": "CPTR_EL2,CPTRMASK_EL2,TCR_EL2,TCRMASK_EL2",
    "--allow-included-fields-for": "PAR,RGSR_EL1,TRBDEVID1,MPAMIDR_EL1",
    "--ignored-regs": "ERRGSR<m>,CNTVOFF<n>,TRBMPAM_EL1",
    "--do-not-generate-variables-for": "ERRIRQCR<m>,SVCR",
}


def run(*cmd, cwd=None, out=None):
    """Run a command, failing loudly; return its stdout if `out` is None."""
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if res.returncode != 0:
        sys.exit(f"failed: {' '.join(map(str, cmd))}\n{res.stdout[-2000:]}{res.stderr[-2000:]}")
    return res.stdout


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def fetch(offline):
    """Return the verified path of each pinned tarball."""
    src = os.environ.get("KRAKEN_ASL_DIR")
    paths = {}
    for key, (directory, name, digest) in TARBALLS.items():
        path = Path(src, name) if src and Path(src, name).exists() else CACHE / name
        if not path.exists():
            if offline:
                sys.exit(f"{name} not found (set KRAKEN_ASL_DIR or drop --offline)")
            print(f"downloading {name}")
            urllib.request.urlretrieve(f"{BASE_URL}/{directory}/{name}", path)
        if sha256(path) != digest:
            sys.exit(f"SHA-256 mismatch for {path}")
        paths[key] = path
    return paths


def unpack(paths):
    """Unpack what the bundler reads; return the spec directories."""
    spec = CACHE / "spec"
    stamp = spec / f".{RELEASE}"
    isa = spec / f"ISA_A64_xml_A_profile-{RELEASE}"
    sysreg = spec / f"SysReg_xml_A_profile-{RELEASE}"
    features = spec / "Features.json"
    if not stamp.exists():
        shutil.rmtree(spec, ignore_errors=True)
        spec.mkdir(parents=True)
        for key in ("isa", "sysreg"):
            with tarfile.open(paths[key]) as t:
                prefix = (isa if key == "isa" else sysreg).name + "/"
                t.extractall(spec, members=[m for m in t.getmembers() if m.name.startswith(prefix)],
                             filter="data")
        with tarfile.open(paths["features"]) as t:
            t.extractall(spec, members=[t.getmember("Features.json")], filter="data")
        stamp.touch()
    return isa, sysreg, features


def check_inside(path, root):
    """Exit unless `path` resolves inside `root`.

    A copied worktree can carry a `.cache` whose entries are symlinks into
    another worktree; building from those would silently use the other
    worktree's lowerer, or modify its clone."""
    if not (path.exists() or path.is_symlink()):
        return
    real, top = path.resolve(), root.resolve()
    if real != top and top not in real.parents:
        sys.exit(f"{path} resolves to {real}, outside {top}.\n"
                 f"It probably belongs to another worktree; remove it and rerun.")


def check_sources(link, herd):
    """Exit unless everything the tools are built from is in this worktree."""
    check_inside(CACHE, KRAKEN_ASL)
    for p in (herd, CACHE / "_build", CACHE / "dune-workspace"):
        check_inside(p, CACHE)
    check_inside(link, HERE / "ocaml")


def tools():
    """Build aslref and our tools from the pinned herdtools7; return their paths."""
    herd = CACHE / "herdtools7"
    link = CACHE / "ocaml"
    check_sources(link, herd)
    if not herd.exists():
        # `$KRAKEN_HERDTOOLS` may name a local clone to copy from.
        run("git", "clone", "-q", os.environ.get("KRAKEN_HERDTOOLS", HERDTOOLS_URL), herd)
    if not run("git", "rev-parse", "HEAD", cwd=herd).startswith(HERDTOOLS_COMMIT):
        run("git", "fetch", "-q", "origin", cwd=herd)
        run("git", "checkout", "-q", HERDTOOLS_COMMIT, cwd=herd)
    (CACHE / "dune-workspace").write_text("(lang dune 3.0)\n")
    if not link.exists() and not link.is_symlink():
        link.symlink_to(HERE / "ocaml")
    check_inside(link, HERE / "ocaml")
    run("dune", "build", "./herdtools7/asllib/aslref.exe", "./ocaml/slicer.exe", "./ocaml/lower.exe", cwd=CACHE)
    build = CACHE / "_build" / "default"
    return herd, build / "herdtools7/asllib/aslref.exe", build / "ocaml/slicer.exe", build / "ocaml/lower.exe"


def sort_instructions(path):
    """Sort the bundled instructions, one chunk per XML file, by text.

    The bundler writes them in thread completion order, so without this the
    slice, and so Generated/, would differ from run to run."""
    header = "// " + "=" * 77 + "\n"
    text = path.read_text()
    first = text.index(header)
    chunks = re.split(r"(?m)^(?=// =+\n// .* -- A64\n// =+\n)", text[first:])
    chunks = [c for c in chunks if c]
    if not all(c.startswith(header) for c in chunks):
        sys.exit(f"prepare.py: unexpected chunk layout in {path}")
    path.write_text(text[:first] + "".join(sorted(chunks)))


def bundle(herd, isa, sysreg, features):
    """Bundle the XML into ASL files; return them in dependency-neutral order."""
    out = CACHE / "bundled"
    out.mkdir(exist_ok=True)
    pseudo = herd / "herd/libdir/asl-pseudocode"
    # One job: with several, the bundler writes register files in completion
    # order. (Instructions are put in order below: --make-funs is unordered
    # even with one job.)
    bundler = [sys.executable, str(pseudo / "bundler.py"), "-q", "-j", "1"]
    shared, instrs = out / "shared_pseudocode.asl", out / "instructions.asl"
    regs, feats = out / "registers.asl", out / "features.asl"
    # The bundler treats a missing output path as a directory to create.
    for f in (shared, instrs, regs):
        if f.is_dir():
            shutil.rmtree(f)
        f.write_text("")
    run(*bundler, "--make-shared-pseudocode", "-o", shared, isa / "shared_pseudocode.xml")
    run(*bundler, "--make-funs", "-o", instrs, isa)
    sort_instructions(instrs)
    reg_opts = [x for kv in BUNDLER_REG_OPTIONS.items() for x in kv]
    run(*bundler, "--make-regs", "-o", regs, *reg_opts, "--use-array-variables", sysreg)
    run(sys.executable, pseudo / "build_features.py", "-o", feats,
        "--extra-features", ",".join(EXTRA_FEATURES), features)
    # A register type the shared pseudocode also declares (BRBINF_EL1_Type in
    # this release) would be declared twice; keep the shared one.
    declared = set(re.findall(r"^type (\w+)", shared.read_text(), re.M))
    text = regs.read_text()
    text, n = re.subn(r"^type (%s) of bits\(\d+\) \{.*?^\};\n" % "|".join(map(re.escape, declared)),
                      "", text, flags=re.M | re.S)
    regs.write_text(text)
    print(f"bundled; {n} duplicate register type(s) dropped")
    return [feats, regs, instrs, shared]


def check_roots():
    """Every class the encoder emits (`encoderClasses` in `Encode.lean`, which `Proofs/Decode.lean`
    checks against `encode`) must be a root, or the generated `Cls` would lack it."""
    src = (KRAKEN_ASL / "Encode.lean").read_text()
    m = re.search(r"def encoderClasses : List String :=\s*\[(.*?)\]", src, re.S)
    if not m:
        sys.exit("prepare.py: cannot find encoderClasses in Encode.lean")
    emitted = set(re.findall(r'"([^"]+)"', m.group(1)))
    roots = {l.split("#")[0].strip() for l in (HERE / "roots.txt").read_text().splitlines()}
    missing = sorted(emitted - roots)
    if missing:
        sys.exit(f"prepare.py: classes the encoder emits are not in roots.txt: {missing}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--offline", action="store_true", help="never download")
    args = ap.parse_args()
    CACHE.mkdir(exist_ok=True)
    isa, sysreg, features = unpack(fetch(args.offline))
    check_roots()
    herd, aslref, slicer, lower = tools()
    files = bundle(herd, isa, sysreg, features)
    out = CACHE / "out"
    out.mkdir(exist_ok=True)
    asl = HERE / "asl"
    roots = out / "slice-roots.txt"
    roots.write_text((HERE / "roots.txt").read_text() + (HERE / "extra-roots.txt").read_text())
    run(slicer, "-o", out / "slice.asl", "--roots", roots,
        "--replaced", HERE / "replaced.txt", "--cuts", HERE / "cuts.txt",
        "--report", out / "slice-report.txt", *files, asl / "interface.asl")
    run(aslref, "--no-exec", "--version-eac1", out / "slice.asl", asl / "replacements.asl")
    run(sys.executable, HERE / "check-recurselimit.py", "--pin", "--shared", files[-1])
    print((out / "slice-report.txt").read_text().split("impdef reached")[0].rstrip())
    print(f"slice type-checks: {out / 'slice.asl'}")
    gen = KRAKEN_ASL / "Generated"
    gen.mkdir(exist_ok=True)
    run(lower, "-o", gen / "Spec.lean", "--roots", HERE / "roots.txt", out / "slice.asl",
        asl / "replacements.asl")
    run(sys.executable, HERE / "encodings.py", isa, HERE / "roots.txt", gen / "Encodings.lean")
    print(f"lowered: {gen / 'Spec.lean'}, {gen / 'Encodings.lean'}")


if __name__ == "__main__":
    main()
