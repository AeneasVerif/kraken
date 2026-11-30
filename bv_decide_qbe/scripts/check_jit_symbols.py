#!/usr/bin/env python3
"""Plan R8 audit: verify Lean runtime & bundled GMP symbols for `JitLimbs` without host cc/libgmp."""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

REQUIRED_LEAN_MPZ_SYMS: tuple[str, ...] = (
    "lean_extract_mpz_value",
    "lean_alloc_mpz",
)

REQUIRED_GMP_SYMS: tuple[str, ...] = (
    "__gmpz_init",
    "__gmpz_clear",
    "__gmpz_size",
    "__gmpz_limbs_read",
    "__gmpz_limbs_write",
    "__gmpz_limbs_finish",
)

NEEDED_RE = re.compile(r"\(NEEDED\)\s+Shared library:\s+\[([^\]]+)\]")


def parse_nm_defined(output: str) -> set[str]:
    """Parse `nm --defined-only` output into defined symbol names (stripping macOS leading `_`)."""
    syms: set[str] = set()
    for line in output.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] not in {"U", "u"}:
            name = parts[2].split("@", 1)[0]
            syms.add(name)
            if name.startswith("_") and not name.startswith("__"):
                syms.add(name[1:])
        elif len(parts) == 2 and parts[0] not in {"U", "u"} and not parts[0].endswith(":"):
            name = parts[1].split("@", 1)[0]
            syms.add(name)
    return syms


def parse_nm_undefined(output: str) -> set[str]:
    """Parse `nm -u` / `nm -D -u` output into undefined symbol names."""
    syms: set[str] = set()
    for line in output.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[-2] in {"U", "w"}:
            name = parts[-1].split("@", 1)[0]
            syms.add(name)
            if name.startswith("_") and not name.startswith("__"):
                syms.add(name[1:])
    return syms


def parse_readelf_needed(output: str) -> list[str]:
    """Extract `DT_NEEDED` shared library names from `readelf -d` output."""
    return NEEDED_RE.findall(output)


def audit_symbol_sets(
    leanshared_defined: set[str],
    libgmp_defined: set[str],
    jit_so_defined: set[str] | None = None,
    jit_so_undefined: set[str] | None = None,
    jit_so_needed: list[str] | None = None,
) -> list[str]:
    """Pure R8 audit logic returning a list of human-readable errors (empty = PASS)."""
    errors: list[str] = []

    for sym in REQUIRED_LEAN_MPZ_SYMS:
        if sym not in leanshared_defined:
            errors.append(f"missing required Lean MPZ runtime symbol in libleanshared: {sym}")

    available_gmp = leanshared_defined | libgmp_defined
    for sym in REQUIRED_GMP_SYMS:
        if sym not in available_gmp:
            errors.append(
                f"missing required GMP symbol in bundled Lean toolchain (libleanshared + libgmp.a): {sym}"
            )

    if jit_so_needed is not None:
        for lib in jit_so_needed:
            if "libgmp" in lib.lower():
                errors.append(
                    f"JIT dynlib unexpectedly depends on external shared library '{lib}' "
                    "(must resolve via Lean runtime / bundled libgmp.a)"
                )

    if jit_so_defined is not None and jit_so_undefined is not None:
        for sym in sorted(jit_so_undefined):
            if sym.startswith("__gmpz_") or sym in REQUIRED_LEAN_MPZ_SYMS:
                if sym not in leanshared_defined:
                    errors.append(
                        f"JIT dynlib leaves '{sym}' undefined, and libleanshared does not export it"
                    )
        jit_resolved = jit_so_defined | leanshared_defined
        for sym in REQUIRED_GMP_SYMS:
            if sym not in jit_resolved:
                errors.append(
                    f"required GMP symbol '{sym}' is neither linked into JIT dynlib nor exported "
                    "by libleanshared"
                )

    return errors


def run_cmd(cmd: list[str]) -> str:
    """Run command and return stdout, ignoring benign nm 'no symbols' stderr lines."""
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        raise RuntimeError(f"command {' '.join(cmd)} failed ({res.returncode}): {res.stderr.strip()}")
    return res.stdout


def locate_toolchain_libs(prefix: Path) -> tuple[Path, Path | None]:
    """Find `(libleanshared, libgmp.a?)` inside a Lean toolchain prefix."""
    shared_cands = [
        prefix / "lib" / "lean" / "libleanshared.so",
        prefix / "lib" / "lean" / "libleanshared.dylib",
    ]
    leanshared = next((p for p in shared_cands if p.is_file()), None)
    if leanshared is None:
        raise FileNotFoundError(f"libleanshared not found under {prefix / 'lib' / 'lean'}")
    gmp_a = prefix / "lib" / "libgmp.a"
    return leanshared, (gmp_a if gmp_a.is_file() else None)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--lean-prefix",
        type=Path,
        default=None,
        help="Lean toolchain prefix (defaults to `lean --print-prefix`)",
    )
    ap.add_argument(
        "--jit-so",
        type=Path,
        default=None,
        help="Optional built precompiled JIT dynlib (e.g. .lake/build/lib/libBvDecideQbeJit.so)",
    )
    args = ap.parse_args(argv)

    prefix = args.lean_prefix
    if prefix is None:
        prefix = Path(run_cmd(["lean", "--print-prefix"]).strip())

    leanshared, libgmp_a = locate_toolchain_libs(prefix)
    leanshared_def = parse_nm_defined(run_cmd(["nm", "-D", "--defined-only", str(leanshared)]))
    libgmp_def: set[str] = set()
    if libgmp_a is not None:
        libgmp_def = parse_nm_defined(run_cmd(["nm", "-g", "--defined-only", str(libgmp_a)]))

    jit_def: set[str] | None = None
    jit_undef: set[str] | None = None
    jit_needed: list[str] | None = None
    if args.jit_so is not None:
        if not args.jit_so.is_file():
            print(f"ERROR: JIT dynlib not found: {args.jit_so}", file=sys.stderr)
            return 1
        jit_def = parse_nm_defined(run_cmd(["nm", "--defined-only", str(args.jit_so)]))
        jit_undef = parse_nm_undefined(run_cmd(["nm", "-D", "-u", str(args.jit_so)]))
        dyn = run_cmd(["readelf", "-d", str(args.jit_so)])
        if "TEXTREL" in dyn:
            print(f"ERROR: TEXTREL found in {args.jit_so}", file=sys.stderr)
            return 1
        ph = run_cmd(["readelf", "-lW", str(args.jit_so)])
        for ln in ph.splitlines():
            if "GNU_STACK" in ln and "RWE" in ln:
                print(f"ERROR: executable GNU_STACK in {args.jit_so}", file=sys.stderr)
                return 1
        jit_needed = parse_readelf_needed(dyn)

    errors = audit_symbol_sets(leanshared_def, libgmp_def, jit_def, jit_undef, jit_needed)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    gmp_in_shared = sorted(s for s in REQUIRED_GMP_SYMS if s in leanshared_def)
    gmp_in_archive = sorted(s for s in REQUIRED_GMP_SYMS if s in libgmp_def)
    jit_msg = f", jit_so={args.jit_so.name} (no external libgmp.so, TEXTREL=0, GNU_STACK RW)" if args.jit_so else ""
    print(
        f"check_jit_symbols (R8) OK: libleanshared exports {len(REQUIRED_LEAN_MPZ_SYMS)}/2 Lean MPZ "
        f"+ {len(gmp_in_shared)}/{len(REQUIRED_GMP_SYMS)} GMP; bundled libgmp.a defines "
        f"{len(gmp_in_archive)}/{len(REQUIRED_GMP_SYMS)} GMP{jit_msg}"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, FileNotFoundError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
