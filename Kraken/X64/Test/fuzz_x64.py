#!/usr/bin/env python3
"""Batched differential fuzzer: runs random x86_64 sequences that Kraken deems deterministic
(krakenrunner_x64 --generate) on hardware (or Intel SDE) and compares with Kraken's prediction (--batch)."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Test"))
import asm_tests
from fuzz import make_parser, run_fuzzer

if __name__ == "__main__":
    p = make_parser(__doc__)
    p.add_argument("--avx512", action="store_true",
                   help="include AVX-512 instructions in the pool and seed zmm0..31")
    p.add_argument("--avx512bw", action="store_true",
                   help="include AVX512BW instructions in the pool (implies --avx512)")
    p.add_argument("--avx512vbmi", action="store_true",
                   help="include AVX512_VBMI instructions in the pool (implies --avx512bw and --avx512)")
    p.add_argument("--no-vpclmulqdq", action="store_true",
                   help="exclude VPCLMULQDQ instructions from the pool (256/512-bit and EVEX vpclmulqdq)")
    p.add_argument("--gfni", action="store_true",
                   help="include GFNI instructions in the pool")
    p.add_argument("--sde", action="store_true",
                   help="run generated binaries under Intel SDE (tool/sde/sde64 -gnr)")
    args = p.parse_args()
    use_avx512bw = args.avx512bw or args.avx512vbmi
    use_avx512 = args.avx512 or use_avx512bw
    if args.sde:
        if not asm_tests.SDE_RUNNER:
            sys.exit("SDE is required for --sde; run bash tool/get-sde.sh or put sde64 on PATH.")
        emu_cmd = (asm_tests.SDE_RUNNER, "-gnr", "--")
    else:
        if args.avx512vbmi and not asm_tests.HAS_AVX512VBMI:
            sys.exit("Host CPU lacks AVX512_VBMI; pass --sde to run AVX512_VBMI fuzzing under Intel SDE.")
        if use_avx512bw and not asm_tests.HAS_AVX512BW:
            sys.exit("Host CPU lacks AVX512BW; pass --sde to run AVX512BW fuzzing under Intel SDE.")
        if use_avx512 and not asm_tests.HAS_AVX512:
            sys.exit("Host CPU lacks AVX-512F; pass --sde to run AVX-512 fuzzing under Intel SDE.")
        if not args.no_vpclmulqdq and not asm_tests.HAS_VPCLMULQDQ:
            sys.exit("Host CPU lacks VPCLMULQDQ; pass --no-vpclmulqdq or --sde.")
        if args.gfni and not asm_tests.HAS_GFNI:
            sys.exit("Host CPU lacks GFNI; pass --sde to run GFNI fuzzing under Intel SDE.")
        emu_cmd = ()
    generate_args = tuple(
        flag for enabled, flag in (
            (use_avx512, "--avx512"),
            (use_avx512bw, "--avx512bw"),
            (args.avx512vbmi, "--avx512vbmi"),
            (args.no_vpclmulqdq, "--no-vpclmulqdq"),
            (args.gfni, "--gfni"),
        ) if enabled
    )
    sys.exit(run_fuzzer(
        asm_tests, as_cmd=["as"], ld_cmd=["ld"], emu_cmd=emu_cmd,
        generate_args=generate_args,
        args=args,
    ))
