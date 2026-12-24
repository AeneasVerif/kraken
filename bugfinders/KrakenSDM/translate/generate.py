"""Generate `bugfinders/KrakenSDM/Generated/{Types,Code}.lean` from Intel's spec.

Usage (from the repository root, after `bugfinders/KrakenSDM/tool/get-sdm.sh`):

    python3 bugfinders/KrakenSDM/translate/generate.py [--sdm DIR] [--out DIR]

`--sdm` defaults to `bugfinders/KrakenSDM/tool/sdm` (where `get-sdm.sh` puts the spec) and `--out`
to `bugfinders/KrakenSDM/Generated`, wherever this is run from.

The output is derived from Intel's spec and must not be committed (it is in `.gitignore`).
Output is deterministic: the same spec commit and translator produce the same bytes.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

import lean_emit
import sdm_data
from isa_ast import TranslateError

# Instruction files in scope, and which of their forms to translate. A form is translated if it is
# valid in 64-bit mode, has no `lock` prefix (`GAPS.md`, GAP-3), and is not excluded by name here.
SPIKE_FILES = ("ADD.xml", "SUB.xml", "SHLD.xml", "MUL.xml", "MULX.xml", "IMUL.xml", "DIV.xml", "IDIV.xml", "ADCX.xml", "ADOX.xml", "PADDB-PADDW-PADDD-PADDQ.xml", "Jcc.xml",
               "ADC.xml", "SBB.xml", "AND.xml", "OR.xml", "XOR.xml", "CMP.xml",
               "INC.xml", "DEC.xml", "NEG.xml", "NOT.xml", "TEST.xml",
               "MOV.xml", "MOVSX-MOVSXD.xml", "MOVZX.xml", "LEA.xml", "CMOVcc.xml", "SETcc.xml", "BSWAP.xml", "MOVBE.xml",
               "CLD.xml", "STD.xml", "CBW-CWDE-CDQE.xml", "CWD-CDQ-CQO.xml", "PUSH.xml", "POP.xml", "CALL.xml", "RET.xml", "JMP.xml",
               "SAL-SAR-SHL-SHR.xml", "RCL-RCR-ROL-ROR.xml", "SHRD.xml",
               "MOVUPS.xml", "MOVDQA-VMOVDQA32-64.xml", "PALIGNR.xml", "PBLENDW.xml", "MOVAPS.xml",
               "ADDPS.xml", "SUBPS.xml",
               "MOVS-MOVSB-MOVSW-MOVSD-MOVSQ.xml", "STOS-STOSB-STOSW-STOSD-STOSQ.xml",
               "MOVDQU-VMOVDQU8-16-32-64.xml", "PSHUFD.xml", "PSHUFB.xml",
               "SHA256MSG1.xml", "SHA256MSG2.xml", "SHA256RNDS2.xml",
               "PCLMULQDQ.xml",
               "MOVD-MOVQ.xml", "PSRLW-PSRLD-PSRLQ.xml", "PSLLW-PSLLD-PSLLQ.xml", "VPTERNLOGD-VPTERNLOGQ.xml",
               "RORX.xml", "SARX-SHLX-SHRX.xml",
               "ANDN.xml", "BEXTR.xml", "BLSI.xml", "BLSMSK.xml", "BLSR.xml", "BZHI.xml", "PDEP.xml", "PEXT.xml",
               "SHUFPS.xml", "VPERMI2W-D-Q-PS-PD.xml",
               "VINSERTI128-VINSERTI32x4-VINSERTI64x2-VINSERTI32x8-VINSERTI64x4.xml",
               "TZCNT.xml", "LZCNT.xml", "POPCNT.xml", "BSR.xml", "BSF.xml", "BT.xml", "BTS.xml", "BTR.xml", "BTC.xml", "XCHG.xml",
               "PAND.xml", "PANDN.xml", "POR.xml", "PXOR.xml",
               "PUNPCKLBW-PUNPCKLWD-PUNPCKLDQ-PUNPCKLQDQ.xml", "PUNPCKHBW-PUNPCKHWD-PUNPCKHDQ-PUNPCKHQDQ.xml",
               "VPERM2I128.xml", "VPERMI2B.xml", "LOOP-LOOPcc.xml",
               "VPERMD-VPERMW.xml", "VPERMQ.xml", "VPERMB.xml",
               "PCMPEQB-PCMPEQW-PCMPEQD.xml", "PCMPEQQ.xml")

# Interim specs in the spec's format, hand-written from the SDM PDF for instructions the pinned spec
# has no form for (https://github.com/intel/SDM/issues/11), in `bugfinders/KrakenSDM/interim`. Each
# is trusted base (`TRUST.md`). Generation fails once the spec publishes a form of any file there,
# translated or not, so that the interim file is deleted and Intel's is used instead.
SDM_ROOT = Path(__file__).resolve().parent.parent    # bugfinders/KrakenSDM
INTERIM_DIR = SDM_ROOT / "interim"
INTERIM_FILES = ("NOP.xml", "VZEROUPPER.xml", "VPRORD.xml", "VPRORQ.xml")


# Files whose MMX forms are out of scope (`in_scope`); their VEX and EVEX forms are in scope only if
# `VEX_FORMS` or `EVEX_FORMS` lists them, as for every file.
SSE_FILES = ("PADD", "MOVUPS", "MOVDQA", "PALIGNR", "PBLENDW", "MOVAPS", "ADDPS", "SUBPS", "MOVDQU", "PSHUFD", "PSHUFB",
             "PAND", "POR", "PXOR", "PSRLW-", "PSLLW-", "PUNPCK", "MOVD-MOVQ", "PCMPEQ")
# Files of which only VEX forms are in scope (`VEX_FORMS`).
VEX_ONLY_FILES = ("SHUFPS",)
# The VEX forms in scope: those of Kraken's `vmovdqu`, `vmovups`, `vmovaps`, `vmovdqa`,
# `vmovIn`/`vmovOut`/`vmovq`, `vpadd` (`VPADDB`/`W`/`D`/`Q`), `vpsrld` (immediate count),
# `vzeroupper`, `vpshufb`, `vshufps`, `vpand`, `vpandn`, `vpor`, `vpxor` (VEX only: AVX-512 has
# `VPANDD`/`VPANDQ` and so on instead, which Kraken does not have), `vpcmpeq` (VEX only: the EVEX
# `VPCMPEQB`/`W`/`D`/`Q` write a mask register), `vpunpckl`/`vpunpckh` (all four
# lane widths), `vperm2i128`, `vpclmulqdq` (xmm and ymm), the packed shifts `vpsll`/`vpsrl`
# (immediate, xmm or m128 count), and `vpermd` on ymm (AVX2).
# (`VPERMI2B`/`W`/`D`/`Q` also have VEX forms, AVX10's; assemblers emit EVEX for Kraken's
# `vpermi2*`. Likewise `VPERMB`/`VPERMW` and `VPERMQ` with a vector index: Kraken's `vperm`.)
VEX_FORMS = re.compile(r"(VMOVDQU|VMOVUPS|VMOVAPS|VMOVDQA|VMOVD|VMOVQ|VPADDD|VPSHUFB|VSHUFPS"
                       r"|VPADDB|VPADDW|VPADDQ|VPAND|VPANDN|VPOR|VPXOR|VPCMPEQ[BWDQ]"
                       r"|VPUNPCK[LH](BW|WD|DQ|QDQ)|VPERM2I128)_.*"
                       r"|VPCLMULQDQ_.*"
                       r"|VPS(LL|RL)[WDQ]_(XMMdq_XMMdq|YMMqq_YMMqq)_IMMb"
                       r"|VPS(LL|RL)[WDQ]_(XMMdq_XMMdq_(XMMdq|MEMdq)|YMMqq_YMMqq_(XMMq|MEMdq))|VZEROUPPER"
                       r"|VPERMD_YMMqq_YMMqq_(YMMqq|MEMqq)")
# The EVEX forms in scope: those of Kraken's `vmovdqu32`, `vmovdqa32`, `vpadd` (`VPADDB`/`W`/`D`/`Q`),
# `vpternlogd`, `vpternlogq`, `vprord`, `vprorq`, `vmovups`, `vmovaps`, `vmovdqa` (as `VMOVDQA32`),
# `vpshufb`, `vshufps`, `vpermi2b`/`w`/`d`/`q`, `vpunpckl`/`vpunpckh` (all four lane widths), `vinserti64x4`,
# `vpermb`/`w`/`d`/`q` with a vector index (Kraken's `vperm`; not `VPERMQ`'s imm8 forms), and
# the packed shifts `vpsll`/`vpsrl` (word, doubleword and quadword lanes) with merging masking
# (`_MASK`; Kraken never masks, and its encodings name `k0` with `EVEX.z` clear), and of
# `vmovIn`/`vmovOut`/`vmovq` (`VMOVD`, `VMOVQ`, which have no masking; not the AVX10.2 `_MOVZXC`
# forms of `vmovd xmm, xmm`), and of `vpclmulqdq` (which has no masking).
EVEX_FORMS = re.compile(r"(VMOVDQU32|VMOVDQA32|VMOVUPS|VMOVAPS|VPADDD|VPTERNLOGD|VPTERNLOGQ|VPRORD|VPRORQ|VPSHUFB|VSHUFPS"
                        r"|VPERMI2[BWDQ]|VPUNPCK[LH](BW|WD|DQ|QDQ)|VINSERTI64X4|VPADDB|VPADDW|VPADDQ)_.*_AVX512_MASK(_[01])?"
                        r"|VPS(LL|RL)[WDQ]_.*_AVX512_MASK|(VMOVD|VMOVQ)_(?!.*MOVZXC).*_AVX512(_[01])?"
                        r"|VPERM[BWDQ]_(?!.*IMM8).*_AVX512_MASK"
                        r"|VPCLMULQDQ_.*_AVX512")
STRING_FORMS = frozenset(f"{rep}{op}{sz}" for rep in ("", "REP_") for op in ("MOVS", "STOS")
                         for sz in (("B_0", "W_2", "D_2", "Q_0") if rep else ("B", "W_2", "D_2", "Q")))


def in_scope(f: sdm_data.Form) -> bool:
    if f.valid64 != "V" or "LOCK" in f.encoding.split():
        return False
    # Forms with a leading F2 or F3 that is not a mandatory prefix of the instruction (MOV's XRELEASE-style
    # variants). The encoder never emits them.
    # ADOX's, MOVDQU's, TZCNT's, LZCNT's, POPCNT's and MOVQ's (`F3 0F 7E`) F3 is a mandatory prefix.
    if f.encoding.split()[0] in ("F2", "F3") and not f.file.startswith(("PADD", "MOVS-", "STOS-", "ADOX", "MOVDQU",
                                                                        "TZCNT", "LZCNT", "POPCNT", "MOVD-MOVQ")):
        return False
    # `movs` and `stos`: the byte forms and the forms valid only in 64-bit mode, which select the
    # operand size by `66` and `REX.W` as in 64-bit mode; `rep` as F3 only (the encoder never emits
    # F2 on them). The other forms are for 16- and 32-bit modes.
    if f.file.startswith(("MOVS-", "STOS-")) and f.name not in STRING_FORMS:
        return False
    # Segment-register moves: Kraken has no segment registers.
    if "SEG" in f.name:
        return False
    # Far transfers, `ret imm16`, and pushes and pops of FS/GS: Kraken has no segments, and its `ret`
    # takes no operand.
    if "_FAR" in f.name or f.name in ("RET_NEAR_IMMw", "PUSH_FS", "PUSH_GS", "POP_FS", "POP_GS"):
        return False
    # VEX and EVEX forms: those in `VEX_FORMS` and `EVEX_FORMS` only.
    if f.name.startswith("V"):
        if f.encoding.startswith("EVEX."):
            return EVEX_FORMS.fullmatch(f.name) is not None
        return f.encoding.startswith("VEX.") and VEX_FORMS.fullmatch(f.name) is not None
    if f.file.startswith(VEX_ONLY_FILES):
        return False
    # SSE files: legacy SSE forms only (no MMX).
    if f.file.startswith(SSE_FILES) and "MMX" in f.name:
        return False
    return True


def published_interim_forms(sdm_data_dir: Path, interim: list[Path]) -> list[str]:
    """The `xed_iform`s of the interim files that some instruction file of the spec also has."""
    attr = re.compile(r'xed_iform="([^"]+)"')
    ours = {m for p in interim for m in attr.findall(p.read_text())}
    upstream = {m for p in (sdm_data_dir / "instruction").glob("*.xml") for m in attr.findall(p.read_text())}
    return sorted(ours & upstream)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--sdm", type=Path, default=SDM_ROOT / "tool" / "sdm")
    ap.add_argument("--out", type=Path, default=SDM_ROOT / "Generated")
    ap.add_argument("--check", action="store_true",
                    help="write nothing; fail if the files in --out differ from what would be generated")
    args = ap.parse_args(argv)
    published = published_interim_forms(args.sdm / "data", sorted(INTERIM_DIR.glob("*.xml")))
    if published:
        print(f"error: the spec now has {', '.join(published)}; delete the interim file and add Intel's "
              "to SPIKE_FILES", file=sys.stderr)
        return 1
    spec = sdm_data.load(args.sdm / "data", list(SPIKE_FILES), tuple(INTERIM_DIR / f for f in INTERIM_FILES))
    forms = [f for f in spec.forms if in_scope(f)]
    r = lean_emit.Resolver(lean_emit.Globals(spec))
    try:
        r.run(forms)
        types = lean_emit.emit_types(r)
        code = lean_emit.emit_code(r)
    except TranslateError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    if args.check:
        stale = [n for n, text in (("Types.lean", types), ("Code.lean", code))
                 if not (args.out / n).exists() or (args.out / n).read_text() != text]
        if stale:
            print(f"error: stale generated files: {', '.join(stale)}; rerun without --check", file=sys.stderr)
            return 1
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "Types.lean").write_text(types)
        (args.out / "Code.lean").write_text(code)
    print(f"{len(forms)} forms, {len(r.units) - len(forms)} definitions, {len(r.types)} types")
    print("state:", " ".join(sorted(r.state_used)))
    print("overrides:", " ".join(sorted(r.overrides_used)))
    conditions = sorted({n for f in forms for k, n, _ in f.steps if k == "check"})
    print(f"exception conditions ({len(conditions)}):", " ".join(conditions))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
