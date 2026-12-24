#!/usr/bin/env python3
"""Check the bytes `KrakenSDM.Encode` produces against the GNU assembler and disassembler.

`Encode.lean` is trusted to say which bytes encode a Kraken instruction, and the soundness proofs
use the opcode, ModRM and prefix bytes only through the decode fields the encoder reports. This
script checks the bytes themselves, on random instructions whose constants may be any `ConstExpr`:
literals, labels, label plus literal, differences of labels (nested too), either end of the
instruction, and a label minus either end:

- the toolchain's encoding of the instruction's AT&T text, assembled and linked at the address the
  encoder assumed with the labels at the addresses the encoder assumed, is one of the encoder's
  encodings;
- every encoding the encoder gives disassembles to a single instruction with the same text as the
  toolchain's encoding, displacements and branch targets included;
- an instruction the encoder cannot encode is one the assembler and linker reject (reported, not an
  error: the encoder covers a subset of addressing modes); in particular a constant out of range
  for its slot is rejected, not truncated (`--fatal-warnings`: the assembler only warns when it
  shortens a constant it can compute).

Each constant is written as a symbol `C{n}` defined (`.set`) after the instruction by its expression
in the assembler's syntax, with the instruction's two ends as the labels `__b` and `__e` around it
(Kraken's printers spell both `.`, which the assembler reads as the start: GAP-8). Labels are
defined relative to `__b`, so a constant that depends on a label's address reaches the bytes through
a relocation the linker resolves and range-checks, while a difference of labels is resolved by the
assembler, as in a real program. A `rip`-relative displacement `d` is written as the target
`__e+d`, which is how the assembler reads the operand.

The linker is stricter than the assembler in one place: a 32-bit operation's immediate goes through
an `R_X86_64_32` relocation, which takes unsigned values only, where the assembler takes a literal
from -2^31 (the same bytes). Where the toolchain rejects the symbolic definitions, the line is
checked with every symbol defined as its number instead, and counted separately: the encoder
covering bytes this toolchain path does not produce is harmless (the theorems cover more), the
converse is what would make them vacuous.

The instructions come from the differential test's generator (`rndInstr`,
`bugfinders/KrakenSDM/Diff.lean`), or with `--source fuzz` from Kraken's own fuzzer
(`bugfinders/KrakenSDM/tool/fuzz-feed.lean`), which draws every constructor with any operands but no
labels or `rip`; a shape goes unchecked only if both miss it.

Usage (from the repository root, after `lake build kraken_sdm_diff`, and `krakenrunner_x64` for
`--source fuzz`):

    bugfinders/KrakenSDM/tool/check-encodings.py [--source own|fuzz] [--literal-imms] [--all] [seed] [count]

`--all` prints every failure and uncovered instruction, rather than the first 40 and 20.
`--literal-imms` (with `--source fuzz`) writes the fuzzer's immediates as literals rather than as
symbols defined after the instruction, and counts apart the instructions GNU as rejects only as a
literal (a negative count of `shl`, `shr`, `sar`, `rcl`, `rcr` at 16 bits and wider, `shld`, `shrd`,
a negative bit offset of `bt`, `bts`, `btr`, `btc`, the packed shifts `psll`, `psrl`, `vpsll`, `vpsrl`, `palignr`: TRUST.md, the encoder check).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]    # the repository root


def assemble(text: str, tmp: Path, pc: int, defs: str, numbers: bool = False) -> bytes | None:
    """The bytes of `text`, between the labels `__b` and `__e`, linked at `pc` with the symbol
    definitions `defs` (`name=expression;...`), or `None` if the assembler or linker rejects it.
    Symbolic definitions go after the instruction, since they may name `__e`; `numbers` go before
    it, where the assembler knows their values when it picks the encoding (and reads a known number
    in a `rip`-relative operand as the displacement, an unknown one as the target)."""
    src, obj, exe, out = tmp / "x.s", tmp / "x.o", tmp / "x", tmp / "x.bin"
    sets = "".join(f".set {n}, {v}\n" for n, v in (d.split("=", 1) for d in defs.split(";") if d))
    src.write_text(f"{sets}__b:\n{text}\n__e:\n" if numbers else f"__b:\n{text}\n__e:\n{sets}")
    if subprocess.run(["as", "--64", "--fatal-warnings", "-o", str(obj), str(src)],
                      capture_output=True).returncode != 0:
        return None
    if subprocess.run(["ld", "-o", str(exe), f"-Ttext={pc:#x}", "-e", "0", str(obj)],
                      capture_output=True).returncode != 0:
        return None
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", str(exe), str(out)], check=True)
    return out.read_bytes()


def gas_syntax(text: str) -> str:
    """`text` as GNU as wants it: an indirect `jmp` or `call` operand (a register or memory, so one
    with a `%`) takes a `*`. Kraken's printer writes it (GAP-10, closed); this adds it to lines that
    lack it, so that the check depends on the encoder, not the printer. An indirect operand without
    registers (an absolute address) is a symbol `C{n}` here (`withSymbols`), where a direct target
    is a label `L{n}`."""
    m = re.fullmatch(r"(jmp|call) ([^*].*%.*|C\d+)", text)
    if m:
        return f"{m.group(1)} *{m.group(2)}"
    return evex_vmovdqa(text)


def evex_vmovdqa(text: str) -> str:
    """Kraken's `vmovdqa` and `vmovdqu` where only EVEX reaches (a zmm register, or a register from
    16 to 31) as `vmovdqa32` and `vmovdqu32`, the EVEX forms the encoder gives them (`vmovdqaRows`,
    `vmovdquRows`): Kraken's printers print `vmovdqa`/`vmovdqu`, which GNU as encodes with VEX only
    and so rejects there (GAP-16). Kraken never masks, so these are the same moves as the
    `vmovdqa64` and `vmovdqu8/16/64` that Kraken's parser reads as `vmovdqa` and `vmovdqu`."""
    m = re.match(r"(vmovdq[au]) ", text)
    if m and re.search(r"%zmm|%[xy]mm(1[6-9]|2\d|3[01])\b", text):
        return m.group(1) + "32 " + text[len(m.group(0)):]
    return text


def count_as_byte(text: str, nums: str) -> tuple[str, str]:
    """`text` and `nums` with an immediate from -128 to -1 given as its byte value, for the
    instructions whose 8-bit immediate GNU as takes only as 0 to 255 when it knows the value at
    parse time (shifts and rotates, `shld`/`shrd`, `bt`/`bts`/`btr`/`btc`, the packed shifts `psll`/`psrl`/`vpsll`/`vpsrl`,
    `palignr`). The assembler takes
    such a value when it resolves it from symbols defined later (the same byte), but rejects it as a
    known negative number (TRUST.md). The immediate is renamed to a symbol of its own, so that the
    same symbol elsewhere in the instruction (a displacement) keeps its value."""
    m = re.match(r"(?:(?:sh[lr]|sa[lr]|ro[lr]|rc[lr])[bwlq]?d?|bt[src]?[wlq]?|v?ps[lr]l[wdq]|v?palignr) \$(C\d+),", text)
    if not m:
        return text, nums
    v = next((d.partition("=")[2] for d in nums.split(";") if d.partition("=")[0] == m.group(1)), "")
    if not (re.fullmatch(r"-\d+", v) and -128 <= int(v) < 0):
        return text, nums
    return (text[:m.start(1)] + "__cnt" + text[m.end(1):],
            ";".join(d for d in (nums, f"__cnt={int(v) + 256}") if d))


def disassemble(code: bytes, tmp: Path, pc: int = 0) -> list[tuple[int, str]]:
    """The instructions in `code` placed at `pc`, as (length, text)."""
    path = tmp / "y.bin"
    path.write_bytes(code)
    out = subprocess.run(["objdump", "-D", "-b", "binary", "-mi386:x86-64", f"--adjust-vma={pc:#x}", str(path)],
                         capture_output=True, text=True, check=True).stdout
    insns: list[tuple[int, str]] = []
    for line in out.splitlines():
        m = re.match(r"\s*[0-9a-f]+:\t((?:[0-9a-f]{2} )+)\s*(?:\t(.*))?$", line)
        if not m:
            continue
        n = len(m.group(1).split())
        if m.group(2) is None:  # continuation of a long instruction's bytes
            insns[-1] = (insns[-1][0] + n, insns[-1][1])
        else:
            insns.append((n, re.sub(r"\s+", " ", m.group(2)).strip()))
    return insns


def canonical(insns: list[tuple[int, str]], comment: bool = True) -> str | None:
    """The text of a single instruction, with a zero displacement spelled one way (`0x0(%rcx)` and
    `(%rcx)` are the same operand). Without `comment`, objdump's comment (the absolute target of a
    `rip`-relative operand, which depends on the instruction's length) is dropped."""
    if len(insns) != 1:
        return None
    t = insns[0][1] if comment else re.sub(r"\s*#.*$", "", insns[0][1])
    # objdump calls `REX.W B8+r` with a 64-bit immediate, and `A0`-`A3` with a 64-bit address,
    # `movabs`, whatever the value.
    t = re.sub(r"^movabs ", "mov ", t)
    # objdump spells the count of a by-one shift or rotate (`D0`, `D1`) `$1`, and an immediate `$0x1`.
    t = re.sub(r"\$1,", "$0x1,", t)
    return re.sub(r"(?<![0-9a-fx])0x0\(", "(", t)


def apx(code: bytes) -> bool:
    """Whether `code` uses an APX encoding, which the spec does not translate: after the legacy
    prefixes, a REX2 prefix (`D5`), or an EVEX prefix (`62`) in opcode map 4, APX's map for the
    legacy instructions it extends. Kraken's three-register `imul` is APX's new-data-destination
    form, which the assembler accepts and no earlier encoding has. An EVEX prefix in another map is
    an AVX-512 instruction, not APX: one the encoder lacks is a gap."""
    i = 0
    while i < len(code) and code[i] in (0x66, 0x67, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65):
        i += 1
    if i < len(code) and code[i] == 0xD5:
        return True
    return i + 1 < len(code) and code[i] == 0x62 and code[i + 1] & 0x07 == 4


def locked_xchg(code: bytes) -> bool:
    """Whether `code` is an `xchg` with a memory operand (`86`/`87` with ModRM.mod not 3), after
    legacy and REX prefixes. The processor locks it whether or not it has a `lock` prefix, and the
    spec's forms say so (`acquire_lock`); locked accesses are not modelled (GAPS.md, GAP-3), so the
    encoder leaves it out by design, and it is counted apart."""
    i = 0
    while i < len(code) and (code[i] in (0x66, 0x67, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65)
                             or 0x40 <= code[i] <= 0x4F):
        i += 1
    return i + 1 < len(code) and code[i] in (0x86, 0x87) and code[i + 1] >> 6 != 3


def moffs(code: bytes) -> bool:
    """Whether `code` is a `mov` between the accumulator and a 64-bit absolute address (`A0`-`A3`
    with an 8-byte `moffs`, objdump's `movabs`), after legacy and REX prefixes. The assembler emits
    it for an absolute address outside the signed 32-bit range, which no ModRM operand reaches. The
    encoder covers these (`moffsRows`), so an unencodable instruction the assembler takes only this
    way is counted apart, and the count should be 0."""
    i = 0
    while i < len(code) and (code[i] in (0x66, 0x67, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65)
                             or 0x40 <= code[i] <= 0x4F):
        i += 1
    return i < len(code) and code[i] in (0xA0, 0xA1, 0xA2, 0xA3) and len(code) == i + 9


LEGACY = (0x66, 0x67, 0xF2, 0xF3, 0xF0, 0x2E, 0x3E, 0x26, 0x36, 0x64, 0x65)


def truncated_imm(text: str, nums: str, code: bytes) -> bool:
    """Whether the assembler silently truncated `text`'s immediate `$n` to the immediate `code` ends
    with: its last `k` bytes (the fewest that hold `n` modulo `2^(8k)`) while `n` fits in `k` bytes
    neither signed nor unsigned. GNU as does this without a warning for an 8-bit operation's
    immediate up to 16 bits (`addb $65535, %al` is `04 ff`), a 16-bit one's up to 32 bits, and an
    8-bit shift count from -255; the encoder accepts only values that fit (`immOk`, `imm8Ok`), so
    these are outside the claim, by design (GAPS.md, the index). Kraken's fuzzer draws these
    (`--source fuzz`), and the differential test's generator does too, as a difference of labels:
    `nums` holds the values at length 0 (`encodingLines`), so an immediate that depends on the
    instruction's end (`__e`) is `n` plus or minus the length of `code` there."""
    m = re.search(r"\$(-?\d+|C\d+)", text)
    if not m:
        return False
    values = dict(d.split("=", 1) for d in nums.split(";") if d)
    n0 = int(values.get(m.group(1), m.group(1)))
    for n in dict.fromkeys((n0, n0 + len(code), n0 - len(code))):
        for k in (1, 2, 4):
            if len(code) >= k and int.from_bytes(code[-k:], "little") == n % (1 << (8 * k)):
                if not -(1 << (8 * k - 1)) <= n < (1 << (8 * k)):
                    return True
                break
    return False


def operands(text: str) -> list[str]:
    """`text`'s operands: the comma-separated parts after the mnemonic (and any prefixes), with
    commas inside parentheses kept."""
    parts = text.split(None, 1)
    while len(parts) == 2 and parts[0] in ("addr32", "data16", "rep", "repe", "repz", "repne", "repnz", "lock"):
        parts = parts[1].split(None, 1)
    if len(parts) < 2:
        return []
    out, depth, cur = [], 0, ""
    for ch in parts[1]:
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
            continue
        depth += (ch == "(") - (ch == ")")
        cur += ch
    out.append(cur.strip())
    return out


def wrapped_disp(text: str, nums: str) -> bool:
    """Whether `text` has a memory operand whose displacement does not fit in 32 bits signed but lies
    in [-2^32, 2^32), with any registers. GNU as accepts these silently, encoding the displacement
    as the 32-bit value it wraps to (`lea 0x80000000, %edx` is `8d 14 25 00 00 00 80`, its
    displacement sign-extended; `lea 0xffffffff(%r15), %esp` is `41 8d 67 ff`, which with a 64-bit
    base is another address); the encoder accepts only a displacement that fits in 32 bits signed
    (`AddrExpr.ok`), so these are outside the claim, by design (GAPS.md, the index). Only Kraken's
    fuzzer draws these (`--source fuzz`)."""
    values = dict(d.split("=", 1) for d in nums.split(";") if d)
    for op in operands(text):
        m = re.fullmatch(r"\*?(-?\d+|C\d+)(?:\((%\w+)?(?:,(%\w+)(?:,\d+)?)?\))?", op)
        if not m:
            continue
        try:
            n = int(values.get(m.group(1), m.group(1)))
        except ValueError:
            continue
        if -(1 << 32) <= n < (1 << 32) and not -(1 << 31) <= n < (1 << 31):
            return True
    return False


def main(argv: list[str]) -> int:
    source, limit, literal = "own", 40, False
    while argv[:1] in (["--source"], ["--all"], ["--literal-imms"]):
        if argv[0] == "--all":
            limit, argv = None, argv[1:]
        elif argv[0] == "--literal-imms":
            literal, argv = True, argv[1:]
        elif len(argv) >= 2:
            source, argv = argv[1], argv[2:]
        else:
            break
    if source not in ("own", "fuzz"):
        print(f"unknown source {source!r}: own or fuzz")
        return 2
    seed, count = (argv + ["1", "500"][len(argv):])[:2]
    if source == "own":
        cmd, env = ["lake", "exe", "kraken_sdm_diff", "encodings", seed, count], None
    else:
        # Kraken's fuzzer (`fuzz-feed.lean`, next to this script), run by Lean's elaborator.
        cmd = ["lake", "env", "lean", str(HERE / "fuzz-feed.lean")]
        env = {**os.environ, "KRAKEN_SDM_FUZZ": f"encodings {seed} {count}"}
        if literal:
            env["KRAKEN_SDM_FUZZ_LITERAL"] = "1"
    lines = subprocess.run(cmd, capture_output=True, text=True, check=True, env=env,
                           cwd=ROOT).stdout.splitlines()
    unmapped = next((l.split()[2] for l in lines if l.startswith("# unmapped ")), None)
    failures: list[str] = []
    gaps: list[str] = []
    checked = unencoded_ok = numbers_only = apx_only = moffs_only = truncated = 0
    wrapped = locked = 0
    literal_only = 0
    # One line per (instruction, length): the definitions that give an instruction of that length
    # the chosen constant values, and the encoder's encodings of that length under them.
    groups: dict[str, tuple[str, int, list[tuple[str, str, list[bytes]]]]] = {}
    for line in lines:
        if line.count("\t") != 5:
            continue
        k, text, pc, syms, nums, encs = line.split("\t")
        text = gas_syntax(text)
        groups.setdefault(k, (text, int(pc), []))[2].append(
            (syms, nums, sorted({bytes.fromhex(e.replace(" ", "")) for e in encs.split("|") if e != "-"})))
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for text, pc, group in groups.values():
            if not any(encs for _, _, encs in group):
                # No encoding: the toolchain must reject it too, with the labels giving the chosen
                # values.
                syms, nums, _ = group[0]
                ref = assemble(text, tmp, pc, syms)
                if ref is None:
                    ct, cn = count_as_byte(text, nums)
                    ref = assemble(ct, tmp, pc, cn, numbers=True)
                if ref is None:
                    unencoded_ok += 1
                elif apx(ref):
                    apx_only += 1
                elif moffs(ref):
                    moffs_only += 1
                elif locked_xchg(ref):
                    locked += 1
                elif wrapped_disp(text, nums):
                    wrapped += 1
                elif truncated_imm(text, nums, ref):
                    truncated += 1
                # Anything else, including a shape the toolchain takes only with a `67`, is a gap:
                # every instruction with a memory operand is encoded at a 32-bit address size too.
                else:
                    gaps.append(f"{text} with {nums}" if nums else text)
                continue
            checked += 1
            # Under the definitions for a length `n`, the toolchain's bytes may have another length
            # (it picks a long form for a constant defined after the instruction), and then the
            # length-dependent constants have other values. So: some line's definitions must make
            # the toolchain pick that line's length, with bytes among the line's encodings. Every
            # encoding must mean what the toolchain's bytes mean (same text disassembled at `pc`):
            # under the same definitions where the toolchain picks the same length, and otherwise
            # with every symbol defined as the number it stands for, which fixes the values.
            matched = False
            for syms, nums, encs in group:
                if not encs:
                    continue
                n = len(encs[0])
                ref = assemble(text, tmp, pc, syms)
                exact = ref is not None and len(ref) == n
                if not exact:
                    ct, cn = count_as_byte(text, nums)
                    ref = assemble(ct, tmp, pc, cn, numbers=True)
                    if ref is not None and len(ref) == n:
                        numbers_only += 1
                if ref is None and literal:
                    # GNU as range-checks an immediate it knows at parse time more strictly than
                    # one defined later (TRUST.md): retry with the immediate as a later symbol.
                    m = re.search(r"\$(-?\d+)", text)
                    if m:
                        sym_text = text[:m.start()] + "$__imm" + text[m.end():]
                        ref = assemble(sym_text, tmp, pc, ";".join(d for d in (syms, f"__imm=({m.group(1)})") if d))
                        if ref is not None:
                            literal_only += 1
                if ref is None:
                    failures.append(f"{text} at {pc} with {syms}: encoder gives {[e.hex() for e in encs]}, "
                                    "toolchain rejects it")
                    continue
                same = len(ref) == n
                matched = matched or (same and ref in encs)
                want = canonical(disassemble(ref, tmp, pc), comment=same)
                for enc in encs:
                    got = disassemble(enc, tmp, pc)
                    if len(got) != 1 or got[0][0] != len(enc) or canonical(got, comment=same) != want:
                        failures.append(f"{text} with {syms}: {enc.hex()} disassembles to {got}, "
                                        f"toolchain's to {want}")
            if not matched:
                failures.append(f"{text}: the toolchain's encoding is not among the encoder's "
                                f"({[(s, [e.hex() for e in es]) for s, _, es in group]})")
    print(f"{checked} instructions checked against as/objdump; {unencoded_ok} unencodable and "
          f"rejected by the assembler; {apx_only} unencodable and assemblable only with APX; "
          f"{moffs_only} unencodable and assemblable only as a 64-bit-address `movabs`; "
          f"{truncated} unencodable and assemblable only with the immediate truncated; "
          f"{wrapped} unencodable and assemblable only with the displacement wrapped to 32 bits; "
          f"{locked} unencodable by design as an implicitly locked `xchg` with memory (GAP-3); "
          f"{len(gaps)} assemblable but not covered by the encoder; "
          f"{numbers_only} matched in length only with the symbols defined as numbers; "
          + (f"{literal_only} rejected by the assembler only with the immediate as a literal; " if literal else "") +
          f"{len(failures)} failures")
    if unmapped:
        print(f"left out: {unmapped} instructions of constructors not mapped to the spec")
    for f in failures[:limit]:
        print("FAIL", f)
    for g in gaps[:limit and limit // 2]:
        print("NOT COVERED", g)
    # A gap fails too: an instruction the toolchain assembles and the encoder rejects is one the
    # theorems silently say nothing about (`Instr.isEncodable` has no ledger; `Scope.lean`).
    return 1 if failures or gaps else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
