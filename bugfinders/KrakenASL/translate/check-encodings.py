#!/usr/bin/env python3
"""Check the encoder against real assemblers, through Kraken's own printer.

`Encode.lean` is hand-written and trusted: the theorems are about the words it gives. The proofs
tie each word to Kraken's semantics, so the encoder cannot be wrong about what a word does without
a proof failing; but nothing in Lean says that the word is what an assembler makes of the
instruction as Kraken writes it. This test does:

    random instruction in scope  --Kraken's printer-->  assembly text  --assembler-->  word
                                 --`encode`------------------------------------------>  word

`lake exe kraken_asl_diff asm SEED COUNT` prints each instruction as `Kraken.AArch64.Print.instr`
prints it (the dialect Kraken's parser reads), its address, and the encoder's word or null. This
script assembles the text at that address with GNU as and with clang (when installed), links at the
address, and compares.

Addresses are written as labels (`Lx<hex>` is at address `<hex>`), as a program writes them; the
linker is given each label's address. Targets outside Kraken's parser's forms
(`ConstExpr.parserForm`: a label plus a constant, a label-free expression, `.` plus a constant, a
difference of labels) are excluded from the theorems (`Instr.excluded`): an assembler reads them
otherwise than Kraken (`ASL_FINDINGS.md`, finding 16). They are assembled too and reported apart,
by shape, as evidence that the exclusion is needed; they never fail the check.

Every class the encoder emits must be compared at least once (raise `--count` if not).

- MISMATCH: an assembler gives a different word. The encoder, Kraken's printer or Kraken's reading
  of the syntax is wrong. Fails.
- UNASSEMBLABLE: the encoder gives a word, and no assembler accepts the text. The encoder's scope
  is wider than the syntax. Fails.
- one assembler rejects, the other agrees: confirmed (a word counts as confirmed when every
  assembler that accepts the text gives it, and at least one does). Reported as "agree, but
  rejected by" the other, by mnemonic, so which assembler confirmed it stays visible; does not fail
  (the assemblers differ, `RATCHET.md`: for example clang rejects `add x0, x1, x2, uxtb`, which GNU
  as accepts and `extRegFits` encodes).
- unencoded: the encoder gives no word and an assembler accepts the text. The headline holds
  vacuously there, so this is allowed only in a named category (`ACCEPTED_UNENCODED`), where the
  assembler rewrites the instruction into another (`RATCHET.md`, "Assembler forms with no
  encoding"). The category is computed from the instruction by `kraken_asl_diff`
  (`unencodedWhy`: the clause of `Instr.inScope` or `Instr.isEncodable` that fails), never from
  the mnemonic. Reported by category; does not fail.
- memory offset beyond 32 bits, truncated by GNU as: the encoder gives no word for an offset outside
  the signed 32-bit range, clang rejects, and GNU as assembles the offset's low 32 bits,
  sign-extended, which is another instruction (`TRUNCATED`). Only Kraken's fuzzer draws these
  (`--source fuzz`). Reported; does not fail when GNU as's word is the encoder's for the truncated
  text, and is NOT COVERED otherwise.
- NOT COVERED: the encoder gives no word, an assembler accepts the text, and its category is not
  one of those: the encoder may be missing a form the toolchain encodes, and the theorems silently
  say nothing about it. Fails.
- LEDGER ACCEPTED: an assembler accepts an instruction the scope ledger lists as having no encoding
  (`Instr.knownGap`, `Scope.lean`: `LDP`, `STP`, `LDPSW` with a register offset, `PRFM` with
  writeback; `kraken_asl_diff` prints them after the random instructions). The ledger's reason is
  wrong. Fails.

The instructions come from the differential test's generator (`rndInstr`,
`bugfinders/KrakenASL/Diff/Kraken.lean`), or with `--source fuzz` from Kraken's own fuzzer (the `Gen`
instances of `KrakenRunnerAArch64.lean`, fed in by `fuzz-feed.lean` next to this script, which
needs `lake build krakenrunner_aarch64`), which draws every constructor with any operands but no
labels; a shape goes unchecked only if both miss it. With `--source fuzz`, instructions out of scope
are not printed (`fuzz-feed.lean` counts them by mnemonic), and a class the fuzzer does not reach is
reported, not failed.

Usage: check-encodings.py [--seed N] [--count N] [--source own|fuzz]
"""

import argparse
import collections
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

# The categories of `unencodedWhy` in which an assembler may accept an instruction the encoder
# rejects, because it turns the text into another instruction or a linker fixes it up:
ACCEPTED_UNENCODED = {
    # An unsigned offset that is negative, not a multiple of the access size or too large: the
    # assembler emits the unscaled form (`LDUR`, `STUR`, ..., and `PRFUM` for `PRFM`, which only GNU
    # as does) when it fits 9 signed bits. Kraken's parser makes the unscaled form itself for a
    # load or store (in scope), and rejects such a `PRFM` offset (Kraken has no `PRFUM`).
    "unsigned offset negative, unaligned or too large",
    # A branch or literal target that is not a multiple of 4 from the instruction, or out of reach:
    # GNU ld drops the low bits, or routes a far `B`/`BL` through a veneer.
    "branch target misaligned or out of reach",
    "address target misaligned or out of reach",
    # An add/subtract immediate of 4096 or more, or negative: the assemblers rewrite it to the
    # shifted form or to the opposite operation.
    "add/sub immediate out of range",
}
# Not in `ACCEPTED_UNENCODED`, whose categories are reasons the encoder gives (`unencodedWhy`) and
# whose rewrites keep the instruction's meaning: GNU as (2.47) silently keeps only the low 32 bits,
# sign-extended, of a memory offset (`ldur x0, [x1, #4294967296]` assembles as `ldur x0, [x1]`), so
# it assembles another instruction than Kraken's (whose parser and clang reject the text). A line
# with such an offset carries `trunc32`, the encoder's word for the truncated text
# (`fuzz-feed.lean`); it is counted here, reported and not failed, only when the encoder gives no
# word, clang rejects, and GNU as gives exactly `trunc32`. Anything else accepted is NOT COVERED.
# `fuzz-feed.lean` adds fixed lines (`regression`) so that every `--source fuzz` run exercises this.
TRUNCATED = "memory offset beyond 32 bits, truncated by GNU as"
BASE = 0x400000
GNU = "aarch64-linux-gnu-"


def tests(seed, count, source="own"):
    if source == "fuzz":
        # Kraken's fuzzer (`fuzz-feed.lean`, next to this script), run by Lean's elaborator, which
        # prints everything `#eval` writes on stdout: the JSON lines, and its counts of what it read
        # back and did not print (out of scope, by mnemonic), which are shown.
        env = {**os.environ, "KRAKEN_ASL_FUZZ": f"encodings {seed} {count}"}
        r = subprocess.run(["lake", "env", "lean", str(Path(__file__).resolve().parent / "fuzz-feed.lean")],
                           cwd=ROOT, check=True, capture_output=True, text=True, env=env)
        out = r.stdout
        print("".join(f"fuzz-feed: {line}\n" for line in out.splitlines()
                      if line.strip() and not line.startswith("{")), end="")
    else:
        exe = ROOT / ".lake/build/bin/kraken_asl_diff"
        cmd = [str(exe)] if exe.exists() else ["lake", "exe", "kraken_asl_diff"]
        out = subprocess.run(cmd + ["asm", str(seed), str(count)], cwd=ROOT, check=True,
                             capture_output=True, text=True).stdout
    rows = [json.loads(line) for line in out.splitlines() if line.startswith("{")]
    return (rows[0]["classes"], [r for r in rows[1:] if "ledger" not in r],
            [r for r in rows[1:] if "ledger" in r])


def assemble(kind, batch, tmp):
    """Assemble `batch` (tests at distinct addresses). Returns {index in batch: word or None}."""
    result = {}
    live = sorted(range(len(batch)), key=lambda k: batch[k]["pc"])
    while live:
        src = tmp / "t.s"
        lines = [".text"]
        where = {}
        for k in live:
            lines.append(f".org {batch[k]['pc'] - BASE:#x}")
            where[len(lines) + 1] = k  # 1-based line of the instruction
            lines.append(batch[k]["asm"])
        src.write_text("\n".join(lines) + "\n")
        obj = tmp / "t.o"
        if kind == "gas":
            cmd = [GNU + "as", "-o", str(obj), str(src)]
        else:
            cmd = ["clang", "--target=aarch64-linux-gnu", "-c", "-o", str(obj), str(src)]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            bad = {int(m) for m in re.findall(r"t\.s:(\d+):(?:\d+:)? ?[Ee]rror", r.stderr)}
            bad = {where[n] for n in bad if n in where}
            if not bad:
                sys.exit(f"{kind}: cannot attribute an error:\n{r.stderr[:2000]}")
            for k in bad:
                result[k] = None
            live = [k for k in live if k not in bad]
            continue
        elf, binf = tmp / "t.elf", tmp / "t.bin"
        # A label `Lx<hex>` is at address `<hex>` (the harness's `Labels` instance).
        syms = sorted({m for k in live for m in re.findall(r"\bLx([0-9a-f]+)\b", batch[k]["asm"])})
        r = subprocess.run([GNU + "ld", f"-Ttext={BASE:#x}", "-e", "0", "-o", str(elf), str(obj)] +
                           [f"--defsym=Lx{m}=0x{m}" for m in syms], capture_output=True, text=True)
        if r.returncode != 0:
            # A relocation that does not fit: find the offending offsets and reject them.
            offs = {int(m, 16) for m in re.findall(r"\(\.text\+0x([0-9a-f]+)\)", r.stderr)}
            bad = {k for k in live if batch[k]["pc"] - BASE in offs}
            if not bad:
                sys.exit(f"{kind}: ld failed:\n{r.stderr[:2000]}")
            for k in bad:
                result[k] = None
            live = [k for k in live if k not in bad]
            continue
        subprocess.run([GNU + "objcopy", "-O", "binary", "-j", ".text", str(elf), str(binf)], check=True)
        data = binf.read_bytes()
        for k in live:
            off = batch[k]["pc"] - BASE
            result[k] = int.from_bytes(data[off:off + 4], "little")
        break
    return result


def shape(text):
    """The shape of an excluded target, from Kraken's printed text."""
    if re.search(r"Lx[0-9a-f]+ - Lx", text):
        return "label - label"
    if "(." in text or "( ." in text:
        return ". + constant"
    if "Lx" in text:
        return "label + constant"
    return "no label"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--source", choices=["own", "fuzz"], default="own")
    args = ap.parse_args()
    kinds = ["gas"] + (["clang"] if shutil.which("clang") else [])
    if not shutil.which(GNU + "as"):
        sys.exit("aarch64-linux-gnu-as not found")
    classes, ts, ledger = tests(args.seed, args.count, args.source)
    # Batches of tests at distinct addresses.
    batches = []
    for t in ts:
        for b in batches:
            if t["pc"] not in b[0]:
                b[0].add(t["pc"])
                b[1].append(t)
                break
        else:
            batches.append(({t["pc"]}, [t]))
    words = {k: [] for k in kinds}
    order = []
    ledger_accepted = []
    with tempfile.TemporaryDirectory() as d:
        for _, batch in batches:
            order += batch
            for kind in kinds:
                r = assemble(kind, batch, Path(d))
                words[kind] += [r[k] for k in range(len(batch))]
        for kind in kinds:
            r = assemble(kind, ledger, Path(d))
            ledger_accepted += [(kind, ledger[k]["asm"], w) for k, w in r.items() if w is not None]
    counts = collections.Counter()
    notes = collections.Counter()
    compared = collections.Counter()
    bad = 0
    regressions_truncated = 0
    excluded = collections.Counter()
    for n, t in enumerate(order):
        got = {k: words[k][n] for k in kinds}
        mn = t["asm"].split()[0]
        if t.get("excluded"):
            acc = [k for k in kinds if got[k] is not None]
            if t["word"] is None:
                v = "unencoded"
            elif not acc:
                v = "rejected by all"
            else:
                v = "; ".join(f"{k} {'agrees' if got[k] == t['word'] else 'DISAGREES'}"
                              for k in acc)
            excluded[f"{shape(t['asm'])}: {v}"] += 1
            continue
        if t["word"] is None:
            if any(w is not None for w in got.values()):
                acc = '+'.join(k for k in kinds if got[k] is not None)
                if "trunc32" in t:
                    # A memory offset outside the signed 32-bit range (only `--source fuzz` draws
                    # one): allowed only as GNU as's truncation, checked word for word, never
                    # through `ACCEPTED_UNENCODED`, whose rewrites assume the whole offset.
                    if (t["trunc32"] is not None and got.get("gas") == t["trunc32"]
                            and got.get("clang") is None):
                        counts[TRUNCATED] += 1
                        notes[f"{TRUNCATED}: {mn}"] += 1
                        if t.get("regression"):
                            regressions_truncated += 1
                    else:
                        counts["NOT COVERED"] += 1
                        bad += 1
                        if bad <= 15:
                            print(f"NOT COVERED at {t['pc']:#x}: {t['asm']}: no encoding ({t['why']}); "
                                  f"accepted by {acc}, not as GNU as's 32-bit truncation "
                                  f"(encoder on the truncated text: {t['trunc32']})")
                elif t["why"] in ACCEPTED_UNENCODED:
                    counts["unencoded"] += 1
                    notes[f"unencoded ({t['why']}), accepted by {acc}: {mn}"] += 1
                else:
                    counts["NOT COVERED"] += 1
                    bad += 1
                    if bad <= 15:
                        print(f"NOT COVERED at {t['pc']:#x}: {t['asm']}: no encoding ({t['why']}); "
                              f"accepted by {acc}")
            else:
                counts["rejected by all"] += 1
            continue
        wrong = {k: w for k, w in got.items() if w is not None and w != t["word"]}
        if wrong:
            counts["MISMATCH"] += 1
            bad += 1
            if bad <= 15:
                print(f"MISMATCH at {t['pc']:#x}: {t['asm']}: encode {t['word']:08x}; " +
                      ", ".join(f"{k} {w:08x}" for k, w in wrong.items()))
        elif all(w is None for w in got.values()):
            counts["UNASSEMBLABLE"] += 1
            bad += 1
            if bad <= 15:
                print(f"UNASSEMBLABLE at {t['pc']:#x}: {t['asm']}: encode {t['word']:08x}")
        else:
            counts["agree"] += 1
            compared[t["cls"]] += 1
            for k, w in got.items():
                if w is None:
                    notes[f"agree, but rejected by {k}: {mn}"] += 1
    print(f"[{'+'.join(kinds)}] tests {len(order)}; {dict(counts)}")
    for note, c in sorted(notes.items()):
        print(f"  {note}: {c}")
    print("  excluded targets (not checked; ASL_FINDINGS.md, finding 16): "
          f"{sum(excluded.values())}")
    for note, c in sorted(excluded.items()):
        print(f"    {note}: {c}")
    print(f"  ledger, no encoding: {len(ledger)} instructions, accepted by an assembler: "
          f"{len(ledger_accepted)}")
    for kind, text, w in ledger_accepted:
        bad += 1
        print(f"LEDGER ACCEPTED: {kind} accepts {text} ({w:08x}); Instr.knownGap says no encoding")
    if not ledger:
        bad += 1
        print("LEDGER: kraken_asl_diff printed no ledger instructions")
    if args.source == "fuzz":
        # Each fixed line is classified like the others (a wrong word fails above); a GNU as that
        # stops truncating rejects them, which is reported here and does not fail.
        regs = sum(1 for t in order if t.get("regression"))
        print(f"  fixed lines with offsets beyond 32 bits: {regs}, {TRUNCATED}: {regressions_truncated}")
        if not regs:
            bad += 1
            print("REGRESSION: fuzz-feed.lean printed no fixed lines")
    missing = [c for c in classes if compared[c] == 0]
    print(f"  classes compared: {len(classes) - len(missing)} of {len(classes)}" +
          (f"; least {min(compared.values())}" if compared else ""))
    if missing and args.source == "fuzz":
        # Kraken's fuzzer draws what its `Gen` instances reach (no labels, so no load (literal));
        # the differential test's generator is the one held to every class.
        print(f"  not reached by Kraken's fuzzer: {missing}")
        missing = []
    elif missing:
        print(f"NOT COMPARED: {missing}")
    return 1 if bad or missing else 0


if __name__ == "__main__":
    sys.exit(main())
