#!/usr/bin/env python3
"""Check the exclusions of `Generated/Encodings.lean` against disassemblers.

`translate/encodings.py` reads Arm's constraints on encoding fields (diagram cells such as
`!= 11xxx`, and the encoding index's `<decode_constraint>`s) into each encoding's exclusions:
words that have the encoding's fixed bits but are not instances of it. An exclusion read wrongly
would remove real instances of an instruction. This script samples words inside every exclusion of
every encoding in `Encoding.all` (several per exclusion, deterministically), disassembles them with
GNU objdump and with llvm-objdump (when installed), without aliases, and reports any word that a
disassembler decodes as the excluded instruction (same mnemonic). That verdict is counted only for
an encoding the disassembler recognises (it decodes some word of the encoding, outside the
exclusions, with its mnemonic); the others are listed as uncalibrated. It also reports which sampled
words no encoding claims any more (some encoding claimed them before the exclusions): these should
be unallocated or another instruction's space.

Disassemblers are independent of Arm's XML but not authoritative; a reported word is a lead to
check against the Arm ARM, not a verdict.

It first audits that the XML is in the form `encodings.py` reads: every diagram box with a
`constraint` attribute has it as a `!=` cell (and every such cell has the attribute), no encoding is
in two sections of the encoding index, and the counts of encodings with exclusions and of
exclusions are the pinned ones. A change of format fails here rather than silently.

Usage: check-constraints.py [--per 6] [--seed 1]   (after prepare.py)
Exit status 1 if an audit fails, if `NOP`'s word is not `nop` to every disassembler, or if a
disassembler decodes an excluded word as the excluded instruction.
"""
import argparse
import random
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

KRAKEN_ASL = Path(__file__).resolve().parent.parent
GEN = KRAKEN_ASL / "Generated" / "Encodings.lean"
ISA = next((KRAKEN_ASL / ".cache" / "spec").glob("ISA_A64_xml_A_profile-*"))
GNU = "aarch64-linux-gnu-objdump"
LLVM = next((t for t in ("llvm-objdump", "llvm-objdump-21", "llvm-objdump-19") if shutil.which(t)),
            None)


def read_all():
    """`Encoding.all` from the generated file: (name, mask, value, exclusions)."""
    src = GEN.read_text()
    src = src[src.index("def Encoding.all0"):]
    enc = re.compile(r'⟨"([^"]+)", 0x([0-9a-f]{8})#32, 0x([0-9a-f]{8})#32, \[([^\]]*)\]⟩')
    pair = re.compile(r"\(0x([0-9a-f]{8})#32, 0x([0-9a-f]{8})#32\)")
    return [(n, int(m, 16), int(v, 16), [(int(a, 16), int(b, 16)) for a, b in pair.findall(x)])
            for n, m, v, x in enc.findall(src)]


def mnemonics():
    """Each encoding's mnemonic, from the XML."""
    out = {}
    for f in sorted(ISA.glob("*.xml")):
        root = ET.parse(f).getroot()
        if root.tag != "instructionsection":
            continue
        for e in root.iter("encoding"):
            for dv in e.iter("docvar"):
                if dv.get("key") == "mnemonic":
                    out[e.get("name")] = dv.get("value").lower()
    return out


def matches(e, w):
    _, m, v, ex = e
    return w & m == v and all(w & a != b for a, b in ex)


def sample(rng, m, v, xm, xv, n):
    """Up to `n` distinct words with the fixed bits (m, v) inside the exclusion (xm, xv)."""
    if (m & xm) & (v ^ xv):
        return []
    fm, fv = m | xm, (v & m) | (xv & xm)
    free = [b for b in range(32) if not fm >> b & 1]
    out = {fv}
    for _ in range(4 * n):
        if len(out) >= n:
            break
        w = fv
        for b in free:
            w |= rng.getrandbits(1) << b
        out.add(w)
    return sorted(out)


def disassemble(tool, words, aliases=False):
    """The mnemonic each word disassembles to, without aliases (or with, if `aliases`). The words are put in an object
    file with `.inst` (as data the disassembler decodes as code)."""
    with tempfile.TemporaryDirectory() as d:
        src, obj = Path(d, "w.s"), Path(d, "w.o")
        src.write_text(".text\n" + "".join(f".inst 0x{w:08x}\n" for w in words))
        subprocess.run(["aarch64-linux-gnu-as", "-o", str(obj), str(src)], check=True)
        opt = [] if aliases else ["-M", "no-aliases"]
        if tool == GNU:
            cmd = [GNU, "-d", *opt, str(obj)]
        else:
            cmd = [tool, "-d", "--mattr=+all", *opt, str(obj)]
        text = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
    out = {}
    for line in text.splitlines():
        m = re.match(r"\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} ){3}[0-9a-f]{2}|[0-9a-f]{8})\s+(\S+)", line)
        if not m:
            continue
        idx = int(m.group(1), 16) // 4
        if idx < len(words):
            out[words[idx]] = m.group(3).lower()
    return out


PINNED_ENCODINGS = 222   # encodings in `Encoding.all` with an exclusion
PINNED_EXCLUSIONS = 280  # exclusions in `Encoding.all`
NOP_WORD = 0xd503201f


def audit():
    """Checks that the XML is in the form `encodings.py` reads; any change fails loudly."""
    errors = []
    # (a) Every diagram box with a `constraint` attribute has the same constraint as a `!=` cell,
    # and every `!=` cell is in such a box: the cells are what `encodings.py` reads.
    for f in sorted(ISA.glob("*.xml")):
        root = ET.parse(f).getroot()
        if root.tag != "instructionsection":
            continue
        for b in root.iter("box"):
            cons = (b.get("constraint") or "").strip()
            cells = [(c.text or "").strip() for c in b.findall("c")]
            neq = [c for c in cells if c.startswith("!=")]
            if cons and cons not in neq:
                errors.append(f"{f.name}: box {b.get('name')}: constraint {cons!r} has no cell")
            if neq and not cons:
                errors.append(f"{f.name}: box {b.get('name')}: cell {neq} without a constraint")
    # (b) No encoding is in more than one section of the encoding index (its index constraints
    # are those of its one section).
    idx = ET.parse(ISA / "encodingindex.xml").getroot()
    seen = {}
    for sect in idx.iter("iclass_sect"):
        for tr in sect.iter("tr"):
            n = tr.get("encname")
            if n and seen.setdefault(n, sect.get("id")) != sect.get("id"):
                errors.append(f"encodingindex.xml: {n} in sections {seen[n]} and {sect.get('id')}")
    return errors


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--per", type=int, default=6, help="words sampled per exclusion")
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    if not shutil.which(GNU):
        sys.exit(f"{GNU} not found")
    errors = audit()
    rng = random.Random(args.seed)
    encs = read_all()
    mn = mnemonics()
    tools = [GNU] + ([LLVM] if LLVM else [])
    # (c) Pinned counts.
    n_enc = sum(1 for e in encs if e[3])
    n_ex = sum(len(e[3]) for e in encs)
    if (n_enc, n_ex) != (PINNED_ENCODINGS, PINNED_EXCLUSIONS):
        errors.append(f"counts changed: {n_enc} encodings with {n_ex} exclusions, pinned "
                      f"{PINNED_ENCODINGS} and {PINNED_EXCLUSIONS}")
    print(f"audits: constraint attributes and cells agree; no encoding in two index sections; "
          f"pinned counts ({PINNED_ENCODINGS} encodings, {PINNED_EXCLUSIONS} exclusions): "
          f"{'FAILED' if errors else 'ok'}")
    rows = []  # (encoding, exclusion, word): words inside an exclusion
    calib = []  # (encoding, word): words of the encoding (outside every exclusion)
    empty = []
    for e in encs:
        n, m, v, ex = e
        if not ex:
            continue
        for xm, xv in ex:
            ws = sample(rng, m, v, xm, xv, args.per)
            if not ws:
                empty.append((n, xm, xv))
            rows += [(n, (xm, xv), w) for w in ws]
        got = []
        for _ in range(64 * args.per):
            if len(got) >= args.per:
                break
            w = v | (rng.getrandbits(32) & ~m)
            if matches(e, w):
                got.append(w)
        calib += [(n, w) for w in got]
    words = sorted({w for _, _, w in rows} | {w for _, w in calib} | {NOP_WORD})
    dis = {t: disassemble(t, words) for t in tools}
    # An encoding is calibrated for a disassembler when it decodes some word of the encoding with
    # the encoding's mnemonic: only then does "an excluded word is not decoded as it" say anything.
    calibrated = {(n, t) for n, w in calib for t in tools if dis[t].get(w) == mn.get(n)}
    bad, sibling, unclaimed = [], [], {}
    checked = set()
    for n, x, w in rows:
        claim = [e[0] for e in encs if matches(e, w)]
        for t in tools:
            if (n, t) not in calibrated:
                continue
            checked.add(n)
            got = dis[t].get(w, "?")
            if got == mn.get(n, "\0"):
                same = [c for c in claim if mn.get(c) == got]
                (sibling if same else bad).append((n, x, w, t, got, same))
        if not claim:
            unclaimed.setdefault(n, []).append((w, {t: dis[t].get(w, "?") for t in tools}))
    with_ex = sorted({e[0] for e in encs if e[3]})
    uncal = [n for n in with_ex if not any((n, t) in calibrated for t in tools)]
    print(f"encodings with exclusions: {n_enc} of {len(encs)}; exclusions: {n_ex}; "
          f"sampled words: {len(words)}; disassemblers: {', '.join(tools)}")
    print(f"calibrated (a disassembler decodes a word of the encoding as it): "
          f"{len(with_ex) - len(uncal)} of {len(with_ex)}, of which {len(checked)} have words "
          f"inside an exclusion to check; uncalibrated: {len(uncal)}")
    print("  uncalibrated: " + " ".join(uncal))
    for n, xm, xv in empty:
        print(f"exclusion on bits the encoding fixes otherwise (no word to sample): {n} "
              f"(0x{xm:08x}, 0x{xv:08x})")
    print(f"words some encoding claimed before and none claims now: "
          f"{sum(len(v) for v in unclaimed.values())}, from {len(unclaimed)} encodings")
    undecoded = {".inst", "<unknown>", "?", "udf"}
    decoded = [(n, w, d) for n, ws in unclaimed.items() for w, d in ws
               if any(v not in undecoded for v in d.values())]
    print(f"  of which a disassembler decodes as some instruction: {len(decoded)}")
    for n, w, d in decoded:
        print(f"    {n}: 0x{w:08x} -> " + ", ".join(f"{Path(t).name}: {v}" for t, v in d.items()))
    sib = sorted({(n, w, tuple(same)) for n, _, w, _, _, same in sibling})
    print(f"excluded words decoded with the excluded encoding's mnemonic, but claimed by another "
          f"encoding of that mnemonic (another form of the instruction): {len(sib)}")
    for n, w, same in sib[:20]:
        print(f"  {n}: 0x{w:08x} is {', '.join(same)}")
    # The one exclusion the proofs rely on: the extended hints' keeps NOP's word out of HINTE.
    nop = {Path(t).name: disassemble(t, [NOP_WORD], aliases=True).get(NOP_WORD, "?")
           for t in tools}
    print(f"extended hints (relied on by decode_covered): Arm's encoding-index constraint, and "
          f"0x{NOP_WORD:08x} disassembles as " + ", ".join(f"{t}: {v}" for t, v in nop.items()))
    if any(v != "nop" for v in nop.values()):
        errors.append(f"0x{NOP_WORD:08x} is not `nop` for every disassembler: {nop}")
    if bad:
        errors.append(f"EXCLUDED WORDS DECODED AS THE EXCLUDED INSTRUCTION: {len(bad)}")
        for n, (xm, xv), w, t, got, _ in bad:
            print(f"  {n} (0x{xm:08x}, 0x{xv:08x}): 0x{w:08x} -> {Path(t).name}: {got}")
    if errors:
        print("\n".join(errors))
        sys.exit(1)
    print("no excluded word of a calibrated encoding decodes as the excluded instruction")


if __name__ == "__main__":
    main()
