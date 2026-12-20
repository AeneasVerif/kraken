#!/usr/bin/env python3
"""Generate the per-function part of `Proofs/NoRetired.lean`.

`step` takes an end of the instruction with reason `Retired` as normal completion, so the faults
that completeness relies on must be other exceptions: `NR` (no behaviour throws that exception) of
the memory check and of the stack alignment fault, and of every function they call. This script
walks the generated spec's call graph from those roots and writes one lemma per function, callees
first (in the order of `Generated/Spec.lean`), each proved by unfolding the function and running
the `nr` tactic; a fuel-recursive `mutual` group gets one lemma per member for fuel 0 and for
fuel + 1 (from the members' lemmas at fuel), and an induction. The script only chooses the list
and the shape: Lean proves every lemma. It fails if a root reaches `EndOfInstruction`.

    gen-noretired.py           rewrite the part after the marker line of Proofs/NoRetired.lean
    gen-noretired.py --check   fail if the file differs from what this script writes
"""
import re
import sys
from pathlib import Path

KRAKEN_ASL = Path(__file__).resolve().parent.parent
SPEC = KRAKEN_ASL / "Generated" / "Spec.lean"
OUT = KRAKEN_ASL / "Proofs" / "NoRetired.lean"
ROOTS = ["AArch64_SPAlignmentFault", "KrakenMemCheck"]
MARKER = "/-! ## The generated spec's functions -/\n"


def generate(spec, roots):
    """The lemmas, as Lean text."""
    lines = open(spec).read().split('\n')

    # Split into definitions; remember mutual blocks.
    defs = {}      # name -> (header, body text)
    order = []
    group_of = {}  # name -> group id
    groups = []
    cur = None
    in_mutual = None
    hdr_re = re.compile(r'^(?:private |partial |noncomputable )*(?:def|abbrev) («[^»]+»|[^\s(:]+)')
    for ln in lines:
        if ln.strip() == 'mutual':
            in_mutual = []
            groups.append(in_mutual)
            cur = None
            continue
        if ln.strip() == 'end' and in_mutual is not None:
            in_mutual = None
            cur = None
            continue
        m = hdr_re.match(ln)
        if m:
            cur = m.group(1)
            defs[cur] = [ln]
            order.append(cur)
            if in_mutual is not None:
                in_mutual.append(cur)
                group_of[cur] = len(groups) - 1
            continue
        if ln and not ln[0].isspace() and not ln.startswith('|'):
            cur = None
            continue
        if cur is not None:
            defs[cur].append(ln)

    text = {n: '\n'.join(v) for n, v in defs.items()}
    tok = re.compile(r'«[^»]+»|[A-Za-z_][\w\.\-]*')


    def sig(n):
        """The binders and result type of `n`'s header."""
        t = text[n]
        head = t[:t.index(':=')] if ':=' in t else t
        return head


    def is_m(n):
        return re.search(r'\)\s*:\s*M\b|^\S*(?:def|abbrev) \S+\s*:\s*M\b', sig(n).split('\n')[0] + ' ' + ' '.join(sig(n).split('\n')[1:])) is not None


    def arity(n):
        h = sig(n)
        h = h[h.index(n) + len(n):]
        depth = 0
        count = 0
        i = 0
        # top-level binder groups before the final ':'
        groups_ = re.findall(r'\(([^()]*(?:\([^()]*\)[^()]*)*)\)', h.split(': M')[0])
        for g in groups_:
            names = g.split(':')[0].split()
            count += len(names)
        return count


    names = set(defs)


    def callees(n):
        body = text[n]
        body = body[body.index(n) + len(n):]
        body = re.sub(r'"(?:[^"\\]|\\.)*"', '""', body)
        return {t for t in tok.findall(body) if t in names and t != n}


    seen = set()
    st = list(roots)
    while st:
        n = st.pop()
        if n in seen:
            continue
        seen.add(n)
        st += list(callees(n))
        if n in group_of:
            st += groups[group_of[n]]

    mfuns = [n for n in order if n in seen and is_m(n) and n != 'throwExn']
    assert 'EndOfInstruction' not in seen, 'a root reaches EndOfInstruction'


    def lname(n):
        if n.startswith('«'):
            return '«nr_' + n[1:]
        return 'nr_' + n


    def stmt(n, args=None):
        k = arity(n)
        vs = [f'a{i}' for i in range(k)]
        if args is not None:
            vs = args + vs[len(args):]
        app = ' '.join([n] + vs)
        if k:
            return f'∀ {" ".join(vs)}, NR ({app})' if args is None else f'NR ({app})'
        return f'NR {n}'


    def nrt(cs):
        cs = sorted(cs)
        return 'nr'


    out = []
    done_groups = set()
    for n in mfuns:
        if n in group_of:
            g = group_of[n]
            if g in done_groups:
                continue
            done_groups.add(g)
            members = [x for x in groups[g] if is_m(x)]
            ext = set()
            for x in members:
                ext |= {c for c in callees(x) if c in seen and is_m(c) and c not in members and c != 'throwExn'}
            conj = []
            for x in members:
                k = arity(x)
                vs = [f'a{i}' for i in range(k - 1)]
                app = ' '.join([x, 'fuel'] + vs)
                conj.append(f'(∀ {" ".join(vs)}, NR ({app}))' if vs else f'NR ({app})')
            gname = lname(members[0]) + '_group'
            conjs = conj
            extl = [lname(c) for c in sorted(ext)]
            ihs = [f'ih{i}' for i in range(len(members))]
            for x in members:
                k = arity(x)
                vs = [f'a{i}' for i in range(k - 1)]
                q = f'∀ {" ".join(vs)}, ' if vs else ''
                intro = f'  intro {" ".join(vs)}\n' if vs else ''
                out.append(f'theorem {lname(x)}_zero : {q}NR ({" ".join([x, "0"] + vs)}) := by\n{intro}  simp -zeta only [{x}]\n  {nrt(extl)}\n')
                hyps = ' '.join(f'(_{h} : {c})' for h, c in zip(ihs, conjs))
                out.append(f'theorem {lname(x)}_succ (fuel : Nat) {hyps} :\n    {q}NR ({" ".join([x, "(fuel + 1)"] + vs)}) := by\n{intro}  simp -zeta only [{x}]\n  {nrt(ihs + extl)}\n')
            out.append(f'theorem {gname} (fuel : Nat) :\n    ' + ' ∧\n    '.join(conj) + ' := by')
            out.append('  induction fuel with')
            out.append('  | zero => exact ⟨' + ', '.join(f'{lname(x)}_zero' for x in members) + '⟩')
            out.append('  | succ fuel ih =>')
            out.append('    obtain ⟨' + ', '.join(ihs) + '⟩ := ih')
            out.append('    exact ⟨' + ',\n      '.join(f'{lname(x)}_succ fuel {" ".join(ihs)}' for x in members) + '⟩')
            for i, x in enumerate(members):
                k = arity(x)
                sel = '.2' * i + ('.1' if i < len(members) - 1 else '')
                vs = [f'a{j}' for j in range(k - 1)]
                s = f'∀ fuel {" ".join(vs)}, NR ({" ".join([x, "fuel"] + vs)})'
                out.append(f'theorem {lname(x)} : {s} :=\n  fun fuel => ({gname} fuel){sel}')
            out.append('')
            continue
        cs = {c for c in callees(n) if c in seen and is_m(c) and c != 'throwExn'}
        k = arity(n)
        intro = f'  intro {" ".join(f"a{i}" for i in range(k))}\n' if k else ''
        out.append(f'theorem {lname(n)} : {stmt(n)} := by\n{intro}  unfold {n}\n  {nrt([lname(c) for c in cs])}\n')

    return "\n".join(out) + "\n"


def main():
    text = OUT.read_text()
    head = text[:text.index(MARKER) + len(MARKER)]
    new = head + "\n" + generate(SPEC, ROOTS) + "\nend KrakenASL.Spec\n"
    if "--check" in sys.argv[1:]:
        if new != text:
            sys.exit(f"{OUT} is out of date: run {Path(__file__).name}")
        return
    OUT.write_text(new)


if __name__ == "__main__":
    main()
