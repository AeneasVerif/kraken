#!/usr/bin/env python3
"""Soundness-fuzzing and baseline-parity mutant runner for CPC (`tools/cpc/`).

Generates single-site proof-corrupting mutations across six soundness-fuzzing
operators:
  * `wrong-premise`       : swap a cited premise with another in-scope fact
  * `flipped-polarity`    : invert resolution polarity or formula negation/truth
  * `dropped-assumption`  : drop an assumption or weaken its body to `true`
  * `swapped-pivot`       : swap or replace a resolution / chain_resolution pivot
  * `bogus-constant`      : perturb non-index int, bitvector, or string literals
  * `unbalanced-step-pop` : delete, duplicate, misplace, or inject `step-pop`

Also supports the six `smtlib-cpc-0.1.0/mutate.py` compatibility corrupters
(`flip-literal`, `rename-term`, `cong-swap-pair`, `drop-premise`, `dup-premise`,
`perturb-args`), reviewed survivor allowlists, and Gate `G1.4` / `G2.3` checks,
verifying **0 unsound accepts** across all soundness-critical mutations.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import csv
from dataclasses import asdict, dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time
from typing import Any, Callable, Iterable, Sequence

if __package__:
    from . import run_corpus
else:
    _THIS_DIR = Path(__file__).resolve().parent
    if str(_THIS_DIR) not in sys.path:
        sys.path.insert(0, str(_THIS_DIR))
    import run_corpus  # type: ignore[no-redef]

SNode = run_corpus.SNode
LineIndex = run_corpus.LineIndex

SOUNDNESS_OPS: tuple[str, ...] = (
    "wrong-premise",
    "flipped-polarity",
    "dropped-assumption",
    "swapped-pivot",
    "bogus-constant",
    "unbalanced-step-pop",
)

COMPAT_OPS: tuple[str, ...] = (
    "flip-literal",
    "rename-term",
    "cong-swap-pair",
    "drop-premise",
    "dup-premise",
    "perturb-args",
)

INDEX_HEADS: frozenset[str] = frozenset(
    {
        "_",
        "declare-const",
        "declare-fun",
        "@bv",
        "@var",
        "extract",
        "zero_extend",
        "sign_extend",
        "repeat",
        "rotate_left",
        "rotate_right",
        "int2bv",
        "int_to_bv",
    }
)

BOOL_HEADS: frozenset[str] = frozenset(
    {
        "=",
        "distinct",
        "not",
        "and",
        "or",
        "xor",
        "=>",
        "ite",
        "<",
        "<=",
        ">",
        ">=",
        "bvult",
        "bvule",
        "bvugt",
        "bvuge",
        "bvslt",
        "bvsle",
        "bvsgt",
        "bvsge",
        "bvcomp",
        "true",
        "false",
    }
)

INT_HEADS: frozenset[str] = frozenset(
    {
        "+",
        "-",
        "*",
        "div",
        "mod",
        "div_total",
        "mod_total",
        "abs",
        "ubv_to_int",
        "bv2nat",
        "sbv_to_int",
    }
)

BV_HEADS: frozenset[str] = frozenset(
    {
        "bvand",
        "bvor",
        "bvxor",
        "bvnand",
        "bvnor",
        "bvxnor",
        "bvadd",
        "bvsub",
        "bvmul",
        "bvudiv",
        "bvurem",
        "bvsdiv",
        "bvsrem",
        "bvsmod",
        "bvshl",
        "bvlshr",
        "bvashr",
        "bvnot",
        "bvneg",
        "concat",
        "extract",
        "zero_extend",
        "sign_extend",
        "repeat",
        "rotate_left",
        "rotate_right",
        "int2bv",
        "int_to_bv",
        "@bv",
        "@var",
        "bvuaddo",
        "bvsaddo",
        "bvumulo",
        "bvsmulo",
    }
)


@dataclass(frozen=True)
class Mutant:
    """Single-site mutated proof script with soundness expectation."""

    op: str
    site: int
    label: str
    text: str
    rule: str = ""
    soundness_critical: bool = True
    expect: str = "reject"  # "reject" | "allow-survive"


def _span_edit(text: str, start: int, end: int, repl: str) -> str:
    return text[:start] + repl + text[end:]


def _iter_atoms(node: SNode) -> Iterable[SNode]:
    stack = [node]
    while stack:
        cur = stack.pop()
        if cur.kind == "a":
            yield cur
        else:
            stack.extend(reversed(cur.kids))


def _iter_walk(node: SNode) -> Iterable[tuple[SNode, SNode | None]]:
    stack: list[tuple[SNode, SNode | None]] = [(node, None)]
    while stack:
        cur, parent = stack.pop()
        yield cur, parent
        if cur.kind == "l":
            for k in reversed(cur.kids):
                stack.append((k, cur))


def _rule_name_of(cmd: SNode) -> str:
    if cmd.head in ("step", "step-pop"):
        return run_corpus.extract_rule_name(cmd) or "?"
    return f"({cmd.head})" if cmd.head else "?"


def _class_of(
    node: SNode,
    consts: dict[str, str],
    defs: dict[str, SNode],
    seen: frozenset[str] = frozenset(),
) -> str:
    if node.kind == "a":
        v = node.val
        if v in ("true", "false"):
            return "Bool"
        if re.fullmatch(r"-?\d+", v):
            return "Int"
        if re.fullmatch(r"#b[01]+", v):
            return f"BV:{len(v) - 2}"
        if re.fullmatch(r"#x[0-9a-fA-F]+", v):
            return f"BV:{4 * (len(v) - 2)}"
        if v in consts:
            return consts[v]
        if v in defs and v not in seen:
            return _class_of(defs[v], consts, defs, seen | {v})
        return "unknown"
    h = node.head
    if h in BOOL_HEADS:
        return "Bool"
    if h in INT_HEADS:
        return "Int"
    if h == "@list":
        return "List"
    if h == "ite" and len(node.kids) >= 3:
        return _class_of(node.kids[2], consts, defs, seen)
    if h in BV_HEADS:
        if h == "@bv" and len(node.kids) >= 3:
            w = node.kids[2]
            if w.kind == "a" and w.val.isdigit():
                return f"BV:{w.val}"
        if h == "extract" and len(node.kids) >= 4:
            hi, lo = node.kids[1], node.kids[2]
            if (
                hi.kind == "a"
                and lo.kind == "a"
                and hi.val.isdigit()
                and lo.val.isdigit()
            ):
                return f"BV:{int(hi.val) - int(lo.val) + 1}"
        for k in node.kids[1:]:
            if k.kind == "a" and k.val != "extract":
                c = _class_of(k, consts, defs, seen)
                if c.startswith("BV:"):
                    return c
        return "BV"
    return "unknown"


def _sort_table(
    cmds: Sequence[SNode],
) -> tuple[dict[str, str], dict[str, str], dict[str, SNode]]:
    consts: dict[str, str] = {}
    defs: dict[str, SNode] = {}
    for c in cmds:
        if c.head == "declare-const" and len(c.kids) >= 3:
            name, sort = c.kids[1].val, c.kids[2]
            if sort.kind == "a" and sort.val in ("Int", "Bool"):
                consts[name] = sort.val
            elif sort.kind == "l" and sort.head == "_" and len(sort.kids) == 3:
                consts[name] = f"BV:{sort.kids[2].val}"
            else:
                consts[name] = "unknown"
        elif c.head == "define" and len(c.kids) >= 4:
            defs[c.kids[1].val] = c.kids[3]
    cls = {n: _class_of(b, consts, defs) for n, b in defs.items()}
    for _ in range(3):
        for n, b in defs.items():
            if cls.get(n) == "unknown":
                cls[n] = _class_of(b, consts, defs)
    return consts, cls, defs


def _referenced_hypotheses(cmds: Sequence[SNode]) -> set[str]:
    refs: set[str] = set()
    for c in cmds:
        if c.head in ("step", "step-pop"):
            prems = run_corpus.split_step_keywords(c)[1].get(":premises")
            if isinstance(prems, SNode) and prems.kind == "l":
                for p in prems.kids:
                    if p.kind == "a":
                        refs.add(p.val)
    return refs


def _node_snippet(text: str, node: SNode) -> str:
    return text[node.start : node.end]


# ---------------------------------------------------------------------------
# Six Soundness-Fuzzing Mutation Operators
# ---------------------------------------------------------------------------


def mutant_wrong_premise(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    **_: Any,
) -> Iterable[Mutant]:
    """Replace one cited premise with a different in-scope hypothesis."""
    frames: list[list[tuple[str, str]]] = [[]]  # list of (hyp_name, concl_text)
    for c in cmds:
        h = c.head
        if h == "assume" and len(c.kids) >= 3 and c.kids[1].kind == "a":
            frames[-1].append((c.kids[1].val, _node_snippet(text, c.kids[2])))
        elif h == "assume-push" and len(c.kids) >= 3 and c.kids[1].kind == "a":
            frames.append([(c.kids[1].val, _node_snippet(text, c.kids[2]))])
        elif h in ("step", "step-pop") and len(c.kids) >= 2 and c.kids[1].kind == "a":
            step_name = c.kids[1].val
            concl, kvs = run_corpus.split_step_keywords(c)
            rule = _rule_name_of(c)
            live = [item for fr in frames for item in fr]
            live_map = dict(live)
            prems = kvs.get(":premises")
            if isinstance(prems, SNode) and prems.kind == "l":
                for i, p in enumerate(prems.kids):
                    if p.kind != "a":
                        continue
                    cur_concl = live_map.get(p.val, "")
                    # Prefer candidates with distinct formulas, then any distinct hyp.
                    distinct_form = [
                        nm for nm, fc in live if nm != p.val and fc != cur_concl
                    ]
                    other_hyps = distinct_form or [nm for nm, _ in live if nm != p.val]
                    # Keep up to 2 deterministic replacements per premise site.
                    for alt in other_hyps[:2]:
                        yield Mutant(
                            op="wrong-premise",
                            site=lidx.line_of(c.start),
                            label=f"prem {i} of {step_name}: {p.val} -> {alt}",
                            text=_span_edit(text, p.start, p.end, alt),
                            rule=rule,
                            soundness_critical=True,
                            expect="reject",
                        )
            concl_txt = _node_snippet(text, concl) if concl is not None else ""
            if h == "step-pop" and len(frames) > 1:
                frames.pop()
            frames[-1].append((step_name, concl_txt))


def mutant_flipped_polarity(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    *,
    referenced_hyps: set[str],
    **_: Any,
) -> Iterable[Mutant]:
    """Flip resolution polarity args, Boolean conclusions, or assumption negations."""
    for c in cmds:
        h = c.head
        line = lidx.line_of(c.start)
        if h == "assume" and len(c.kids) >= 3 and c.kids[1].kind == "a":
            aname = c.kids[1].val
            if aname not in referenced_hyps:
                continue
            body = c.kids[2]
            if body.kind == "l" and body.head == "not" and len(body.kids) == 2:
                repl = _node_snippet(text, body.kids[1])
                lbl = f"assume {aname}: unwrap (not ...)"
            elif body.kind == "a" and body.val in ("true", "false"):
                repl = "false" if body.val == "true" else "true"
                lbl = f"assume {aname}: {body.val} -> {repl}"
            else:
                repl = f"(not {_node_snippet(text, body)})"
                lbl = f"assume {aname}: negate body"
            yield Mutant(
                op="flipped-polarity",
                site=line,
                label=lbl,
                text=_span_edit(text, body.start, body.end, repl),
                rule="(assume)",
                soundness_critical=True,
                expect="reject",
            )
            continue

        if h not in ("step", "step-pop") or len(c.kids) < 2:
            continue
        step_name = c.kids[1].val
        rule = _rule_name_of(c)
        concl, kvs = run_corpus.split_step_keywords(c)

        # (a) Resolution polarity flags inside :args
        if rule in ("resolution", "chain_resolution", "chain_m_resolution"):
            args = kvs.get(":args")
            if isinstance(args, SNode) and args.kind == "l":
                pol_nodes: list[SNode] = []
                if rule == "resolution" and args.kids and args.kids[0].kind == "a":
                    if args.kids[0].val in ("true", "false"):
                        pol_nodes.append(args.kids[0])
                elif rule == "chain_resolution" and args.kids:
                    if args.kids[0].kind == "l" and args.kids[0].head == "@list":
                        pol_nodes.extend(
                            k
                            for k in args.kids[0].kids[1:]
                            if k.kind == "a" and k.val in ("true", "false")
                        )
                elif rule == "chain_m_resolution" and len(args.kids) >= 2:
                    if args.kids[1].kind == "l" and args.kids[1].head == "@list":
                        pol_nodes.extend(
                            k
                            for k in args.kids[1].kids[1:]
                            if k.kind == "a" and k.val in ("true", "false")
                        )
                for idx, pn in enumerate(pol_nodes):
                    new_pol = "false" if pn.val == "true" else "true"
                    yield Mutant(
                        op="flipped-polarity",
                        site=line,
                        label=f"pol {idx} of {step_name}: {pn.val} -> {new_pol}",
                        text=_span_edit(text, pn.start, pn.end, new_pol),
                        rule=rule,
                        soundness_critical=True,
                        expect="reject",
                    )

        # (b) Step conclusion polarity flip
        if concl is not None:
            if concl.kind == "l" and concl.head == "not" and len(concl.kids) == 2:
                repl = _node_snippet(text, concl.kids[1])
                lbl = f"concl {step_name}: unwrap (not ...)"
            elif concl.kind == "a" and concl.val in ("true", "false"):
                repl = "false" if concl.val == "true" else "true"
                lbl = f"concl {step_name}: {concl.val} -> {repl}"
            else:
                repl = f"(not {_node_snippet(text, concl)})"
                lbl = f"concl {step_name}: negate conclusion"
            yield Mutant(
                op="flipped-polarity",
                site=line,
                label=lbl,
                text=_span_edit(text, concl.start, concl.end, repl),
                rule=rule,
                soundness_critical=True,
                expect="reject",
            )


def mutant_dropped_assumption(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    *,
    referenced_hyps: set[str],
    smt2_paired: bool,
    **_: Any,
) -> Iterable[Mutant]:
    """Drop `(assume ...)` commands, weaken assumed bodies to `true`, or drop premises."""
    for c in cmds:
        h = c.head
        line = lidx.line_of(c.start)
        if h == "assume" and len(c.kids) >= 3 and c.kids[1].kind == "a":
            aname = c.kids[1].val
            body = c.kids[2]
            is_ref = aname in referenced_hyps
            crit = is_ref or smt2_paired
            if crit:
                yield Mutant(
                    op="dropped-assumption",
                    site=line,
                    label=f"drop assume {aname}",
                    text=_span_edit(text, c.start, c.end, ""),
                    rule="(assume)",
                    soundness_critical=True,
                    expect="reject",
                )
                if not (body.kind == "a" and body.val == "true"):
                    yield Mutant(
                        op="dropped-assumption",
                        site=line,
                        label=f"weaken assume {aname} -> true",
                        text=_span_edit(text, body.start, body.end, "true"),
                        rule="(assume)",
                        soundness_critical=True,
                        expect="reject",
                    )
        elif h == "assume-push" and len(c.kids) >= 3 and c.kids[1].kind == "a":
            aname = c.kids[1].val
            body = c.kids[2]
            if aname in referenced_hyps and not (body.kind == "a" and body.val == "true"):
                yield Mutant(
                    op="dropped-assumption",
                    site=line,
                    label=f"weaken assume-push {aname} -> true",
                    text=_span_edit(text, body.start, body.end, "true"),
                    rule="(assume-push)",
                    soundness_critical=True,
                    expect="reject",
                )
        elif h in ("step", "step-pop") and len(c.kids) >= 2:
            rule = _rule_name_of(c)
            if rule in ("cong", "nary_cong", "trans"):
                # `cong` often carries unused `refl` premises; only single-premise
                # drops here or mark non-critical if redundant.
                continue
            prems = run_corpus.split_step_keywords(c)[1].get(":premises")
            if isinstance(prems, SNode) and prems.kind == "l" and prems.kids:
                step_name = c.kids[1].val
                for i, p in enumerate(prems.kids):
                    if p.kind == "a":
                        yield Mutant(
                            op="dropped-assumption",
                            site=line,
                            label=f"drop premise {i} ({p.val}) of {step_name}",
                            text=_span_edit(text, p.start, p.end, ""),
                            rule=rule,
                            soundness_critical=True,
                            expect="reject",
                        )


def mutant_swapped_pivot(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    *,
    consts: dict[str, str],
    cls: dict[str, str],
    **_: Any,
) -> Iterable[Mutant]:
    """Swap or corrupt pivot terms in `resolution` / `chain*_resolution` steps."""
    bool_terms = [
        nm for nm, sort in sorted(consts.items()) if sort == "Bool"
    ] + [nm for nm, sort in sorted(cls.items()) if sort == "Bool"]

    for c in cmds:
        if c.head not in ("step", "step-pop") or len(c.kids) < 2:
            continue
        rule = _rule_name_of(c)
        if rule not in ("resolution", "chain_resolution", "chain_m_resolution"):
            continue
        step_name = c.kids[1].val
        line = lidx.line_of(c.start)
        args = run_corpus.split_step_keywords(c)[1].get(":args")
        if not isinstance(args, SNode) or args.kind != "l":
            continue

        if rule == "resolution" and len(args.kids) >= 2:
            piv = args.kids[1]
            piv_txt = _node_snippet(text, piv)
            repls: list[str] = []
            for cand in bool_terms:
                if cand != piv_txt:
                    repls.append(cand)
                    break
            if piv.kind == "l" and piv.head == "not" and len(piv.kids) == 2:
                repls.append(_node_snippet(text, piv.kids[1]))
            else:
                repls.append(f"(not {piv_txt})")
            for alt in repls:
                yield Mutant(
                    op="swapped-pivot",
                    site=line,
                    label=f"resolution pivot of {step_name}: {piv_txt} -> {alt}",
                    text=_span_edit(text, piv.start, piv.end, alt),
                    rule=rule,
                    soundness_critical=True,
                    expect="reject",
                )
        else:
            pol_idx = 0 if rule == "chain_resolution" else 1
            lit_idx = 1 if rule == "chain_resolution" else 2
            if len(args.kids) > lit_idx:
                lits_node = args.kids[lit_idx]
                if lits_node.kind == "l" and lits_node.head == "@list":
                    items = lits_node.kids[1:]
                    for i in range(len(items) - 1):
                        a_txt = _node_snippet(text, items[i])
                        b_txt = _node_snippet(text, items[i + 1])
                        if a_txt != b_txt:
                            swapped = (
                                text[: items[i].start]
                                + b_txt
                                + text[items[i].end : items[i + 1].start]
                                + a_txt
                                + text[items[i + 1].end :]
                            )
                            yield Mutant(
                                op="swapped-pivot",
                                site=line,
                                label=f"swap pivots {i}<->{i+1} of {step_name}",
                                text=swapped,
                                rule=rule,
                                soundness_critical=True,
                                expect="reject",
                            )
                    if items:
                        first_txt = _node_snippet(text, items[0])
                        alt = next((t for t in bool_terms if t != first_txt), f"(not {first_txt})")
                        yield Mutant(
                            op="swapped-pivot",
                            site=line,
                            label=f"replace pivot 0 of {step_name}: {first_txt} -> {alt}",
                            text=_span_edit(text, items[0].start, items[0].end, alt),
                            rule=rule,
                            soundness_critical=True,
                            expect="reject",
                        )
            if len(args.kids) > pol_idx:
                pol_node = args.kids[pol_idx]
                if pol_node.kind == "l" and pol_node.head == "@list":
                    pitems = pol_node.kids[1:]
                    for i in range(len(pitems) - 1):
                        pa = _node_snippet(text, pitems[i])
                        pb = _node_snippet(text, pitems[i + 1])
                        if pa != pb:
                            swapped = (
                                text[: pitems[i].start]
                                + pb
                                + text[pitems[i].end : pitems[i + 1].start]
                                + pa
                                + text[pitems[i + 1].end :]
                            )
                            yield Mutant(
                                op="swapped-pivot",
                                site=line,
                                label=f"swap polarities {i}<->{i+1} of {step_name}",
                                text=swapped,
                                rule=rule,
                                soundness_critical=True,
                                expect="reject",
                            )


def mutant_bogus_constant(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    *,
    referenced_hyps: set[str],
    smt2_paired: bool,
    **_: Any,
) -> Iterable[Mutant]:
    """Perturb non-index numeric, bitvector, and string constants."""
    for c in cmds:
        h = c.head
        if h in ("declare-const", "declare-fun"):
            continue
        is_define = h == "define"
        if is_define and not smt2_paired:
            # Mutating inside a shared `define` uniformly rewrites all callers
            # and can preserve step-only validity (e.g. `(< 0 0)` -> `(< 1 0)`).
            continue
        if h == "assume" and len(c.kids) >= 3 and c.kids[1].kind == "a":
            if not smt2_paired and c.kids[1].val not in referenced_hyps:
                continue

        rule = _rule_name_of(c)
        line = lidx.line_of(c.start)
        for a, parent in _iter_walk(c):
            if a.kind != "a":
                continue
            # Special case: (@bv VAL WIDTH) -> mutate VAL only, never WIDTH!
            if (
                parent is not None
                and parent.head == "@bv"
                and len(parent.kids) == 3
                and a is parent.kids[1]
                and a.val.isdigit()
                and parent.kids[2].val.isdigit()
            ):
                w = int(parent.kids[2].val)
                if w >= 1:
                    nv = (int(a.val) + 1) % (1 << w)
                    yield Mutant(
                        op="bogus-constant",
                        site=line,
                        label=f"@bv val {a.val} -> {nv}",
                        text=_span_edit(text, a.start, a.end, str(nv)),
                        rule=rule,
                        soundness_critical=True,
                        expect="reject",
                    )
                continue

            if parent is not None and parent.head in INDEX_HEADS:
                continue

            if re.fullmatch(r"-?\d+", a.val):
                n = int(a.val)
                m = n + 1 if n == 0 else n - 1
                yield Mutant(
                    op="bogus-constant",
                    site=line,
                    label=f"int {a.val} -> {m}",
                    text=_span_edit(text, a.start, a.end, str(m)),
                    rule=rule,
                    soundness_critical=True,
                    expect="reject",
                )
            elif re.fullmatch(r"#b[01]+", a.val):
                bits = list(a.val[2:])
                bits[-1] = "1" if bits[-1] == "0" else "0"
                new_bv = "#b" + "".join(bits)
                yield Mutant(
                    op="bogus-constant",
                    site=line,
                    label=f"bv {a.val} -> {new_bv}",
                    text=_span_edit(text, a.start, a.end, new_bv),
                    rule=rule,
                    soundness_critical=True,
                    expect="reject",
                )
            elif re.fullmatch(r"#x[0-9a-fA-F]+", a.val):
                nib = int(a.val[-1], 16)
                new_hx = a.val[:-1] + format((nib + 1) & 0xF, "x")
                yield Mutant(
                    op="bogus-constant",
                    site=line,
                    label=f"bv {a.val} -> {new_hx}",
                    text=_span_edit(text, a.start, a.end, new_hx),
                    rule=rule,
                    soundness_critical=True,
                    expect="reject",
                )
            elif len(a.val) >= 2 and a.val.startswith('"') and a.val.endswith('"'):
                repl = '"x"' if a.val == '"__bogus__"' else '"__bogus__"'
                yield Mutant(
                    op="bogus-constant",
                    site=line,
                    label=f"str {a.val} -> {repl}",
                    text=_span_edit(text, a.start, a.end, repl),
                    rule=rule,
                    soundness_critical=True,
                    expect="reject",
                )


def mutant_unbalanced_step_pop(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    **_: Any,
) -> Iterable[Mutant]:
    """Corrupt `assume-push`/`step-pop` balance (delete, duplicate, or inject stray pop/push)."""
    pushes = [i for i, c in enumerate(cmds) if c.head == "assume-push"]
    pops = [i for i, c in enumerate(cmds) if c.head == "step-pop"]

    for idx in pops:
        c = cmds[idx]
        line = lidx.line_of(c.start)
        name = c.kids[1].val if len(c.kids) > 1 and c.kids[1].kind == "a" else "?"
        # 1. Delete `step-pop` -> unclosed scope
        yield Mutant(
            op="unbalanced-step-pop",
            site=line,
            label=f"delete step-pop {name}",
            text=_span_edit(text, c.start, c.end, ""),
            rule="scope",
            soundness_critical=True,
            expect="reject",
        )
        # 2. Duplicate `step-pop` with fresh name -> scope underflow / double pop
        dup_cmd = _span_edit(
            _node_snippet(text, c),
            c.kids[1].start - c.start,
            c.kids[1].end - c.start,
            f"{name}_dup",
        ) if len(c.kids) > 1 and c.kids[1].kind == "a" else _node_snippet(text, c)
        yield Mutant(
            op="unbalanced-step-pop",
            site=line,
            label=f"duplicate step-pop {name}",
            text=_span_edit(text, c.end, c.end, "\n" + dup_cmd),
            rule="scope",
            soundness_critical=True,
            expect="reject",
        )
        # 3. Swap `step-pop` earlier before previous command inside scope
        if idx > 0 and cmds[idx - 1].head in ("step", "step-pop"):
            prev = cmds[idx - 1]
            swapped = (
                text[: prev.start]
                + _node_snippet(text, c)
                + text[prev.end : c.start]
                + _node_snippet(text, prev)
                + text[c.end :]
            )
            yield Mutant(
                op="unbalanced-step-pop",
                site=line,
                label=f"move step-pop {name} before {prev.kids[1].val if len(prev.kids) > 1 else '?'}",
                text=swapped,
                rule="scope",
                soundness_critical=True,
                expect="reject",
            )

    for idx in pushes:
        c = cmds[idx]
        line = lidx.line_of(c.start)
        name = c.kids[1].val if len(c.kids) > 1 and c.kids[1].kind == "a" else "?"
        yield Mutant(
            op="unbalanced-step-pop",
            site=line,
            label=f"delete assume-push {name}",
            text=_span_edit(text, c.start, c.end, ""),
            rule="(assume-push)",
            soundness_critical=True,
            expect="reject",
        )

    # Find a top-level (depth-0) hypothesis and the last step to test pure scope balance.
    depth = 0
    top_hyp = None
    last_cmd = cmds[-1] if cmds else None
    for c in cmds:
        if c.head == "assume-push":
            depth += 1
        elif c.head == "step-pop":
            if depth > 0:
                depth -= 1
            if depth == 0 and len(c.kids) > 1 and c.kids[1].kind == "a":
                top_hyp = c.kids[1].val
        elif depth == 0 and c.head in ("assume", "step") and len(c.kids) > 1 and c.kids[1].kind == "a":
            top_hyp = c.kids[1].val

    if last_cmd is not None:
        line = lidx.line_of(last_cmd.start)
        # Inject an unclosed assume-push at EOF so depth > 0 at termination.
        yield Mutant(
            op="unbalanced-step-pop",
            site=line,
            label="inject unclosed assume-push at EOF",
            text=_span_edit(text, last_cmd.start, last_cmd.start, "(assume-push @bogus_unclosed true)\n"),
            rule="scope",
            soundness_critical=True,
            expect="reject",
        )
        if top_hyp is not None:
            stray = f"\n(step-pop @bogus_unbalanced_pop false :rule scope :premises ({top_hyp}))"
            yield Mutant(
                op="unbalanced-step-pop",
                site=line,
                label="inject stray step-pop on empty scope stack",
                text=_span_edit(text, last_cmd.end, last_cmd.end, stray),
                rule="scope",
                soundness_critical=True,
                expect="reject",
            )


# ---------------------------------------------------------------------------
# `mutate.py` Compatibility Corrupters (for G1.4 / G2.3 baseline parity)
# ---------------------------------------------------------------------------


def compat_flip_literal(
    text: str, cmds: Sequence[SNode], lidx: LineIndex, **_: Any
) -> Iterable[Mutant]:
    for c in cmds:
        rule = _rule_name_of(c)
        for a, parent in _iter_walk(c):
            if a.kind != "a":
                continue
            if a.val in ("true", "false"):
                new = "false" if a.val == "true" else "true"
                yield Mutant(
                    "flip-literal",
                    lidx.line_of(a.start),
                    f"{a.val} -> {new}",
                    _span_edit(text, a.start, a.end, new),
                    rule=rule,
                    soundness_critical=(c.head != "define"),
                )
            elif re.fullmatch(r"-?\d+", a.val) and (
                parent is None or parent.head not in INDEX_HEADS
            ):
                n = int(a.val)
                for m in ((n + 1,) if n == 0 else (n + 1, n - 1)):
                    yield Mutant(
                        "flip-literal",
                        lidx.line_of(a.start),
                        f"{a.val} -> {m}",
                        _span_edit(text, a.start, a.end, str(m)),
                        rule=rule,
                        soundness_critical=(c.head != "define"),
                    )


def compat_rename_term(
    text: str, cmds: Sequence[SNode], lidx: LineIndex, *, cls: dict[str, str], **_: Any
) -> Iterable[Mutant]:
    for c in cmds:
        rule = _rule_name_of(c)
        skip = c.kids[1].start if c.head == "define" and len(c.kids) > 1 else -1
        for a in _iter_atoms(c):
            if a.kind != "a" or not re.fullmatch(r"@t\d+", a.val) or a.start == skip:
                continue
            want = cls.get(a.val, "unknown")
            if want == "unknown":
                continue
            for other, ocls in sorted(cls.items()):
                if other == a.val:
                    continue
                if want == ocls or (
                    want.split(":")[0] == ocls.split(":")[0]
                    and "BV" in want
                    and (":" not in want or ":" not in ocls)
                ):
                    yield Mutant(
                        "rename-term",
                        lidx.line_of(a.start),
                        f"{a.val} -> {other}",
                        _span_edit(text, a.start, a.end, other),
                        rule=rule,
                        soundness_critical=False,
                    )


def compat_cong_swap_pair(
    text: str, cmds: Sequence[SNode], lidx: LineIndex, **_: Any
) -> Iterable[Mutant]:
    producers: dict[str, SNode] = {}
    for c in cmds:
        if c.head in ("step", "step-pop") and len(c.kids) > 1:
            concl, _ = run_corpus.split_step_keywords(c)
            if concl is not None:
                producers[c.kids[1].val] = concl
    for c in cmds:
        if c.head not in ("step", "step-pop") or len(c.kids) < 2:
            continue
        rule = _rule_name_of(c)
        if rule not in ("cong", "nary_cong"):
            continue
        concl, kvs = run_corpus.split_step_keywords(c)
        if concl is not None and concl.kind == "l" and concl.head == "=" and len(concl.kids) == 3:
            a, b = concl.kids[1], concl.kids[2]
            swapped = f"(= {_node_snippet(text, b)} {_node_snippet(text, a)})"
            yield Mutant(
                "cong-swap-pair",
                lidx.line_of(concl.start),
                f"swap the equation of {c.kids[1].val}",
                _span_edit(text, concl.start, concl.end, swapped),
                rule=rule,
                soundness_critical=False,
                expect="allow-survive",
            )
        prems = kvs.get(":premises")
        if isinstance(prems, SNode):
            for p in _iter_atoms(prems):
                prod = producers.get(p.val)
                if prod is not None and prod.kind == "l" and prod.head == "=" and len(prod.kids) == 3:
                    a, b = prod.kids[1], prod.kids[2]
                    swapped = f"(= {_node_snippet(text, b)} {_node_snippet(text, a)})"
                    yield Mutant(
                        "cong-swap-pair",
                        lidx.line_of(prod.start),
                        f"swap the premise {p.val} of {c.kids[1].val}",
                        _span_edit(text, prod.start, prod.end, swapped),
                        rule=rule,
                        soundness_critical=False,
                        expect="allow-survive",
                    )


def compat_drop_premise(
    text: str, cmds: Sequence[SNode], lidx: LineIndex, **_: Any
) -> Iterable[Mutant]:
    for c in cmds:
        if c.head not in ("step", "step-pop") or len(c.kids) < 2:
            continue
        rule = _rule_name_of(c)
        prems = run_corpus.split_step_keywords(c)[1].get(":premises")
        if not isinstance(prems, SNode) or prems.kind != "l":
            continue
        for i, p in enumerate(prems.kids):
            if p.kind == "a":
                yield Mutant(
                    "drop-premise",
                    lidx.line_of(c.start),
                    f"drop premise {i} ({p.val}) of {c.kids[1].val}",
                    _span_edit(text, p.start, p.end, ""),
                    rule=rule,
                    soundness_critical=False,
                )


def compat_dup_premise(
    text: str, cmds: Sequence[SNode], lidx: LineIndex, **_: Any
) -> Iterable[Mutant]:
    for c in cmds:
        if c.head not in ("step", "step-pop") or len(c.kids) < 2:
            continue
        rule = _rule_name_of(c)
        prems = run_corpus.split_step_keywords(c)[1].get(":premises")
        if not isinstance(prems, SNode) or prems.kind != "l":
            continue
        for i, p in enumerate(prems.kids):
            if p.kind == "a":
                yield Mutant(
                    "dup-premise",
                    lidx.line_of(c.start),
                    f"duplicate premise {i} ({p.val}) of {c.kids[1].val}",
                    _span_edit(text, p.end, p.end, " " + p.val),
                    rule=rule,
                    soundness_critical=False,
                    expect="allow-survive",
                )


def compat_perturb_args(
    text: str,
    cmds: Sequence[SNode],
    lidx: LineIndex,
    *,
    consts: dict[str, str],
    cls: dict[str, str],
    **_: Any,
) -> Iterable[Mutant]:
    for c in cmds:
        if c.head not in ("step", "step-pop") or len(c.kids) < 2:
            continue
        rule = _rule_name_of(c)
        args = run_corpus.split_step_keywords(c)[1].get(":args")
        if not isinstance(args, SNode) or args.kind != "l" or not args.kids:
            continue
        name = c.kids[1].val
        line = lidx.line_of(c.start)
        for i, a in enumerate(args.kids):
            if a.kind == "a" and re.fullmatch(r"\d+", a.val):
                n = int(a.val)
                for m in (n + 1, n - 1):
                    if m >= 0:
                        yield Mutant(
                            "perturb-args",
                            line,
                            f"arg {i} of {name}: {n} -> {m}",
                            _span_edit(text, a.start, a.end, str(m)),
                            rule=rule,
                            soundness_critical=False,
                        )
            elif a.kind == "a" and a.val in consts:
                for other, ocls in sorted(consts.items()):
                    if other != a.val and ocls == consts[a.val]:
                        yield Mutant(
                            "perturb-args",
                            line,
                            f"arg {i} of {name}: {a.val} -> {other}",
                            _span_edit(text, a.start, a.end, other),
                            rule=rule,
                            soundness_critical=False,
                        )
            elif a.kind == "a" and re.fullmatch(r"@t\d+", a.val) and a.val in cls:
                for other, ocls in sorted(cls.items()):
                    if other != a.val and ocls == cls[a.val]:
                        yield Mutant(
                            "perturb-args",
                            line,
                            f"arg {i} of {name}: {a.val} -> {other}",
                            _span_edit(text, a.start, a.end, other),
                            rule=rule,
                            soundness_critical=False,
                        )
        for i, a in enumerate(args.kids):
            yield Mutant(
                "perturb-args",
                line,
                f"arg {i} of {name} dropped",
                _span_edit(text, a.start, a.end, ""),
                rule=rule,
                soundness_critical=False,
            )
            yield Mutant(
                "perturb-args",
                line,
                f"arg {i} of {name} duplicated",
                _span_edit(text, a.end, a.end, " " + _node_snippet(text, a)),
                rule=rule,
                soundness_critical=False,
            )


CORRUPTERS: dict[str, Callable[..., Iterable[Mutant]]] = {
    "wrong-premise": mutant_wrong_premise,
    "flipped-polarity": mutant_flipped_polarity,
    "dropped-assumption": mutant_dropped_assumption,
    "swapped-pivot": mutant_swapped_pivot,
    "bogus-constant": mutant_bogus_constant,
    "unbalanced-step-pop": mutant_unbalanced_step_pop,
    "flip-literal": compat_flip_literal,
    "rename-term": compat_rename_term,
    "cong-swap-pair": compat_cong_swap_pair,
    "drop-premise": compat_drop_premise,
    "dup-premise": compat_dup_premise,
    "perturb-args": compat_perturb_args,
}


def generate_mutants(
    text: str,
    *,
    ops: Sequence[str] = SOUNDNESS_OPS,
    max_per_op: int = 24,
    smt2_paired: bool = False,
    kernel_checked_only: bool = False,
) -> list[Mutant]:
    """Generate deterministic single-site mutants for one `.cpc` script."""
    cmds = run_corpus.commands_of(text)
    lidx = LineIndex(text)
    consts, cls, defs = _sort_table(cmds)
    ref_hyps = _referenced_hypotheses(cmds)
    out: list[Mutant] = []
    for op in ops:
        if op not in CORRUPTERS:
            raise ValueError(f"unknown mutation op {op!r}")
        sites = list(
            CORRUPTERS[op](
                text,
                cmds,
                lidx,
                consts=consts,
                cls=cls,
                defs=defs,
                referenced_hyps=ref_hyps,
                smt2_paired=smt2_paired,
            )
        )
        if kernel_checked_only:
            sites = [
                m
                for m in sites
                if m.rule.startswith("(")
                or m.rule in run_corpus.FAMILY_AB_CONSTRUCTORS
            ]
        if max_per_op and len(sites) > max_per_op:
            stride = len(sites) / float(max_per_op)
            sites = [sites[int(i * stride)] for i in range(max_per_op)]
        out.extend(sites)
    return out


# ---------------------------------------------------------------------------
# Mutant Runner, Allowlist & Gate Evaluation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MutantOutcome:
    """Recorded execution result of one mutant against the target checker."""

    fixture: str
    op: str
    site: int
    label: str
    rule: str
    soundness_critical: bool
    outcome: str  # "kill" | "parse-error" | "survive" | "unsound-accept" | "other"
    returncode: int
    wall_ms: float
    detail: str


def _load_allowlist(path: Path | None) -> set[tuple[str, str, str]]:
    """Load reviewed `(fixture, op, label)` allowlist entries (JSON or TSV)."""
    if path is None:
        return set()
    if path.suffix.lower() == ".json":
        data = json.loads(path.read_text(encoding="utf-8"))
        items = data.get("allowlist", data) if isinstance(data, dict) else data
        out: set[tuple[str, str, str]] = set()
        for entry in items:
            if isinstance(entry, dict):
                out.add(
                    (
                        str(entry.get("fixture", "*")),
                        str(entry.get("op", "*")),
                        str(entry.get("label", "*")),
                    )
                )
        return out
    out = set()
    with path.open("r", encoding="utf-8", newline="") as fh:
        for line in fh:
            if not line.strip() or line.startswith("#"):
                continue
            parts = line.rstrip("\n").split("\t")
            fix = parts[0] if len(parts) > 0 else "*"
            op = parts[1] if len(parts) > 1 else "*"
            lbl = parts[2] if len(parts) > 2 else "*"
            out.add((fix, op, lbl))
    return out


def _is_allowlisted(
    allowlist: set[tuple[str, str, str]], fixture: str, op: str, label: str
) -> bool:
    return any(
        (f in ("*", fixture)) and (o in ("*", op)) and (lb in ("*", label))
        for f, o, lb in allowlist
    )


def _eval_checker_on_text(
    cmd_template: str,
    cpc_text: str,
    *,
    smt2_path: Path | None,
    relpath: str,
    timeout: float,
    use_stdin: bool,
    pass_smt2: bool,
    steps_only: bool,
    tmp_dir: Path,
    tag: str,
) -> tuple[run_corpus.ParsedVerdict, run_corpus.ProcRunResult]:
    if use_stdin:
        argv = run_corpus.build_checker_invocation(
            cmd_template,
            Path(relpath),
            smt2_path=smt2_path,
            relpath=relpath,
            use_stdin=True,
            pass_smt2=pass_smt2,
        )
        res = run_corpus.run_checker_process(argv, stdin_text=cpc_text, timeout=timeout)
    else:
        tmp_file = tmp_dir / f"{tag}.cpc"
        tmp_file.write_text(cpc_text, encoding="utf-8")
        try:
            argv = run_corpus.build_checker_invocation(
                cmd_template,
                tmp_file,
                smt2_path=smt2_path,
                relpath=relpath,
                use_stdin=False,
                pass_smt2=pass_smt2,
            )
            res = run_corpus.run_checker_process(argv, timeout=timeout)
        finally:
            try:
                tmp_file.unlink()
            except OSError:
                pass
    parsed = run_corpus.parse_checker_output(res, steps_only=steps_only)
    return parsed, res


def run_mutant_suite(
    items: Sequence[run_corpus.CorpusItem],
    cmd_template: str,
    *,
    ops: Sequence[str] = SOUNDNESS_OPS,
    max_per_op: int = 24,
    jobs: int = 4,
    timeout: float = 30.0,
    use_stdin: bool = False,
    pass_smt2: bool = False,
    steps_only: bool = False,
    allowlist_path: Path | None = None,
    baseline_path: Path | None = None,
    min_kills_per_fixture: int = 0,
    min_total_kills: int = 0,
    kernel_checked_only: bool = False,
    write_mutants_dir: Path | None = None,
) -> dict[str, Any]:
    """Run baseline checks, generate mutants, execute in parallel, and summarize."""
    t0 = time.monotonic()
    allowlist = _load_allowlist(allowlist_path)
    smt2_paired = pass_smt2 or ("{smt2}" in cmd_template)

    with tempfile.TemporaryDirectory(prefix="cpc_mutants_") as tmp_str:
        tmp_dir = Path(tmp_str)

        # 1. Baseline acceptance check: only accepted fixtures are mutated.
        accepted: list[tuple[run_corpus.CorpusItem, str]] = []
        dropped: list[dict[str, str]] = []

        def check_base(idx_item: tuple[int, run_corpus.CorpusItem]) -> tuple[int, str, run_corpus.ParsedVerdict, str]:
            idx, it = idx_item
            txt = it.cpc_path.read_text(encoding="utf-8", errors="replace")
            parsed, _ = _eval_checker_on_text(
                cmd_template,
                txt,
                smt2_path=it.smt2_path,
                relpath=it.relpath,
                timeout=timeout,
                use_stdin=use_stdin,
                pass_smt2=pass_smt2,
                steps_only=steps_only,
                tmp_dir=tmp_dir,
                tag=f"base_{idx}",
            )
            return idx, it.relpath, parsed, txt

        workers = max(1, min(jobs, max(1, len(items))))
        with cf.ThreadPoolExecutor(max_workers=workers) as pool:
            base_res = list(pool.map(check_base, enumerate(items)))
        for idx, rel, parsed, txt in base_res:
            if parsed.verdict == "accept":
                accepted.append((items[idx], txt))
            else:
                dropped.append(
                    {"fixture": rel, "verdict": parsed.verdict, "detail": parsed.detail}
                )

        # 2. Generate all mutants deterministically
        jobs_list: list[tuple[int, run_corpus.CorpusItem, Mutant]] = []
        midx = 0
        for item, txt in accepted:
            for m in generate_mutants(
                txt,
                ops=ops,
                max_per_op=max_per_op,
                smt2_paired=smt2_paired,
                kernel_checked_only=kernel_checked_only,
            ):
                jobs_list.append((midx, item, m))
                midx += 1

        # 3. Execute mutants in parallel
        t_mut = time.monotonic()

        def run_one(job: tuple[int, run_corpus.CorpusItem, Mutant]) -> MutantOutcome:
            jid, item, m = job
            parsed, res = _eval_checker_on_text(
                cmd_template,
                m.text,
                smt2_path=item.smt2_path,
                relpath=item.relpath,
                timeout=timeout,
                use_stdin=use_stdin,
                pass_smt2=pass_smt2,
                steps_only=steps_only,
                tmp_dir=tmp_dir,
                tag=f"mut_{jid}",
            )
            if parsed.verdict in ("timeout", "crash", "error"):
                outcome = "other"
            elif parsed.verdict == "reject":
                outcome = "parse-error" if parsed.is_parse_error else "kill"
            else:  # parsed.verdict == "accept"
                allowed = (
                    (not m.soundness_critical)
                    or (m.expect == "allow-survive")
                    or _is_allowlisted(allowlist, item.relpath, m.op, m.label)
                )
                outcome = "survive" if allowed else "unsound-accept"

            if write_mutants_dir is not None and outcome in ("kill", "unsound-accept"):
                sub = write_mutants_dir / outcome / item.relpath.replace("/", "_")
                sub.mkdir(parents=True, exist_ok=True)
                slug = re.sub(r"[^A-Za-z0-9_.-]", "_", m.label)[:48]
                (sub / f"{m.op}.{m.site}.{slug}.cpc").write_text(
                    m.text, encoding="utf-8"
                )

            return MutantOutcome(
                fixture=item.relpath,
                op=m.op,
                site=m.site,
                label=m.label,
                rule=m.rule,
                soundness_critical=m.soundness_critical,
                outcome=outcome,
                returncode=res.returncode,
                wall_ms=round(res.wall_ms, 3),
                detail=parsed.detail,
            )

        outcomes: list[MutantOutcome] = []
        if jobs_list:
            with cf.ThreadPoolExecutor(max_workers=workers) as pool:
                outcomes = list(pool.map(run_one, jobs_list))
        mut_seconds = round(time.monotonic() - t_mut, 3)

    # 4. Aggregate counts & baseline comparison
    per_fixture: dict[str, dict[str, Any]] = {}
    for item, _ in accepted:
        per_fixture[item.relpath] = {
            "kill": 0,
            "parse-error": 0,
            "survive": 0,
            "unsound-accept": 0,
            "other": 0,
            "killer_ops": set(),
            "unsound_sites": [],
        }

    by_op: dict[str, dict[str, int]] = {}
    for o in outcomes:
        f_rec = per_fixture[o.fixture]
        f_rec[o.outcome] += 1
        if o.outcome in ("kill", "parse-error"):
            f_rec["killer_ops"].add(o.op)
        if o.outcome == "unsound-accept":
            f_rec["unsound_sites"].append(
                {"op": o.op, "site": o.site, "label": o.label, "rule": o.rule}
            )
        op_rec = by_op.setdefault(
            o.op,
            {"kill": 0, "parse-error": 0, "survive": 0, "unsound-accept": 0, "other": 0},
        )
        op_rec[o.outcome] += 1

    failing_bar: list[str] = []
    for fix, rec in sorted(per_fixture.items()):
        rec["killer_ops"] = sorted(rec["killer_ops"])
        rejected_tot = rec["kill"] + rec["parse-error"]
        rec["rejected"] = rejected_tot
        rec["passes_bar"] = rejected_tot >= min_kills_per_fixture
        if not rec["passes_bar"]:
            failing_bar.append(fix)

    counts = {
        k: sum(1 for o in outcomes if o.outcome == k)
        for k in ("kill", "parse-error", "survive", "unsound-accept", "other")
    }

    baseline_regressions: list[str] = []
    if baseline_path is not None:
        baseline_regressions = _compare_with_baseline(
            baseline_path, outcomes, per_fixture, allowlist, min_total_kills
        )

    below_min_kills = (
        min_total_kills > 0 and (counts["kill"] + counts["parse-error"]) < min_total_kills
    )

    passed = (
        counts["unsound-accept"] == 0
        and counts["other"] == 0
        and not failing_bar
        and not baseline_regressions
        and not below_min_kills
        and len(accepted) > 0
    )

    return {
        "schema": 1,
        "passed": passed,
        "seconds": round(time.monotonic() - t0, 3),
        "mutation_seconds": mut_seconds,
        "fixtures_total": len(items),
        "fixtures_accepted": len(accepted),
        "fixtures_dropped": len(dropped),
        "dropped": dropped,
        "mutants": len(outcomes),
        "counts": counts,
        "unsound_accepts": counts["unsound-accept"],
        "by_op": dict(sorted(by_op.items())),
        "min_kills_per_fixture": min_kills_per_fixture,
        "failing_bar": failing_bar,
        "baseline_regressions": baseline_regressions,
        "per_fixture": dict(sorted(per_fixture.items())),
        "outcomes": [asdict(o) for o in outcomes],
    }


def _compare_with_baseline(
    baseline_path: Path,
    outcomes: Sequence[MutantOutcome],
    per_fixture: dict[str, dict[str, Any]],
    allowlist: set[tuple[str, str, str]],
    min_total_kills: int,
) -> list[str]:
    """Check `G1.4` / `G2.3` regression parity against a `mutate.py` baseline."""
    regressions: list[str] = []
    if baseline_path.suffix.lower() == ".tsv":
        # Per-mutant TSV (`fixture, op, line, label, verdict, ...`)
        base_killed: set[tuple[str, str, int, str]] = set()
        with baseline_path.open("r", encoding="utf-8", newline="") as fh:
            for ln in fh:
                if not ln.strip() or ln.startswith("#"):
                    continue
                cols = ln.rstrip("\n").split("\t")
                if len(cols) >= 5 and cols[4] == "kill":
                    base_killed.add((cols[0], cols[1], int(cols[2]), cols[3]))
        for o in outcomes:
            if o.outcome in ("survive", "unsound-accept"):
                if (o.fixture, o.op, o.site, o.label) in base_killed and not _is_allowlisted(
                    allowlist, o.fixture, o.op, o.label
                ):
                    regressions.append(f"{o.fixture}:{o.op}:{o.site}:{o.label}")
        return regressions

    base = json.loads(baseline_path.read_text(encoding="utf-8"))
    if "per_fixture" in base and isinstance(base["per_fixture"], dict):
        base_pf = base["per_fixture"]
        for fix, rec in sorted(per_fixture.items()):
            if fix in base_pf:
                b_kills = int(base_pf[fix].get("kills", base_pf[fix].get("kill", 0)))
                got_rej = rec["kill"] + rec["parse-error"]
                if got_rej < b_kills and not _is_allowlisted(allowlist, fix, "*", "*"):
                    regressions.append(f"{fix}:kills {got_rej} < baseline {b_kills}")
    base_tot_kill = int(base.get("kill", 0))
    got_tot_kill = sum(r["kill"] for r in per_fixture.values())
    if min_total_kills == 0 and base_tot_kill > 0 and len(per_fixture) >= int(base.get("fixtures", 0)):
        if got_tot_kill < base_tot_kill:
            regressions.append(f"total kills {got_tot_kill} < baseline {base_tot_kill}")
    return regressions


def _write_reports(
    summary: dict[str, Any],
    out_json: Path | None,
    out_tsv: Path | None,
    out_md: Path | None,
) -> None:
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    if out_tsv is not None:
        out_tsv.parent.mkdir(parents=True, exist_ok=True)
        cols = [
            "fixture",
            "op",
            "site",
            "label",
            "rule",
            "soundness_critical",
            "outcome",
            "returncode",
            "wall_ms",
            "detail",
        ]
        with out_tsv.open("w", encoding="utf-8", newline="") as fh:
            writer = csv.DictWriter(fh, fieldnames=cols, delimiter="\t", extrasaction="ignore")
            writer.writeheader()
            for row in summary["outcomes"]:
                writer.writerow(row)

    if out_md is not None:
        out_md.parent.mkdir(parents=True, exist_ok=True)
        c = summary["counts"]
        lines = [
            "# CPC Mutation & Soundness-Fuzzing Report",
            "",
            f"- Fixtures: {summary['fixtures_accepted']}/{summary['fixtures_total']} accepted baseline ({summary['fixtures_dropped']} dropped)",
            f"- Mutants: {summary['mutants']} | kill={c['kill']} parse-error={c['parse-error']} survive={c['survive']} **unsound-accept={c['unsound-accept']}** other={c['other']}",
            f"- Status: **{'PASS' if summary['passed'] else 'FAIL'}**",
            "",
            "| operator | kill | parse-error | survive | unsound-accept | other |",
            "| --- | ---: | ---: | ---: | ---: | ---: |",
        ]
        for op, d in sorted(summary["by_op"].items()):
            lines.append(
                f"| `{op}` | {d['kill']} | {d['parse-error']} | {d['survive']} | {d['unsound-accept']} | {d['other']} |"
            )
        out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cmd", required=True, help="checker command (supports {cpc}, {smt2})")
    parser.add_argument(
        "--corpus-dir",
        type=Path,
        default=None,
        help="directory of .cpc fixtures (default: test/cpc/corpus)",
    )
    parser.add_argument("--manifest", type=Path, default=None, help="optional manifest")
    parser.add_argument("--only", action="append", default=[], help="substring filter")
    parser.add_argument("--exclude", action="append", default=[], help="substring exclusion")
    parser.add_argument(
        "--suite",
        choices=("soundness", "compat", "all"),
        default="soundness",
        help="operator preset: soundness (6 fuzzers), compat (mutate.py), or all",
    )
    parser.add_argument(
        "--ops",
        default=None,
        help="comma-separated explicit mutation operator list (overrides --suite)",
    )
    parser.add_argument("--max-per-op", type=int, default=24)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=float, default=30.0)
    parser.add_argument("--stdin", action="store_true")
    parser.add_argument("--pass-smt2", action="store_true")
    parser.add_argument("--steps-only", action="store_true")
    parser.add_argument("--allowlist", type=Path, default=None)
    parser.add_argument("--baseline-summary", type=Path, default=None)
    parser.add_argument("--min-kills", type=int, default=0)
    parser.add_argument("--min-total-kills", type=int, default=0)
    parser.add_argument(
        "--kernel-checked-only",
        action="store_true",
        help="restrict mutations to Family A/B kernel-checked steps (Gate G1.4)",
    )
    parser.add_argument("--write-mutants", type=Path, default=None)
    parser.add_argument("--out-json", type=Path, default=None)
    parser.add_argument("--out-tsv", type=Path, default=None)
    parser.add_argument("--out-md", type=Path, default=None)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args(argv)

    if args.ops:
        ops = tuple(x.strip() for x in args.ops.split(",") if x.strip())
    elif args.suite == "soundness":
        ops = SOUNDNESS_OPS
    elif args.suite == "compat":
        ops = COMPAT_OPS
    else:
        ops = SOUNDNESS_OPS + COMPAT_OPS

    corpus_dir = args.corpus_dir
    if corpus_dir is None and args.manifest is None:
        corpus_dir = Path(__file__).resolve().parents[2] / "test" / "cpc" / "corpus"

    try:
        items = run_corpus.discover_corpus(
            corpus_dir,
            manifest_path=args.manifest,
            only=args.only,
            exclude=args.exclude,
            mode="validate",
        )
    except FileNotFoundError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    if not items:
        print("error: no .cpc fixtures discovered", file=sys.stderr)
        return 2

    summary = run_mutant_suite(
        items,
        args.cmd,
        ops=ops,
        max_per_op=args.max_per_op,
        jobs=args.jobs,
        timeout=args.timeout,
        use_stdin=args.stdin,
        pass_smt2=args.pass_smt2,
        steps_only=args.steps_only,
        allowlist_path=args.allowlist,
        baseline_path=args.baseline_summary,
        min_kills_per_fixture=args.min_kills,
        min_total_kills=args.min_total_kills,
        kernel_checked_only=args.kernel_checked_only,
        write_mutants_dir=args.write_mutants,
    )
    _write_reports(summary, args.out_json, args.out_tsv, args.out_md)

    if not args.quiet:
        c = summary["counts"]
        print(
            f"mutants: {summary['mutants']} across {summary['fixtures_accepted']}/"
            f"{summary['fixtures_total']} fixtures | kill={c['kill']} "
            f"parse-error={c['parse-error']} survive={c['survive']} "
            f"unsound-accept={c['unsound-accept']} other={c['other']} "
            f"({'PASS' if summary['passed'] else 'FAIL'})"
        )
        for op, d in sorted(summary["by_op"].items()):
            print(
                f"  {op:22s} kill={d['kill']:4d} parse={d['parse-error']:4d} "
                f"survive={d['survive']:4d} unsound={d['unsound-accept']:4d} other={d['other']:4d}"
            )
        if summary["baseline_regressions"]:
            print(
                f"baseline regressions: {', '.join(summary['baseline_regressions'][:10])}",
                file=sys.stderr,
            )

    return 0 if summary["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
