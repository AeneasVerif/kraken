#!/usr/bin/env python3
"""Comprehensive unit & integration test suite for `tools/cpc/`."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools.cpc import gen_scale, run_corpus, run_mutants  # noqa: E402


# ---------------------------------------------------------------------------
# Real corpus fixtures (verbatim snippets from smtlib-cpc-0.1.0, self-contained)
# ---------------------------------------------------------------------------

REAL_FIXTURES: dict[str, tuple[str | None, str]] = {
    "tactic/gate/g044": (
        """\
(set-logic ALL)
(assert (< 0 0))
(assert (not false))
(check-sat)
""",
        """\
(define @t1 () (< 0 0))
(assume @p1 @t1)
(assume @p2 (not false))
(step @p3 (= @t1 false) :rule evaluate :args (@t1))
(step @p4 false :rule eq_resolve :premises (@p1 @p3))
""",
    ),
    "tactic/gate/g134": (
        """\
(set-logic ALL)
(declare-const x (_ BitVec 4))
(assert (= x (_ bv1 4)))
(assert (not (= x (_ bv1 4))))
(check-sat)
""",
        """\
(declare-const x (_ BitVec 4))
(define @t1 () (= x #b0001))
(assume @p1 @t1)
(assume @p2 (not @t1))
(step @p3 false :rule contra :premises (@p1 @p2))
""",
    ),
    "examples/scope": (
        None,
        """\
(declare-const a Int)
(declare-const b Int)
(assume-push @p0 (= a b))
(step @p1 (= b a) :rule symm :premises (@p0))
(step-pop @p2 (=> (= a b) (= b a)) :rule scope :premises (@p1))
(assume @n (not (=> (= a b) (= b a))))
(step @p3 false :rule contra :premises (@p2 @n))
""",
    ),
    "tactic/accepted/bv_bvult-large-triv": (
        None,
        """\
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(define @t1 () (bvadd x y))
(define @t2 () (bvand @t1 @t1))
(define @t3 () (bvadd @t2 @t2))
(define @t4 () (bvand @t3 @t3))
(define @t5 () (bvadd @t4 @t4))
(define @t6 () (bvand @t5 @t5))
(define @t7 () (bvadd @t6 @t6))
(define @t8 () (bvand @t7 @t7))
(define @t9 () (bvadd @t8 @t8))
(define @t10 () (bvand @t9 @t9))
(define @t11 () (bvadd @t10 @t10))
(define @t12 () (bvand @t11 @t11))
(define @t13 () (bvadd @t12 @t12))
(define @t14 () (bvand @t13 @t13))
(define @t15 () (bvadd @t14 @t14))
(define @t16 () (bvand @t15 @t15))
(define @t17 () (bvadd @t16 @t16))
(define @t18 () (bvand @t17 @t17))
(define @t19 () (bvadd @t18 @t18))
(define @t20 () (bvand @t19 @t19))
(define @t21 () (bvult @t20 #b00000000))
(define @t22 () (@bv 0 8))
(define @t23 () (bvult @t20 @t22))
(define @t24 () (= @t23 false))
(define @t25 () (= @t21 false))
(assume @p1 @t21)
(step @p2 (= false false) :rule refl :args (false))
(step @p3 (= @t22 #b00000000) :rule evaluate :args (@t22))
(step @p4 (= #b00000000 @t22) :rule symm :premises (@p3))
(step @p5 (= @t20 @t20) :rule refl :args (@t20))
(step @p6 (= @t21 @t23) :rule cong :premises (@p5 @p4) :args (@t21))
(step @p7 (= @t25 @t24) :rule cong :premises (@p6 @p2) :args (@t25))
(step @p8 (= @t24 @t25) :rule symm :premises (@p7))
(step @p9 @t24 :rule bv-ult-zero-2 :args (@t20 8))
(step @p10 @t25 :rule eq_resolve :premises (@p9 @p8))
(step @p11 false :rule eq_resolve :premises (@p1 @p10))
""",
    ),
    "rejects/str-len-replace-inv-unsound": (
        None,
        """\
(step @bad (= (str.len (str.replace "a" "a" "bb")) (str.len "a"))
  :rule str-len-replace-inv :args ("a" "a" "bb"))
(step @isfalse
  (= (= (str.len (str.replace "a" "a" "bb")) (str.len "a")) false)
  :rule evaluate :args ((= (str.len (str.replace "a" "a" "bb")) (str.len "a"))))
(step @false false :rule eq_resolve :premises (@bad @isfalse))
""",
    ),
    "rejects/str-len-replace-all-inv-unsound": (
        None,
        """\
(step @bad (= (str.len (str.replace_all "a" "a" "bb")) (str.len "a"))
  :rule str-len-replace-all-inv :args ("a" "a" "bb"))
(step @isfalse
  (= (= (str.len (str.replace_all "a" "a" "bb")) (str.len "a")) false)
  :rule evaluate :args ((= (str.len (str.replace_all "a" "a" "bb")) (str.len "a"))))
(step @false false :rule eq_resolve :premises (@bad @isfalse))
""",
    ),
}


# ---------------------------------------------------------------------------
# Independent DAG-preserving mini-CPC checker script (written to tmp for tests)
# ---------------------------------------------------------------------------

MINI_CHECKER_PY = textwrap.dedent(
    r'''
    import json, re, sys
    from pathlib import Path
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    from tools.cpc import run_corpus

    def main():
        args = sys.argv[2:]
        mode = "hole-free"
        bug = None
        smt2_path = None
        cpc_path = None
        i = 0
        while i < len(args):
            a = args[i]
            if a in ("--validate", "--holes", "--hole-free"):
                mode = a[2:]
            elif a.startswith("--bug="):
                bug = a.split("=", 1)[1]
            elif a == "--smt2":
                i += 1
                smt2_path = Path(args[i])
            else:
                cpc_path = Path(a)
            i += 1

        text = cpc_path.read_text(encoding="utf-8") if cpc_path else sys.stdin.read()
        try:
            cmds = run_corpus.commands_of(text)
        except ValueError as e:
            print(json.dumps({"verdict": "reject", "parse_error": True, "detail": str(e)}))
            return 1

        # Hash-cons AST terms using integer node IDs for strictly O(1) equality & hashing
        intern = {}
        nodes = []  # nodes[nid] = (tag, kid_id0, ...)
        def mk(tag, *kids):
            key = (tag, *kids)
            nid = intern.get(key)
            if nid is None:
                nid = len(nodes)
                nodes.append(key)
                intern[key] = nid
            return nid

        defs = {}
        consts = {}

        def elab(sn):
            if sn.kind == "a":
                v = sn.val
                if v in defs:
                    return defs[v]
                if v in ("true", "false"):
                    return mk("bool", v == "true")
                if re.fullmatch(r"-?\d+", v):
                    return mk("int", int(v))
                if re.fullmatch(r"#b[01]+", v):
                    return mk("bv", len(v) - 2, int(v[2:], 2))
                if re.fullmatch(r"#x[0-9a-fA-F]+", v):
                    return mk("bv", 4 * (len(v) - 2), int(v[2:], 16))
                return mk("sym", v)
            h = sn.head
            if h == "@bv" and len(sn.kids) == 3 and sn.kids[1].val.isdigit() and sn.kids[2].val.isdigit():
                w = int(sn.kids[2].val)
                return mk("bv", w, int(sn.kids[1].val) % (1 << w))
            args_t = tuple(elab(k) for k in sn.kids[1:])
            return mk(h or "app", *args_t)

        def eval_ground(nid):
            node = nodes[nid]
            tag = node[0]
            kids = node[1:]
            if tag == "bool":
                return ("bool", kids[0])
            if tag == "int":
                return ("int", kids[0])
            if tag == "bv":
                return ("bv", kids[0], kids[1])
            if tag == "<" and len(kids) == 2:
                a, b = eval_ground(kids[0]), eval_ground(kids[1])
                if a and b and a[0] == "int" and b[0] == "int":
                    return ("bool", a[1] < b[1])
            if tag == "=" and len(kids) == 2:
                if kids[0] == kids[1]:
                    return ("bool", True)
                a, b = eval_ground(kids[0]), eval_ground(kids[1])
                if a and b and a[0] == b[0]:
                    return ("bool", a == b)
            return None

        def clause_of(nid):
            node = nodes[nid]
            if node[0] == "or":
                out = []
                for k in node[1:]:
                    out.extend(clause_of(k))
                return out
            if nid == mk("bool", False):
                return []
            return [nid]

        def from_clause(ls):
            if not ls:
                return mk("bool", False)
            if len(ls) == 1:
                return ls[0]
            return mk("or", *ls)

        # Optional SMT2 assert matching
        smt2_asserts = None
        if smt2_path is not None and smt2_path.is_file():
            scmds = run_corpus.commands_of(smt2_path.read_text(encoding="utf-8"))
            smt2_asserts = []
            def elab_smt2(sn, env):
                if sn.kind == "a":
                    v = sn.val
                    if v in env:
                        return env[v]
                    if v in ("true", "false"):
                        return mk("bool", v == "true")
                    if re.fullmatch(r"-?\d+", v):
                        return mk("int", int(v))
                    if re.fullmatch(r"#b[01]+", v):
                        return mk("bv", len(v) - 2, int(v[2:], 2))
                    return mk("sym", v)
                h = sn.head
                if h == "let" and len(sn.kids) == 3:
                    new_env = dict(env)
                    for b in sn.kids[1].kids:
                        new_env[b.kids[0].val] = elab_smt2(b.kids[1], env)
                    return elab_smt2(sn.kids[2], new_env)
                if h == "_" and len(sn.kids) == 3 and sn.kids[1].val.startswith("bv"):
                    w = int(sn.kids[2].val)
                    return mk("bv", w, int(sn.kids[1].val[2:]) % (1 << w))
                return mk(h or "app", *(elab_smt2(k, env) for k in sn.kids[1:]))
            for sc in scmds:
                if sc.head == "assert" and len(sc.kids) == 2:
                    smt2_asserts.append(elab_smt2(sc.kids[1], {}))

        # Pass 1 validate mode
        if mode == "validate":
            depth = 0
            for c in cmds:
                if c.head == "assume-push":
                    depth += 1
                elif c.head == "step-pop":
                    depth -= 1
                    if depth < 0:
                        print(json.dumps({"verdict": "reject", "parse_error": True}))
                        return 1
            if depth != 0:
                print(json.dumps({"verdict": "reject", "parse_error": True}))
                return 1
            for c in cmds:
                if c.head == "define" and len(c.kids) >= 4:
                    defs[c.kids[1].val] = elab(c.kids[3])
                elif c.head in ("assume", "assume-push") and len(c.kids) >= 3:
                    elab(c.kids[2])
                elif c.head in ("step", "step-pop"):
                    concl, kvs = run_corpus.split_step_keywords(c)
                    if concl is not None:
                        elab(concl)
            print(json.dumps({
                "verdict": "accept",
                "holes": 0,
                "nodes": len(nodes),
                "steps": sum(1 for c in cmds if c.head in ("step", "step-pop")),
            }))
            return 0

        # Full step & scope replay
        frames = [{}]
        last_hyp = None
        seen_assumes = []
        holes = 0
        hole_rules = []
        steps = 0
        checked_steps = 0

        def lookup_hyp(nm):
            for fr in reversed(frames):
                if nm in fr:
                    return fr[nm]
            return None

        def fail(msg, parse_err=False):
            print(json.dumps({"verdict": "reject", "parse_error": parse_err, "detail": msg}))
            return 1

        for c in cmds:
            h = c.head
            if h == "declare-const" and len(c.kids) >= 3:
                consts[c.kids[1].val] = c.kids[2]
            elif h == "define" and len(c.kids) >= 4:
                defs[c.kids[1].val] = elab(c.kids[3])
            elif h == "assume" and len(c.kids) >= 3:
                t = elab(c.kids[2])
                frames[-1][c.kids[1].val] = t
                seen_assumes.append(t)
                last_hyp = t
            elif h == "assume-push" and len(c.kids) >= 3:
                t = elab(c.kids[2])
                frames.append({"__pushed__": t, c.kids[1].val: t})
                last_hyp = t
            elif h in ("step", "step-pop") and len(c.kids) >= 2:
                steps += 1
                sname = c.kids[1].val
                concl_n, kvs = run_corpus.split_step_keywords(c)
                concl = elab(concl_n) if concl_n is not None else None
                rule = run_corpus.extract_rule_name(c)
                if not rule:
                    return fail("missing rule", True)

                prems_n = kvs.get(":premises")
                prem_names = []
                if isinstance(prems_n, run_corpus.SNode) and prems_n.kind == "l":
                    prem_names = [p.val for p in prems_n.kids if p.kind == "a"]
                prem_ts = []
                for pn in prem_names:
                    pt = lookup_hyp(pn)
                    if pt is None:
                        return fail(f"unknown/out-of-scope premise {pn}", True)
                    prem_ts.append(pt)

                args_n = kvs.get(":args")
                arg_ts = []
                if isinstance(args_n, run_corpus.SNode) and args_n.kind == "l":
                    arg_ts = [elab(k) for k in args_n.kids]

                if h == "step-pop":
                    if len(frames) <= 1:
                        if bug == "ignore_unbalanced_pop":
                            checked_steps += 1
                            frames[-1][sname] = concl if concl is not None else mk("bool", False)
                            last_hyp = frames[-1][sname]
                            continue
                        return fail("unbalanced step-pop", True)
                    pushed = frames[-1]["__pushed__"]
                    if rule != "scope" or len(prem_ts) != 1:
                        return fail("bad scope pop")
                    derived = mk("=>", pushed, prem_ts[0])
                    if concl is not None and concl != derived:
                        return fail("scope concl mismatch")
                    frames.pop()
                    frames[-1][sname] = concl if concl is not None else derived
                    last_hyp = frames[-1][sname]
                    checked_steps += 1
                    continue

                if rule not in run_corpus.FAMILY_AB_CONSTRUCTORS:
                    if mode == "holes":
                        holes += 1
                        hole_rules.append(rule)
                        if concl is None:
                            return fail(f"hole without concl: {rule}")
                        frames[-1][sname] = concl
                        last_hyp = concl
                        continue
                    return fail(f"unsupported rule {rule}")

                derived = None
                if rule == "refl" and len(arg_ts) == 1 and not prem_ts:
                    derived = mk("=", arg_ts[0], arg_ts[0])
                elif rule == "symm" and len(prem_ts) == 1 and not arg_ts:
                    p = nodes[prem_ts[0]]
                    if p[0] == "=":
                        derived = mk("=", p[2], p[1])
                elif rule == "trans" and len(prem_ts) >= 1 and not arg_ts:
                    if all(nodes[p][0] == "=" for p in prem_ts):
                        s, e = nodes[prem_ts[0]][1], nodes[prem_ts[0]][2]
                        ok = True
                        for p in prem_ts[1:]:
                            pn = nodes[p]
                            if e == pn[1]:
                                e = pn[2]
                            elif e == pn[2]:
                                e = pn[1]
                            else:
                                ok = False
                                break
                        if ok:
                            derived = mk("=", s, e)
                elif rule == "nary_cong" and len(prem_ts) >= 1 and len(arg_ts) == 1:
                    tn = nodes[arg_ts[0]]
                    if len(tn) - 1 == len(prem_ts) and all(nodes[p][0] == "=" for p in prem_ts):
                        if all(tn[i + 1] == nodes[prem_ts[i]][1] for i in range(len(prem_ts))):
                            derived = mk("=", arg_ts[0], mk(tn[0], *(nodes[p][2] for p in prem_ts)))
                elif rule == "cong" and len(prem_ts) >= 1 and len(arg_ts) == 1:
                    tn = nodes[arg_ts[0]]
                    if len(tn) - 1 == len(prem_ts) and all(nodes[p][0] == "=" for p in prem_ts):
                        if all(tn[i + 1] == nodes[prem_ts[i]][1] for i in range(len(prem_ts))):
                            derived = mk("=", arg_ts[0], mk(tn[0], *(nodes[p][2] for p in prem_ts)))
                elif rule == "eq_resolve" and len(prem_ts) == 2 and not arg_ts:
                    p, q = prem_ts
                    pn, qn = nodes[p], nodes[q]
                    if qn[0] == "=" and qn[1] == p:
                        derived = qn[2]
                    elif pn[0] == "=" and pn[1] == q:
                        derived = pn[2]
                elif rule == "contra" and len(prem_ts) == 2 and not arg_ts:
                    p, q = prem_ts
                    pn, qn = nodes[p], nodes[q]
                    if (qn[0] == "not" and qn[1] == p) or (pn[0] == "not" and pn[1] == q):
                        derived = mk("bool", False)
                elif rule == "evaluate" and len(arg_ts) == 1 and not prem_ts:
                    ev = eval_ground(arg_ts[0])
                    if ev is None and mode == "holes" and concl != mk("=", arg_ts[0], arg_ts[0]):
                        # Non-Phase-1 eval terms (e.g. strings) lower to holes in Phase 1.
                        if concl is None:
                            return fail("hole without concl: evaluate")
                        holes += 1
                        hole_rules.append("str_eval")
                        frames[-1][sname] = concl
                        last_hyp = concl
                        continue
                    rhs = mk(*ev) if ev is not None else arg_ts[0]
                    derived = mk("=", arg_ts[0], rhs)
                elif rule == "resolution" and len(prem_ts) == 2 and len(arg_ts) == 2:
                    pol_t, piv = arg_ts
                    if pol_t in (mk("bool", True), mk("bool", False)):
                        pol = (pol_t == mk("bool", True))
                        lp = piv if pol else mk("not", piv)
                        ln = mk("not", piv) if pol else piv
                        c1 = clause_of(prem_ts[0])
                        c2 = clause_of(prem_ts[1])
                        if bug == "ignore_pivot":
                            derived = concl if concl is not None else from_clause([x for x in c1 if x != lp] + [x for x in c2 if x != ln])
                        elif (lp in c1 and ln in c2):
                            derived = from_clause([x for x in c1 if x != lp] + [x for x in c2 if x != ln])

                if derived is None:
                    return fail(f"rule {rule} rejected")
                if concl is not None and concl != derived:
                    dn = nodes[derived]
                    if not (dn[0] == "=" and concl == mk("=", dn[2], dn[1])):
                        return fail(f"concl mismatch for {rule}")
                res_t = concl if concl is not None else derived
                frames[-1][sname] = res_t
                last_hyp = res_t
                checked_steps += 1

        if len(frames) != 1:
            if bug != "ignore_unbalanced_pop":
                return fail("unclosed assume-push at EOF", True)
        if last_hyp != mk("bool", False):
            return fail("final hypothesis is not false")
        if smt2_asserts is not None and seen_assumes != smt2_asserts:
            return fail("assume/assert mismatch with .smt2")

        print(json.dumps({
            "verdict": "accept",
            "holes": holes,
            "hole_rules": sorted(set(hole_rules)),
            "nodes": len(nodes),
            "steps": steps,
            "checked_steps": checked_steps,
        }))
        return 0

    raise SystemExit(main())
    '''
).strip()


# ---------------------------------------------------------------------------
# Helpers for testing structural validity of generated proofs
# ---------------------------------------------------------------------------


def _verify_cpc_structure(smt2_text: str, cpc_text: str, spec: gen_scale.ScaleCaseSpec) -> None:
    """Verify exact command/step counts, scope balance, and assert/assume parity."""
    scmds = run_corpus.commands_of(smt2_text)
    ccmds = run_corpus.commands_of(cpc_text)
    if len(ccmds) != spec.expected_cmds:
        raise AssertionError(f"cmd count {len(ccmds)} != {spec.expected_cmds}")

    smt2_asserts = [c for c in scmds if c.head == "assert"]
    cpc_assumes = [c for c in ccmds if c.head == "assume"]
    if len(smt2_asserts) != spec.expected_assumes:
        raise AssertionError(f"smt2 asserts {len(smt2_asserts)} != {spec.expected_assumes}")
    if len(cpc_assumes) != spec.expected_assumes:
        raise AssertionError(f"cpc assumes {len(cpc_assumes)} != {spec.expected_assumes}")

    st = run_corpus.inspect_cpc_text(cpc_text)
    if not st.parse_ok:
        raise AssertionError("CPC text failed S-expr parse")
    if st.steps != spec.expected_steps:
        raise AssertionError(f"step count {st.steps} != {spec.expected_steps}")
    if st.max_scope_depth != spec.max_scope_depth:
        raise AssertionError(f"depth {st.max_scope_depth} != {spec.max_scope_depth}")
    if not spec.corrupt and st.assume_pushes != st.step_pops:
        raise AssertionError(f"unbalanced scopes: {st.assume_pushes} != {st.step_pops}")
    if not spec.corrupt and not st.is_family_ab_only:
        raise AssertionError(f"unexpected non-AB rules: {st.non_ab_rules}")


class TestGenScale(unittest.TestCase):
    """Tests for `tools/cpc/gen_scale.py`."""

    def test_small_and_medium_families_deterministic_and_valid(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            checker = root / "mini_checker.py"
            checker.write_text(MINI_CHECKER_PY, encoding="utf-8")

            cases = [
                ("chain", 1),
                ("chain", 2),
                ("chain", 25),
                ("double", 1),
                ("double", 8),
                ("double", 64),
                ("resolution", 1),
                ("resolution", 2),
                ("resolution", 25),
                ("scopes", 1),
                ("scopes", 2),
                ("scopes", 15),
            ]
            for fam, param in cases:
                s1 = root / "r1" / f"{fam}_{param}.smt2"
                c1 = root / "r1" / f"{fam}_{param}.cpc"
                s2 = root / "r2" / f"{fam}_{param}.smt2"
                c2 = root / "r2" / f"{fam}_{param}.cpc"
                m1 = gen_scale.write_case(fam, param, s1, c1)
                m2 = gen_scale.write_case(fam, param, s2, c2)
                self.assertEqual(m1.smt2_sha256, m2.smt2_sha256)
                self.assertEqual(m1.cpc_sha256, m2.cpc_sha256)
                self.assertEqual(m1.spec.expected_verdict, "accept")
                self.assertEqual(m1.spec.expected_holes, 0)

                smt2_txt = s1.read_text(encoding="utf-8")
                cpc_txt = c1.read_text(encoding="utf-8")
                _verify_cpc_structure(smt2_txt, cpc_txt, m1.spec)

                # Independent DAG-preserving mini-checker accepts paired .smt2 + .cpc!
                res = run_corpus.run_checker_process(
                    [sys.executable, str(checker), str(_REPO_ROOT), "--smt2", str(s1), str(c1)]
                )
                parsed = run_corpus.parse_checker_output(res)
                self.assertEqual(parsed.verdict, "accept", f"{fam}_{param}: {parsed}")
                self.assertEqual(parsed.holes, 0)
                if fam == "double" and param == 64:
                    # 2^65 unfolded nodes checked in O(64) DAG nodes!
                    self.assertLess(parsed.nodes or 999999, 300)

    def test_corrupt_variants_rejected_by_checker(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            checker = root / "mini_checker.py"
            checker.write_text(MINI_CHECKER_PY, encoding="utf-8")
            for fam, param in (("chain", 5), ("double", 4), ("resolution", 5), ("scopes", 4)):
                s = root / f"{fam}_{param}.smt2"
                c = root / f"{fam}_{param}.cpc"
                meta = gen_scale.write_case(fam, param, s, c, corrupt=True)
                self.assertEqual(meta.spec.expected_verdict, "reject")
                res = run_corpus.run_checker_process(
                    [sys.executable, str(checker), str(_REPO_ROOT), "--smt2", str(s), str(c)]
                )
                parsed = run_corpus.parse_checker_output(res)
                self.assertEqual(parsed.verdict, "reject", f"corrupt {fam}_{param} accepted!")

    def test_100k_streaming_scale_and_cli_suite(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for fam, n in (("chain", 100_000), ("resolution", 100_000)):
                s = root / f"{fam}_{n}.smt2"
                c = root / f"{fam}_{n}.cpc"
                meta = gen_scale.write_case(fam, n, s, c)
                self.assertEqual(meta.spec.expected_steps, n)
                self.assertGreater(meta.cpc_bytes, 4_000_000)
                st = run_corpus.inspect_cpc_text(c.read_text(encoding="utf-8"))
                self.assertTrue(st.parse_ok)
                self.assertEqual(st.steps, n)
                self.assertEqual(st.cmds, meta.spec.expected_cmds)

            # Deep nested scopes (D=2,500) verifies iterative S-expr parser never hits RecursionError
            s_sc = root / "scopes_2500.smt2"
            c_sc = root / "scopes_2500.cpc"
            m_sc = gen_scale.write_case("scopes", 2_500, s_sc, c_sc)
            _verify_cpc_structure(
                s_sc.read_text(encoding="utf-8"),
                c_sc.read_text(encoding="utf-8"),
                m_sc.spec,
            )

            # CLI --suite mode
            suite_dir = root / "suite"
            proc = subprocess.run(
                [
                    sys.executable,
                    str(_THIS_DIR / "gen_scale.py"),
                    "--suite",
                    "--specs",
                    "chain:10,double:8,resolution:10,scopes:6",
                    "--include-corrupt",
                    "--out-dir",
                    str(suite_dir),
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            manifest = json.loads((suite_dir / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(manifest["count"], 8)
            self.assertTrue((suite_dir / "manifest.tsv").is_file())


class TestRunCorpus(unittest.TestCase):
    """Tests for `tools/cpc/run_corpus.py`."""

    def _populate_real_fixtures(self, corpus_dir: Path) -> None:
        for rel, (smt2, cpc) in REAL_FIXTURES.items():
            cpc_p = corpus_dir / f"{rel}.cpc"
            cpc_p.parent.mkdir(parents=True, exist_ok=True)
            cpc_p.write_text(cpc, encoding="utf-8")
            if smt2 is not None:
                cpc_p.with_suffix(".smt2").write_text(smt2, encoding="utf-8")

    def test_gates_and_metrics_with_mini_checker(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus = root / "corpus"
            self._populate_real_fixtures(corpus)
            checker = root / "mini_checker.py"
            checker.write_text(MINI_CHECKER_PY, encoding="utf-8")

            # G0.1: validate mode passes on all fixtures (including rejects/ pass-1 syntax)
            out_json = root / "g01.json"
            out_tsv = root / "g01.tsv"
            rc = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --validate",
                    "--corpus-dir",
                    str(corpus),
                    "--mode",
                    "validate",
                    "--gate",
                    "G0.1",
                    "--expected-total",
                    str(len(REAL_FIXTURES)),
                    "--jobs",
                    "4",
                    "--out-json",
                    str(out_json),
                    "--out-tsv",
                    str(out_tsv),
                    "--quiet",
                ]
            )
            self.assertEqual(rc, 0)
            rep = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(rep["total"], len(REAL_FIXTURES))
            self.assertEqual(rep["counts"]["accept"], len(REAL_FIXTURES))
            self.assertGreater(rep["max_rss_kb"], 0)
            self.assertTrue(out_tsv.is_file())

            # G0.2: bv_bvult-large-triv <= 200 nodes + linear slope <= 1.1
            scale_json = root / "scale_pts.json"
            scale_json.write_text(
                json.dumps(
                    [
                        {"steps": 1000, "wall_ms": 10.0},
                        {"steps": 10000, "wall_ms": 100.0},
                        {"steps": 100000, "wall_ms": 1010.0},
                        {"steps": 1000000, "wall_ms": 10200.0},
                    ]
                ),
                encoding="utf-8",
            )
            rc_g02 = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--corpus-dir",
                    str(corpus),
                    "--gate",
                    "G0.2",
                    "--scale-json",
                    str(scale_json),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_g02, 0)

            # G0.2 fails on quadratic scaling slope (> 1.1)
            quad_json = root / "quad_pts.json"
            quad_json.write_text(
                json.dumps(
                    [
                        {"steps": 1000, "wall_ms": 1.0},
                        {"steps": 10000, "wall_ms": 100.0},
                        {"steps": 100000, "wall_ms": 10000.0},
                    ]
                ),
                encoding="utf-8",
            )
            rc_g02_bad = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--corpus-dir",
                    str(corpus),
                    "--gate",
                    "G0.2",
                    "--scale-json",
                    str(quad_json),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_g02_bad, 1)

            # G1.1: holes mode + differential parity with compare-cmd
            rc_g11 = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--compare-cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--corpus-dir",
                    str(corpus),
                    "--mode",
                    "holes",
                    "--gate",
                    "G1.1",
                    "--min-checked-ratio",
                    "0.75",
                    "--quiet",
                ]
            )
            self.assertEqual(rc_g11, 0)

            # G1.2: hole-free mode rejects rejects/ and bv_bvult-large-triv, accepts 3 AB proofs
            pinned = root / "pinned.txt"
            pinned.write_text(
                "examples/scope.cpc\ntactic/gate/g044.cpc\ntactic/gate/g134.cpc\n",
                encoding="utf-8",
            )
            rc_g12 = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --hole-free",
                    "--corpus-dir",
                    str(corpus),
                    "--mode",
                    "hole-free",
                    "--gate",
                    "G1.2",
                    "--pinned-list",
                    str(pinned),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_g12, 0)

            # G1.2 fails when pinned list mismatches
            pinned_bad = root / "pinned_bad.txt"
            pinned_bad.write_text("examples/scope.cpc\n", encoding="utf-8")
            rc_g12_bad = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --hole-free",
                    "--corpus-dir",
                    str(corpus),
                    "--mode",
                    "hole-free",
                    "--gate",
                    "G1.2",
                    "--pinned-list",
                    str(pinned_bad),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_g12_bad, 1)

    def test_output_parsers_rss_stdin_timeout_and_crash(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cpc_f = root / "a.cpc"
            smt2_f = root / "a.smt2"
            cpc_f.write_text(REAL_FIXTURES["tactic/gate/g044"][1], encoding="utf-8")
            smt2_f.write_text(REAL_FIXTURES["tactic/gate/g044"][0], encoding="utf-8")

            # Test smtlib-cpc style stdout + stdin + key=value metrics
            kv_mock = root / "kv_mock.py"
            kv_mock.write_text(
                textwrap.dedent(
                    """\
                    import sys
                    data = sys.stdin.read()
                    buf = bytearray(16 * 1024 * 1024)
                    print(f"HOLES=1 NODES=42 STEPS=2 CHECKED_STEPS=1 HOLE_RULES=bv_ult_zero_2 len={len(data)} mem={len(buf)}")
                    print("check: true")
                    print("refutation: true")
                    """
                ),
                encoding="utf-8",
            )
            items = run_corpus.discover_corpus(root)
            recs = run_corpus.run_corpus(
                items, f"{sys.executable} {kv_mock}", use_stdin=True, jobs=1
            )
            self.assertEqual(len(recs), 1)
            self.assertEqual(recs[0].verdict, "accept")
            self.assertEqual(recs[0].holes, 1)
            self.assertEqual(recs[0].nodes, 42)
            self.assertEqual(recs[0].steps, 2)
            self.assertEqual(recs[0].checked_steps, 1)
            self.assertEqual(recs[0].hole_rules, ("bv_ult_zero_2",))
            # 16MB allocation must reflect in per-child os.wait4 RSS
            self.assertGreaterEqual(recs[0].rss_kb, 14_000)

            # Timeout & crash detection
            timeout_mock = root / "sleep_mock.py"
            timeout_mock.write_text("import time; time.sleep(5)\n", encoding="utf-8")
            rc_to = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {timeout_mock}",
                    "--corpus-dir",
                    str(root),
                    "--timeout",
                    "0.15",
                    "--quiet",
                ]
            )
            self.assertEqual(rc_to, 1)

            crash_mock = root / "crash_mock.py"
            crash_mock.write_text("raise RuntimeError('boom')\n", encoding="utf-8")
            rc_cr = run_corpus.main(
                [
                    "--cmd",
                    f"{sys.executable} {crash_mock}",
                    "--corpus-dir",
                    str(root),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_cr, 1)


class TestRunMutants(unittest.TestCase):
    """Tests for `tools/cpc/run_mutants.py`."""

    def test_sound_checker_zero_unsound_accepts_all_six_ops(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus = root / "corpus"
            corpus.mkdir()
            checker = root / "mini_checker.py"
            checker.write_text(MINI_CHECKER_PY, encoding="utf-8")

            # Mix real corpus fixtures + synthetic scale proofs covering ALL 6 mutant ops:
            # wrong-premise, flipped-polarity, dropped-assumption, swapped-pivot,
            # bogus-constant, unbalanced-step-pop.
            for name in ("tactic/gate/g044", "tactic/gate/g134", "examples/scope"):
                smt2, cpc = REAL_FIXTURES[name]
                p = corpus / f"{name}.cpc"
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(cpc, encoding="utf-8")
                if smt2 is not None:
                    p.with_suffix(".smt2").write_text(smt2, encoding="utf-8")

            gen_scale.write_case("chain", 4, corpus / "chain_4.smt2", corpus / "chain_4.cpc")
            gen_scale.write_case("double", 4, corpus / "double_4.smt2", corpus / "double_4.cpc")
            gen_scale.write_case("resolution", 4, corpus / "res_4.smt2", corpus / "res_4.cpc")
            gen_scale.write_case("scopes", 3, corpus / "scopes_3.smt2", corpus / "scopes_3.cpc")

            out_json = root / "mut.json"
            out_tsv = root / "mut.tsv"
            out_md = root / "mut.md"
            rc = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --hole-free --smt2 {{smt2}} {{cpc}}",
                    "--corpus-dir",
                    str(corpus),
                    "--pass-smt2",
                    "--suite",
                    "soundness",
                    "--max-per-op",
                    "4",
                    "--jobs",
                    "4",
                    "--out-json",
                    str(out_json),
                    "--out-tsv",
                    str(out_tsv),
                    "--out-md",
                    str(out_md),
                    "--quiet",
                ]
            )
            self.assertEqual(rc, 0)
            summary = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertTrue(summary["passed"])
            self.assertEqual(summary["unsound_accepts"], 0)
            self.assertEqual(summary["counts"]["other"], 0)
            for op in run_mutants.SOUNDNESS_OPS:
                self.assertIn(op, summary["by_op"], f"missing op {op}")
                op_rec = summary["by_op"][op]
                self.assertGreater(
                    op_rec["kill"] + op_rec["parse-error"],
                    0,
                    f"op {op} generated no rejections: {op_rec}",
                )
                self.assertEqual(op_rec["unsound-accept"], 0)
            self.assertTrue(out_tsv.is_file())
            self.assertTrue(out_md.is_file())

    def test_unsound_checker_bugs_are_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            checker = root / "mini_checker.py"
            checker.write_text(MINI_CHECKER_PY, encoding="utf-8")

            # Bug 1: checker ignores resolution pivot -> `swapped-pivot` gets unsound-accept!
            res_dir = root / "res"
            gen_scale.write_case("resolution", 3, res_dir / "r.smt2", res_dir / "r.cpc")
            rc_piv = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --hole-free --bug=ignore_pivot",
                    "--corpus-dir",
                    str(res_dir),
                    "--ops",
                    "swapped-pivot",
                    "--quiet",
                ]
            )
            self.assertEqual(rc_piv, 1)

            # Bug 2: checker ignores unbalanced step-pop -> `unbalanced-step-pop` unsound-accept!
            sc_dir = root / "sc"
            gen_scale.write_case("scopes", 2, sc_dir / "s.smt2", sc_dir / "s.cpc")
            rc_pop = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --hole-free --bug=ignore_unbalanced_pop",
                    "--corpus-dir",
                    str(sc_dir),
                    "--ops",
                    "unbalanced-step-pop",
                    "--quiet",
                ]
            )
            self.assertEqual(rc_pop, 1)

            # Bug 3: permissive mock accepts everything -> fails with unsound_accepts > 0
            perm = root / "accept_all.py"
            perm.write_text('print(\'{"verdict": "accept"}\')\n', encoding="utf-8")
            out_json = root / "perm.json"
            rc_perm = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {perm}",
                    "--corpus-dir",
                    str(res_dir),
                    "--suite",
                    "soundness",
                    "--out-json",
                    str(out_json),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_perm, 1)
            perm_sum = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertGreater(perm_sum["unsound_accepts"], 0)

    def test_compat_suite_allowlist_and_baseline_regression(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            corpus = root / "corpus"
            corpus.mkdir()
            checker = root / "mini_checker.py"
            checker.write_text(MINI_CHECKER_PY, encoding="utf-8")
            (corpus / "scope.cpc").write_text(REAL_FIXTURES["examples/scope"][1], encoding="utf-8")
            (corpus / "bv_bvult-large-triv.cpc").write_text(
                REAL_FIXTURES["tactic/accepted/bv_bvult-large-triv"][1], encoding="utf-8"
            )

            # Compatibility suite (`--suite all`) in holes mode (G1.4: kernel-checked steps only)
            out_json = root / "compat.json"
            rc = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--corpus-dir",
                    str(corpus),
                    "--suite",
                    "all",
                    "--kernel-checked-only",
                    "--max-per-op",
                    "4",
                    "--out-json",
                    str(out_json),
                    "--quiet",
                ]
            )
            self.assertEqual(rc, 0)
            s = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(s["unsound_accepts"], 0)

            # Baseline regression check: demanding higher baseline kills triggers failure
            baseline = root / "baseline.json"
            baseline.write_text(
                json.dumps(
                    {
                        "fixtures": 2,
                        "kill": 9999,
                        "per_fixture": {
                            "scope.cpc": {"kills": 999},
                        },
                    }
                ),
                encoding="utf-8",
            )
            rc_reg = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--corpus-dir",
                    str(corpus),
                    "--ops",
                    "wrong-premise",
                    "--baseline-summary",
                    str(baseline),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_reg, 1)

            # Allowlist exempts a fixture from baseline regression
            allow = root / "allow.json"
            allow.write_text(
                json.dumps([{"fixture": "scope.cpc", "op": "*", "label": "*"}]),
                encoding="utf-8",
            )
            baseline_small = root / "baseline_small.json"
            baseline_small.write_text(
                json.dumps({"per_fixture": {"scope.cpc": {"kills": 999}}}),
                encoding="utf-8",
            )
            rc_allow = run_mutants.main(
                [
                    "--cmd",
                    f"{sys.executable} {checker} {_REPO_ROOT} --holes",
                    "--corpus-dir",
                    str(corpus),
                    "--ops",
                    "wrong-premise",
                    "--baseline-summary",
                    str(baseline_small),
                    "--allowlist",
                    str(allow),
                    "--quiet",
                ]
            )
            self.assertEqual(rc_allow, 0)

    def test_bogus_constant_preserves_bv_width_and_mutates_hex_str(self) -> None:
        sample = """\
(declare-const x (_ BitVec 8))
(assume @a (= x (@bv 0 8)))
(step @p1 (= x #x0a) :rule eq_resolve :premises (@a) :args ((= "abc" "def") #b0101))
"""
        muts = run_mutants.generate_mutants(sample, ops=("bogus-constant",), max_per_op=0)
        labels = [m.label for m in muts]
        self.assertIn("@bv val 0 -> 1", labels)
        # Never corrupt the width `8` in `(_ BitVec 8)` or `(@bv 0 8)`
        self.assertFalse(any("8 ->" in lbl for lbl in labels), labels)
        self.assertTrue(any("#x0b" in m.text for m in muts))
        self.assertTrue(any("#b0100" in m.text for m in muts))
        self.assertTrue(any('"__bogus__"' in m.text for m in muts))


class TestRepoCorpusDiscoveryIfPresent(unittest.TestCase):
    """Non-mutating discovery check if `test/cpc/corpus/` is present."""

    def test_discover_real_corpus_if_present(self) -> None:
        corpus = _REPO_ROOT / "test" / "cpc" / "corpus"
        if not corpus.is_dir():
            self.skipTest("test/cpc/corpus not present on this branch yet")
        items = run_corpus.discover_corpus(corpus, mode="auto")
        self.assertEqual(len(items), 246)
        smt2_files = sorted(corpus.rglob("*.smt2"))
        self.assertEqual(len(smt2_files), 151)

    def test_real_corpus_has_no_sha256_duplicates_and_matches_manifest(self) -> None:
        corpus = _REPO_ROOT / "test" / "cpc" / "corpus"
        if not corpus.is_dir():
            self.skipTest("test/cpc/corpus not present on this branch yet")
        seen: dict[str, str] = {}
        actual_lines: list[str] = []
        for p in sorted(corpus.rglob("*")):
            if not p.is_file() or p.suffix not in (".cpc", ".smt2"):
                continue
            rel = p.relative_to(corpus).as_posix()
            digest = hashlib.sha256(p.read_bytes()).hexdigest()
            self.assertNotIn(
                digest,
                seen,
                f"duplicate SHA-256 fixture in test/cpc/corpus: {rel} == {seen.get(digest)}",
            )
            seen[digest] = rel
            actual_lines.append(f"{digest}  {rel}")
        manifest = corpus / "MANIFEST.sha256"
        self.assertTrue(manifest.is_file(), "missing test/cpc/corpus/MANIFEST.sha256")
        self.assertEqual(manifest.read_text(encoding="utf-8").splitlines(), actual_lines)


if __name__ == "__main__":
    unittest.main()
