#!/usr/bin/env python3
"""Static preflight guard against non-thunked eager fallback `let` bindings in Lean 4.

In strict (call-by-value) Lean 4, writing:

    let fallback := expensiveCall args
    Option.casesOn opt fallback fun v => fastPath v

evaluates `expensiveCall args` BEFORE inspecting `opt`. When `expensiveCall` recurses, invokes a
continuation, performs a `HashMap`/`Trie` lookup, or allocates/calls non-trivial helpers, this
causes exponential blowups (`opt57` O(2^N) / `C0/Syntax` O(3^D)) or hot-path waste.

The safe, 100% definitionally-equal idiom is a `Unit` thunk:

    let fallback (_ : Unit) := expensiveCall args
    Option.casesOn opt (fallback ()) fun v => fastPath v

Never pass `fallback ()` to strict `Option.getD` (which evaluates its default argument eagerly);
use `Option.casesOn opt (fallback ()) id` or `match opt with | some v => v | none => fallback ()`.

Usage:
  python3 scripts/lint_eager_fallbacks.py [--root .] [--base HEAD~1]
  python3 scripts/lint_eager_fallbacks.py --all [--strict-no-baseline]
  python3 scripts/lint_eager_fallbacks.py --self-test
  python3 scripts/lint_eager_fallbacks.py <file1.lean> [file2.lean ...]
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import time
import unittest
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from lean_imports import _map_fork_or_inline, list_lean_file_strs, strip_lean_code  # noqa: E402

# Fast byte-level pre-filter so `--all` skips ~97% of the 7,443 modules in <100ms.
_PREFILTER_BYTES_RE = re.compile(
    rb"\blet\s+(?:defaultArm|defaultCase|fallback|dflt|fb|skip|next|"
    rb"evalStd|evalAnd|evalOr|emit|chkY)\b|\.getD\s*\(|\bOption\.getD\b"
)

# Enclosing top-level / mutual declaration header.
_DECL_START_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial|local|scoped|meta|nonrec)\s+)*"
    r"(def|abbrev|theorem|lemma|instance|structure|inductive|class|axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.?]*)"
)
_LET_REC_RE = re.compile(r"^([ \t]*)let\s+rec\s+([A-Za-z_][A-Za-z0-9_'?]*)")

# Non-parameterized fallback-style `let` binding (explicitly excludes `let fb (_ : Unit) :=`
# and `let fb x :=` where parameters appear before `:` or `:=`).
_FALLBACK_NAMES_ALL = (
    "defaultArm",
    "defaultCase",
    "fallback",
    "dflt",
    "fb",
    "skip",
    "next",
    "evalStd",
    "evalAnd",
    "evalOr",
    "emit",
    "chkY",
)
# Generic loop/state names (`next`) only trigger on high-confidence hazards (recursion,
# continuation, table lookup, or monadic bind) to avoid flagging state updates like
# `let next := ctx.pushLocal ...`.
_GENERIC_LOOP_NAMES = frozenset({"next"})

_FB_LET_RE = re.compile(
    r"^([ \t]*)let\s+(" + "|".join(_FALLBACK_NAMES_ALL) + r")\b"
    r"(?:\s*:\s*[^:=\n]+?)?\s*:=(.*)$"
)

# Strict `.getD (thunk ())` / `Option.getD opt (thunk Unit.unit)` anti-pattern:
# `Option.getD` is strict in its default argument!
_STRICT_GETD_THUNK_RE = re.compile(
    r"(?:\bOption\.getD\s+(?:\([^()\n]*\)|[^\s()\n]+)\s+|\.getD\s*)"
    r"\(\s*([A-Za-z_][A-Za-z0-9_']*)(?:\s*\(\s*\)|\s+Unit\.unit\b)\s*\)"
)

# Continuation parameter signature in enclosing declaration header.
_CONT_PARAM_RE = re.compile(r"\(\s*(cont|k)\s*:\s*[^)]*(?:→|->)[^)]*\)")

# Table / HashMap / Trie lookup signals (note: `?` is non-word, so use negative lookahead).
_LOOKUP_RE = re.compile(
    r"\b(?:lookup[A-Za-z0-9_'?]*|find\?|get\?|HashMap|Trie|"
    r"zextScalePart\?|recordAddScale|recordAddBase|recordAddVarImm|"
    r"eraseRange|addrDefOf)(?![A-Za-z0-9_'?])"
)

# Monadic bind / do-block signals.
_MONAD_BIND_RE = re.compile(r"←|>>=|\bdo\b")

# Branching keywords after a fallback `let`.
_BRANCH_RE = re.compile(r"\b(?:casesOn|match|if)\b|\.getD\b")

# Trivial constructors/wrappers/scalar predicates that are cheap/zero-cost.
_TRIVIAL_CALL_HEADS = frozenset(
    {
        "some",
        "none",
        "true",
        "false",
        "decide",
        "not",
        "id",
        "pure",
        "fitsImm32",
        "isLoopIdx64",
        "Nat.ble",
        "Nat.blt",
        "Nat.beq",
        "Int64.ofBitVec",
        "UInt32.ofNat",
        "BitVec.ofNat",
        "List.nil",
        "List.cons",
        "Prod.mk",
        "Option.some",
        "Option.none",
        "Frame.get",
        "fun",
        "let",
        "if",
        "then",
        "else",
        "match",
        "with",
        "do",
        "return",
        "in",
    }
)

# Function call head heuristic: only match a call head at expression-head position
# (start of expr or after delimiter/operator/keyword — never arguments like `x dx` in `C x dx`).
_CALL_APP_RE = re.compile(
    r"(?:^|[(\[{,;:|]|:=|=>|<-|←|>>=|<\|>|\+\+|&&|\|\||!|"
    r"\b(?:if|then|else|match|do|return|in)\b)\s*"
    r"((?:[A-Z][A-Za-z0-9_']*\.)*[a-z][A-Za-z0-9_'?]*(?:\.[A-Za-z_][A-Za-z0-9_'?]*)*)"
    r"\s+(?!(?:then|else|with|do|in|:=|=>|==|!=|&&|\|\||<|>|\+|-|\*|/|%|::|\+\+)\b)"
    r"[A-Za-z0-9_(.{\[«]"
)

# Proof-only paths skipped by default (note: `*Spec*.lean` is NOT skipped because
# executable specs like `Arm64/IselPairSpec.lean` run at compile time!).
_PROOF_PATH_RE = re.compile(
    r"(?:^LeanQbe/Claims/|/Proofs?/|Lemmas[A-Za-z0-9_]*\.lean$|Proofs?[A-Za-z0-9_]*\.lean$)"
)

# Pre-existing audited P2 / cold sites outside P0/P1 scope (shrink-only; never add new entries!).
# Keyed by `(rel_path, decl_name, var_name)` so line shifts never churn it while any NEW site in
# any file or declaration fails immediately.
LEGACY_P2_ALLOWLIST: Mapping[tuple[str, str, str], str] = {
    ("LeanQbe/T/Amd64/IselCore.lean", "funnelImmSeq", "fb"): "P2 cold funnel-shift list",
    ("LeanQbe/T/Arm64/DebugAsm.lean", "armCsrSaveStepsWithX30", "dflt"): "P2 cold debug CFI",
    ("LeanQbe/T/Arm64/DebugAsm.lean", "armEnterSteps", "fallback"): "P2 cold debug CFI",
    ("LeanQbe/T/Arm64/Isel.lean", "armLeaArithZextScrIns", "fb"): "P2 rare idxShift reuse",
    ("LeanQbe/T/Arm64/Isel.lean", "armCmpZeroZextJccIns", "fb"): "P2 cold zext cmp-zero",
    ("LeanQbe/T/Live.lean", "commitCmpFolds", "fb"): "P2 cold cmp-fold dedup",
    ("LeanQbe/T/OptFlatPathCond.lean", "rewriteCrossPlanFlat", "fallback"): "P2 cold jump inline",
}


@dataclass(frozen=True)
class Finding:
    """Single eager-fallback violation."""

    file: str
    line: int
    decl: str
    var: str
    kind: str
    reason: str
    snippet: str


def is_proof_only_path(rel: str) -> bool:
    """Return True if `rel` is a proof/lemmas-only module (never skips executable `*Spec*`)."""
    return bool(_PROOF_PATH_RE.search(rel.lstrip("./")))


def _strip_lambda_tails(rhs: str) -> str:
    """Remove `fun ... => ...` bodies so deferred calls inside closures are not treated as eager."""
    # Find `fun ` not inside an identifier and truncate from there unless inside parens.
    out: list[str] = []
    i = 0
    n = len(rhs)
    while i < n:
        if (
            rhs.startswith("fun", i)
            and (i == 0 or not (rhs[i - 1].isalnum() or rhs[i - 1] in "_'"))
            and i + 3 < n
            and rhs[i + 3] in " \t("
        ):
            # Skip until matching closing `)` if inside parens, else end of rhs.
            depth = 0
            j = i + 3
            while j < n:
                ch = rhs[j]
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    if depth == 0:
                        break
                    depth -= 1
                j += 1
            out.append(" ")
            i = j
        else:
            out.append(rhs[i])
            i += 1
    return "".join(out)


def _var_in_branch_condition(var: str, branch_line: str) -> bool:
    """Return True if `var` appears in the scrutinee/condition of `branch_line`."""
    var_re = re.compile(rf"\b{re.escape(var)}\b")
    m_if = re.search(r"\bif\b(.*?)\bthen\b", branch_line)
    if m_if and var_re.search(m_if.group(1)):
        return True
    if "if " in branch_line and " then" not in branch_line:
        # Multiline `if <cond>` line — entire line after `if ` is condition.
        cond_part = branch_line.split("if ", 1)[1]
        if var_re.search(cond_part):
            return True
    m_match = re.search(r"\bmatch\b(.*?)\bwith\b", branch_line)
    if m_match and var_re.search(m_match.group(1)):
        return True
    if branch_line.startswith("match ") and " with" not in branch_line:
        if var_re.search(branch_line[len("match ") :]):
            return True
    # Direct scrutinee of `casesOn`: e.g. `Option.casesOn fb ...` or `Foo.casesOn (motive := .) fb`.
    m_cases = re.search(
        r"\bcasesOn\b\s*(?:\([^)]*motive[^)]*\)\s*)?([A-Za-z_][A-Za-z0-9_'.]*)",
        branch_line,
    )
    if m_cases and m_cases.group(1) == var:
        return True
    # Direct comparison against `var` on the branch line.
    if re.search(rf"\b{re.escape(var)}\b\s*(?:==|!=|<|>|<=|>=|≤|≥)", branch_line):
        return True
    return False


def _classify_rhs_hazard(
    rhs: str,
    var: str,
    decl_name: str,
    let_rec_names: Iterable[str],
    cont_names: Iterable[str],
) -> tuple[str, str] | None:
    """Classify whether `rhs` performs non-trivial eager work; return `(kind, reason)` or None."""
    outer = _strip_lambda_tails(rhs).strip()
    if not outer:
        return None
    if decl_name and re.search(rf"\b{re.escape(decl_name)}\b", outer):
        return ("eager-recursive-fallback", f"recursive call `{decl_name}` in eager `let {var}`")
    for lr in let_rec_names:
        if lr and re.search(rf"\b{re.escape(lr)}\b", outer):
            return ("eager-recursive-fallback", f"recursive call `{lr}` in eager `let {var}`")
    for cn in cont_names:
        if cn and re.search(rf"(?<![A-Za-z0-9_'.]){re.escape(cn)}\s+[A-Za-z0-9_(.{{\[]", outer):
            return ("eager-cont-fallback", f"continuation call `{cn}` in eager `let {var}`")
    if _LOOKUP_RE.search(outer):
        m = _LOOKUP_RE.search(outer)
        assert m is not None
        return ("eager-lookup-fallback", f"table/map lookup `{m.group(0)}` in eager `let {var}`")
    if _MONAD_BIND_RE.search(outer):
        return ("eager-monadic-fallback", f"monadic bind/do in eager `let {var}`")
    if var in _GENERIC_LOOP_NAMES:
        return None
    if re.search(r"\bcasesOn\b", outer):
        return ("eager-dispatch-fallback", f"eager `casesOn` dispatch in `let {var}`")
    # Non-trivial function call (excluding bare constructors and trivial scalar ops).
    for m in _CALL_APP_RE.finditer(outer):
        head = m.group(1)
        if head in _TRIVIAL_CALL_HEADS or head.rsplit(".", 1)[-1] in _TRIVIAL_CALL_HEADS:
            continue
        return ("eager-call-fallback", f"non-trivial call `{head}` in eager `let {var}`")
    return None


def scan_lean_source(
    rel: str,
    source: str,
    *,
    allowlist: Mapping[tuple[str, str, str], str] = LEGACY_P2_ALLOWLIST,
) -> list[Finding]:
    """Scan Lean source text `source` (at repo-relative `rel`) for eager-fallback anti-patterns."""
    norm_rel = rel.lstrip("./")
    if is_proof_only_path(norm_rel):
        return []
    cleaned = strip_lean_code(source)
    raw_lines = source.splitlines()
    lines = cleaned.splitlines()
    n = len(lines)

    findings: list[Finding] = []
    decl_kind = ""
    decl_name = ""
    cont_names: set[str] = set()
    let_recs: list[tuple[int, str]] = []  # stack of `(indent, name)`

    for i, ln in enumerate(lines):
        stripped = ln.strip()
        if not stripped:
            continue
        indent_len = len(ln) - len(ln.lstrip(" \t"))

        # Pop `let rec` names once we dedent past their defining block.
        while let_recs and indent_len < let_recs[-1][0]:
            let_recs.pop()

        dm = _DECL_START_RE.match(ln)
        if dm:
            decl_kind = dm.group(1)
            decl_name = dm.group(2).rsplit(".", 1)[-1]
            let_recs.clear()
            cont_names.clear()
            # Scan declaration header (up to 6 lines until `:=` or `where`) for continuation params.
            hdr = " ".join(lines[i : min(n, i + 6)])
            hdr = hdr.split(":=", 1)[0]
            for cm in _CONT_PARAM_RE.finditer(hdr):
                cont_names.add(cm.group(1))
            continue

        if decl_kind in ("theorem", "lemma", "axiom", "structure", "inductive", "class"):
            continue

        lrm = _LET_REC_RE.match(ln)
        if lrm:
            let_recs.append((len(lrm.group(1)), lrm.group(2)))
            continue

        # Rule E2: `.getD (thunk ())` / `Option.getD opt (thunk Unit.unit)` evaluates thunk eagerly!
        for gm in _STRICT_GETD_THUNK_RE.finditer(ln):
            if gm.group(0).startswith("."):
                pre = ln[: gm.start()]
                if pre.endswith("Option") and (
                    len(pre) == 6 or not (pre[-7].isalnum() or pre[-7] in "_'")
                ):
                    continue
            thunk_var = gm.group(1)
            findings.append(
                Finding(
                    file=norm_rel,
                    line=i + 1,
                    decl=decl_name or "<top>",
                    var=thunk_var,
                    kind="strict-getD-thunk",
                    reason=(
                        f"`{gm.group(0)}` evaluates thunk eagerly; "
                        f"use `Option.casesOn ... ({thunk_var} ()) id`"
                    ),
                    snippet=raw_lines[i].strip()[:95] if i < len(raw_lines) else stripped[:95],
                )
            )

        # Rule E1: non-thunked fallback `let <name> := <rhs>`.
        fm = _FB_LET_RE.match(ln)
        if not fm:
            continue
        indent_s, var, rhs0 = fm.group(1), fm.group(2), fm.group(3).strip()
        ind = len(indent_s)
        if rhs0.startswith(("fun ", "fun(", "fun\t")):
            continue

        # Gather full RHS block.
        rhs_parts = [rhs0] if rhs0 else []
        j = i + 1
        rhs_starts_match = rhs0.startswith("match ")
        while j < n:
            lj = lines[j]
            sj = lj.strip()
            if not sj:
                j += 1
                continue
            ind_j = len(lj) - len(lj.lstrip(" \t"))
            if ind_j > ind or (rhs_starts_match and ind_j == ind and sj.startswith("|")):
                rhs_parts.append(sj)
                j += 1
            else:
                break
        rhs = " ".join(rhs_parts)

        # Gather following sibling body (up to 35 non-empty lines before dedent).
        body_lines: list[tuple[int, str]] = []
        k = j
        while k < n and len(body_lines) < 35:
            lk = lines[k]
            sk = lk.strip()
            if not sk:
                k += 1
                continue
            ind_k = len(lk) - len(lk.lstrip(" \t"))
            if ind_k < ind:
                break
            body_lines.append((ind_k, sk))
            k += 1
        if not body_lines:
            continue

        # Find the first non-`let` statement at indent `ind` (skipping helper `let`s).
        branch_idx = -1
        for b_idx, (ind_b, sb) in enumerate(body_lines[:10]):
            if ind_b != ind:
                continue
            if sb.startswith("let "):
                # A `let` whose RHS itself branches (e.g. `let tl? := match pin[j]! with`) counts!
                if _BRANCH_RE.search(sb) and not _var_in_branch_condition(var, sb):
                    branch_idx = b_idx
                    break
                continue
            if _BRANCH_RE.search(sb):
                branch_idx = b_idx
            break
        if branch_idx < 0:
            continue

        # Join multiline `match ... with` / `if ... then` headers before scrutinee check.
        branch_parts = [body_lines[branch_idx][1]]
        if (
            (branch_parts[0].startswith("match ") and " with" not in branch_parts[0])
            or (branch_parts[0].startswith("if ") and " then" not in branch_parts[0])
        ):
            for _, sb_more in body_lines[branch_idx + 1 : branch_idx + 6]:
                branch_parts.append(sb_more)
                if " with" in sb_more or sb_more.endswith("with") or " then" in sb_more:
                    break
        branch_line = " ".join(branch_parts)

        if _var_in_branch_condition(var, branch_line):
            continue

        body_txt = " ".join(sb for _, sb in body_lines)
        if not re.search(rf"\b{re.escape(var)}\b", body_txt):
            continue

        hazard = _classify_rhs_hazard(rhs, var, decl_name, [nm for _, nm in let_recs], cont_names)
        if hazard is None:
            continue

        if (norm_rel, decl_name, var) in allowlist:
            continue

        kind, reason = hazard
        findings.append(
            Finding(
                file=norm_rel,
                line=i + 1,
                decl=decl_name or "<top>",
                var=var,
                kind=kind,
                reason=f"{reason} before branch (thunk as `let {var} (_ : Unit) := ...`)",
                snippet=raw_lines[i].strip()[:95] if i < len(raw_lines) else stripped[:95],
            )
        )

    return findings


def _scan_one_file(args: tuple[str, str, bool]) -> list[Finding]:
    root_str, rel, use_baseline = args
    if is_proof_only_path(rel):
        return []
    full = os.path.join(root_str, rel)
    if not os.path.isfile(full):
        return []
    raw_bytes = Path(full).read_bytes()
    if not _PREFILTER_BYTES_RE.search(raw_bytes):
        return []
    source = raw_bytes.decode("utf-8")
    allow = LEGACY_P2_ALLOWLIST if use_baseline else {}
    return scan_lean_source(rel, source, allowlist=allow)


def _changed_lean_files(root: Path, base: str | None) -> list[str]:
    """Collect modified + untracked `.lean` files under `LeanQbe/` relative to `base`."""
    env = {**os.environ, "GIT_OPTIONAL_LOCKS": "0"}
    root_str = os.fspath(root)
    base_ref: str | None = None
    for cand in ([base] if base else ["HEAD~1", "HEAD"]):
        if not cand:
            continue
        res = subprocess.run(
            ["git", "-C", root_str, "rev-parse", "--verify", f"{cand}^{{commit}}"],
            capture_output=True,
            text=True,
            check=False,
            env=env,
        )
        if res.returncode == 0:
            base_ref = cand
            break

    rels: set[str] = set()
    if base_ref is not None:
        diff_res = subprocess.run(
            [
                "git",
                "-C",
                root_str,
                "-c",
                "core.quotepath=false",
                "diff",
                "--name-only",
                "-z",
                "--diff-filter=ACMR",
                base_ref,
                "--",
                "LeanQbe",
            ],
            capture_output=True,
            check=False,
            env=env,
        )
        if diff_res.returncode == 0:
            for raw_b in diff_res.stdout.split(b"\0"):
                if raw_b and raw_b.endswith(b".lean"):
                    rels.add(raw_b.decode("utf-8"))
    untr_res = subprocess.run(
        [
            "git",
            "-C",
            root_str,
            "-c",
            "core.quotepath=false",
            "ls-files",
            "-z",
            "--others",
            "--exclude-standard",
            "--",
            "LeanQbe",
        ],
        capture_output=True,
        check=False,
        env=env,
    )
    if untr_res.returncode == 0:
        for raw_b in untr_res.stdout.split(b"\0"):
            if raw_b and raw_b.endswith(b".lean"):
                rels.add(raw_b.decode("utf-8"))
    return sorted(r for r in rels if r.startswith("LeanQbe/T/"))


def scan_files(
    root: Path, rels: list[str], *, use_baseline: bool = True
) -> list[Finding]:
    """Scan `rels` under `root` (fork-parallel for large batches)."""
    root_str = os.fspath(root)
    items = [(root_str, rel, use_baseline) for rel in rels]
    out: list[Finding] = []
    for file_findings in _map_fork_or_inline(_scan_one_file, items, threshold=128, chunksize=128):
        out.extend(file_findings)
    return out


class _SelfTest(unittest.TestCase):
    """Built-in unit tests covering historical P0/P1 patterns and safe thunks."""

    def _scan(self, src: str, rel: str = "LeanQbe/T/Sample.lean") -> list[Finding]:
        return scan_lean_source(rel, src, allowlist={})

    def test_catches_opt57_optflatcfg_default_arm(self) -> None:
        src = (
            "def cmpSinkWithFlat (op : Op) (k : Expr) : Expr :=\n"
            "  let defaultArm := cmpSinkWithFlat op k\n"
            "  OpCode.casesOn op.code (fun _ => defaultArm) (fun _ => k)\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "eager-recursive-fallback")

    def test_catches_licm_609_skip(self) -> None:
        src = (
            "def emitHoists (hoists : List Op) (cont : Nat → Expr) : Expr :=\n"
            "  List.casesOn hoists (cont 0) fun h rest =>\n"
            "    let skip := emitHoists rest cont\n"
            "    if h.isPure then cont 1 else skip\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "eager-recursive-fallback")

    def test_catches_loop_rotate_1468_fallback(self) -> None:
        src = (
            "def markColdContJumps (p : RotPlan) : RotPlan :=\n"
            "  let fallback := keepCase [] .leaf\n"
            "  RotPlan.casesOn p fallback (fun _ => fallback) (fun x => x)\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "eager-call-fallback")

    def test_catches_c0_syntax_511_eval_std(self) -> None:
        src = (
            "def evalConstIntTypedWith (op : BinOp) (a b : Expr) : Except String Nat :=\n"
            "  let evalStd : Except String Nat := do\n"
            "    let ca ← evalConstIntTypedWith op a b\n"
            "    pure ca\n"
            "  BinOp.casesOn op evalStd (pure 0)\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "eager-recursive-fallback")

    def test_catches_native_witness_emit_541_hashmap_lookup(self) -> None:
        src = (
            "def buildMulCutWitness (exactTable : HashMap Nat Nat) (pin? : Option Nat) :=\n"
            "  let resolveConcrete (ma mb : Nat) : Option Nat :=\n"
            "    let fallback :=\n"
            "      lookupExactOrFold exactTable ma mb\n"
            "    match pin? with\n"
            "    | some tl => some tl\n"
            "    | none => fallback\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "eager-lookup-fallback")

    def test_catches_strict_getd_on_thunk_call(self) -> None:
        src = (
            "def ifOptShort (opt : Option Nat) : Nat :=\n"
            "  let fallback (_ : Unit) := ifOptShort none\n"
            "  opt.getD (fallback ())\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "strict-getD-thunk")

    def test_catches_qualified_option_getd_and_unit_unit_thunks(self) -> None:
        src = (
            "def qualGetD (opt : Option Nat) : Nat :=\n"
            "  let fb (_ : Unit) := 42\n"
            "  Option.getD opt (fb ())\n\n"
            "def unitUnitDot (opt : Option Nat) : Nat :=\n"
            "  let fb (_ : Unit) := 42\n"
            "  opt.getD (fb Unit.unit)\n\n"
            "def unitUnitQual (opt : Option Nat) : Nat :=\n"
            "  let fb (_ : Unit) := 42\n"
            "  Option.getD (some 1) (fb Unit.unit)\n\n"
            "def safeOptionArgThunk (mkOpt : Unit → Option Nat) : Nat :=\n"
            "  Option.getD (mkOpt ()) 0\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 3, hits)
        self.assertEqual([h.decl for h in hits], ["qualGetD", "unitUnitDot", "unitUnitQual"])
        self.assertTrue(all(h.kind == "strict-getD-thunk" for h in hits))

    def test_catches_uppercase_qualified_calls_in_eager_fallback(self) -> None:
        src = (
            "def qualCalls (opt : Option (List Nat)) (xs : List Nat) (arr : Array Nat) :=\n"
            "  let fallback := List.reverse xs\n"
            "  Option.casesOn opt fallback id\n\n"
            "def qualArrayPush (opt : Option (Array Nat)) (arr : Array Nat) :=\n"
            "  let dflt := Array.push arr 7\n"
            "  Option.casesOn opt dflt id\n\n"
            "def qualDeepCall (opt : Option Nat) (st : State) :=\n"
            "  let fb := FastInterp.run st\n"
            "  Option.casesOn opt fb id\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 3, hits)
        self.assertEqual([h.decl for h in hits], ["qualCalls", "qualArrayPush", "qualDeepCall"])
        self.assertTrue(all(h.kind == "eager-call-fallback" for h in hits))

    def test_catches_indented_def_inside_mutual_block_even_after_theorem(self) -> None:
        src = (
            "theorem priorProof : True := trivial\n\n"
            "mutual\n"
            "  def mutA (opt : Option Nat) (n : Nat) : Nat :=\n"
            "    let fallback := mutA none n\n"
            "    Option.casesOn opt fallback id\n\n"
            "  def mutB (opt : Option Nat) (n : Nat) : Nat :=\n"
            "    let fallback := List.reverse [n]\n"
            "    Option.casesOn opt fallback (fun _ => [])\n"
            "end\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 2, hits)
        self.assertEqual([(h.decl, h.kind) for h in hits], [
            ("mutA", "eager-recursive-fallback"),
            ("mutB", "eager-call-fallback"),
        ])

    def test_catches_continuation_call_in_emit(self) -> None:
        src = (
            "def mkPairArg (vx : Arg) (cont : Nat → Expr) : Expr :=\n"
            "  let emit := cont 1\n"
            "  Arg.casesOn vx (fun _ => emit) (fun _ => cont 0)\n"
        )
        hits = self._scan(src)
        self.assertEqual(len(hits), 1, hits)
        self.assertEqual(hits[0].kind, "eager-cont-fallback")

    def test_allows_unit_thunks_lambdas_scrutinees_trivial_and_proofs(self) -> None:
        safe_src = (
            "def goodThunk (opt : Option Nat) (x : Nat) : Nat :=\n"
            "  let fallback (_ : Unit) := goodThunk none x\n"
            "  Option.casesOn opt (fallback ()) id\n\n"
            "def goodLambda (opt : Option Nat) : Nat :=\n"
            "  let fallback := fun () => goodLambda none\n"
            "  Option.casesOn opt (fallback ()) id\n\n"
            "def goodScrutinee (x : Nat) : Nat :=\n"
            "  let next := computeNext x\n"
            "  if next == x then x else next\n\n"
            "def goodTrivial (p : Plan) : Bool × Plan :=\n"
            "  let dflt := (false, .leaf false)\n"
            "  Plan.casesOn p dflt (fun _ => dflt)\n\n"
            "def goodDeferredLambdaCont (op : Op) (k : Nat → Expr) : Expr :=\n"
            "  let fallback := .let_ op fun xs => k xs\n"
            "  match op with | _ => fallback\n\n"
            "theorem goodProof (x : Nat) : x = x := by\n"
            "  let fb := expensiveFn x\n"
            "  if true then rfl else rfl\n"
        )
        self.assertEqual(self._scan(safe_src), [])


def run_self_test() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(_SelfTest)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    return 0 if res.wasSuccessful() else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Lint LeanQbe/T/ for non-thunked eager fallback `let` bindings."
    )
    parser.add_argument("--root", type=Path, default=Path("."), help="Repository root.")
    parser.add_argument("--base", type=str, default=None, help="Git base ref for diff mode.")
    parser.add_argument(
        "--all",
        action="store_true",
        help="Scan all `.lean` modules under `LeanQbe/`.",
    )
    parser.add_argument(
        "--strict-no-baseline",
        action="store_true",
        help="Disable legacy P2 allowlist (report all remaining P2 cold sites).",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in unit self-tests and exit.",
    )
    parser.add_argument("files", nargs="*", help="Explicit repo-relative `.lean` files to scan.")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    t0 = time.perf_counter()
    root = args.root.resolve()
    if args.files:
        rels = [f.lstrip("./") for f in args.files if f.endswith(".lean")]
        mode = "explicit"
    elif args.all:
        rels = list_lean_file_strs(
            root, "LeanQbe", excludes=(".lake", ".git", "archive", "third_party")
        )
        mode = "all"
    else:
        rels = _changed_lean_files(root, args.base)
        mode = "diff"

    findings = scan_files(root, rels, use_baseline=not args.strict_no_baseline)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    if findings:
        print(
            f"FAIL: lint_eager_fallbacks ({mode}, {len(rels)} file(s), {dt_ms:.1f}ms): "
            f"{len(findings)} eager fallback violation(s):",
            file=sys.stderr,
        )
        for f in findings:
            print(
                f"  {f.file}:{f.line} [{f.kind}] in `{f.decl}`: {f.reason}\n"
                f"    > {f.snippet}",
                file=sys.stderr,
            )
        return 1

    print(
        f"lint_eager_fallbacks ({mode}, {len(rels)} file(s), {dt_ms:.1f}ms): "
        "OK (0 eager fallback violations)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
