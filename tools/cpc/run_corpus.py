#!/usr/bin/env python3
"""Parallel CPC corpus runner and Phase 0/1 gate verifier (`tools/cpc/`).

Discovers `.cpc` (and optional paired `.smt2`) files under a corpus directory or
manifest, executes any checker command `--cmd` in parallel, collects per-file
verdict, hole count, node count, step counts, wall-ms, and per-process peak RSS
(via `os.wait4`), optionally cross-checks verdict parity against `--compare-cmd`,
and validates Phase 0 / Phase 1 gates (`G0.1`, `G0.2`, `G1.1`, `G1.2`).
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
import concurrent.futures as cf
import csv
from dataclasses import asdict, dataclass, field
import json
import math
import os
from pathlib import Path
import re
import selectors
import shlex
import signal
import statistics
import subprocess
import sys
import time
from typing import Any, Sequence

# Phase 1 Family A + B constructors (exact closure yields 58/352 proofs, 8,465/9,588 steps).
FAMILY_AB_CONSTRUCTORS: frozenset[str] = frozenset(
    {
        # Control & Core
        "scope",
        "process_scope",
        "ite_eq",
        "evaluate",
        "distinct_values",
        "distinct_card_conflict",
        "absorb",
        "aci_norm",
        # EqCore / UF
        "refl",
        "symm",
        "trans",
        "cong",
        "nary_cong",
        "eq_resolve",
        "true_intro",
        "true_elim",
        "false_intro",
        "false_elim",
        "eq_refl",
        # Bool / CNF constructors
        "and_intro",
        "and_elim",
        "implies_elim",
        "modus_ponens",
        "contra",
        "split",
        "not_not_elim",
        "not_and",
        "not_or_elim",
        "not_implies_elim1",
        "not_implies_elim2",
        "not_equiv_elim1",
        "not_equiv_elim2",
        "xor_elim1",
        "xor_elim2",
        "not_xor_elim1",
        "not_xor_elim2",
        "ite_elim1",
        "ite_elim2",
        "not_ite_elim1",
        "not_ite_elim2",
        "equiv_elim1",
        "equiv_elim2",
        "cnf_and_pos",
        "cnf_and_neg",
        "cnf_or_pos",
        "cnf_or_neg",
        "cnf_implies_pos",
        "cnf_implies_neg1",
        "cnf_implies_neg2",
        "cnf_xor_pos1",
        "cnf_xor_pos2",
        "cnf_xor_neg1",
        "cnf_xor_neg2",
        "cnf_ite_pos1",
        "cnf_ite_pos2",
        "cnf_ite_pos3",
        "cnf_ite_neg1",
        "cnf_ite_neg2",
        "cnf_ite_neg3",
        "cnf_equiv_pos1",
        "cnf_equiv_pos2",
        "cnf_equiv_neg1",
        "cnf_equiv_neg2",
        "bool_double_not_elim",
        "bool_impl_false1",
        "bool_impl_true2",
        "ite_else_false",
        # Clause / Resolution
        "resolution",
        "chain_resolution",
        "chain_m_resolution",
        "factoring",
        "reordering",
    }
)

_CRASH_MARKERS = (
    "traceback (most recent call last)",
    "segmentation fault",
    "panicked at",
    "internal panic",
    "fatal error",
)

_PARSE_ERR_MARKERS = (
    "parse error",
    "syntax error",
    "unbalanced",
    "unknown premise",
    "unknown rule",
    "malformed",
    "unexpected eof",
    "unknown command",
    "unexpected token",
)


# ---------------------------------------------------------------------------
# Iterative S-expression parser & static CPC scanner (shared with run_mutants)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Tok:
    """Single S-expression token with byte offsets in the source text."""

    kind: str  # '(', ')', or 'a'
    start: int
    end: int
    val: str = ""


@dataclass(slots=True)
class SNode:
    """Parsed S-expression AST node preserving exact byte spans."""

    kind: str  # 'a' or 'l'
    start: int
    end: int
    val: str = ""
    kids: list[SNode] | tuple[()] = ()

    @property
    def head(self) -> str | None:
        if self.kids and self.kids[0].kind == "a":
            return self.kids[0].val
        return None


class LineIndex:
    """O(log N) byte-offset to 1-based line-number lookup."""

    def __init__(self, text: str) -> None:
        self._starts = [0]
        pos = 0
        while True:
            idx = text.find("\n", pos)
            if idx < 0:
                break
            self._starts.append(idx + 1)
            pos = idx + 1

    def line_of(self, offset: int) -> int:
        return bisect_right(self._starts, offset)


_TOKEN_RE = re.compile(
    r'([()])'
    r'|;[^\n]*'
    r'|\s+'
    r'|("(?:[^"]|"")*"|\|[^|]*\|)'
    r'|([^\s();"|]+)'
    r'|(.)',
    re.DOTALL,
)


def tokenize_sexpr(text: str) -> list[Tok]:
    """Tokenize SMT-LIB2 / CPC S-expressions with exact character offsets."""
    toks: list[Tok] = []
    append = toks.append
    for m in _TOKEN_RE.finditer(text):
        paren, quoted, atom, bad = m.groups()
        if paren is not None:
            append(Tok(paren, m.start(), m.end(), paren))
        elif quoted is not None:
            append(Tok("a", m.start(), m.end(), quoted))
        elif atom is not None:
            append(Tok("a", m.start(), m.end(), atom))
        elif bad is not None:
            raise ValueError(f"unterminated string/quoted symbol {bad!r} at offset {m.start()}")
    return toks


def parse_forest(toks: Sequence[Tok]) -> list[SNode]:
    """Iterative explicit-stack S-expression parser (handles depth >= 100k)."""
    root_kids: list[SNode] = []
    stack: list[tuple[int, list[SNode]]] = [(-1, root_kids)]
    snode_cls = SNode
    for tok in toks:
        kind = tok.kind
        if kind == "(":
            stack.append((tok.start, []))
        elif kind == ")":
            if len(stack) == 1:
                raise ValueError(f"unbalanced ')' at offset {tok.start}")
            start_off, kids = stack.pop()
            stack[-1][1].append(snode_cls("l", start_off, tok.end, "", kids))
        else:
            stack[-1][1].append(snode_cls("a", tok.start, tok.end, tok.val, ()))
    if len(stack) != 1:
        raise ValueError(f"unbalanced '(' at offset {stack[-1][0]}")
    return root_kids


def commands_of(text: str) -> list[SNode]:
    """Return top-level CPC/SMT-LIB2 command nodes (unwrapping cvc5 outer list)."""
    forest = parse_forest(tokenize_sexpr(text))
    if (
        len(forest) == 1
        and forest[0].kind == "l"
        and forest[0].kids
        and all(k.kind == "l" for k in forest[0].kids)
    ):
        return forest[0].kids
    return [n for n in forest if n.kind == "l"]


def split_step_keywords(
    cmd: SNode,
) -> tuple[SNode | None, dict[str, SNode | list[SNode]]]:
    """Extract `(concl, keyword_map)` from a `step` or `step-pop` command."""
    concl: SNode | None = None
    kvs: dict[str, SNode | list[SNode]] = {}
    kids = cmd.kids
    i = 2  # kids[0]='step'|'step-pop', kids[1]=step_name
    if i < len(kids) and not (kids[i].kind == "a" and kids[i].val.startswith(":")):
        concl = kids[i]
        i += 1
    while i < len(kids):
        if kids[i].kind == "a" and kids[i].val.startswith(":"):
            key = kids[i].val
            i += 1
            vals: list[SNode] = []
            while i < len(kids) and not (
                kids[i].kind == "a" and kids[i].val.startswith(":")
            ):
                vals.append(kids[i])
                i += 1
            if len(vals) == 1:
                kvs[key] = vals[0]
            elif vals:
                kvs[key] = vals
        else:
            i += 1
    return concl, kvs


def canonical_rule_name(raw: str) -> str:
    """Normalize CPC rule name (`-` -> `_`)."""
    return raw.replace("-", "_")


def extract_rule_name(cmd: SNode) -> str | None:
    """Return canonical `:rule` name of a `step`/`step-pop`, or `None`."""
    if cmd.head not in ("step", "step-pop"):
        return None
    _, kvs = split_step_keywords(cmd)
    rnode = kvs.get(":rule")
    if isinstance(rnode, SNode):
        if rnode.kind == "a":
            return canonical_rule_name(rnode.val)
        if rnode.kids and rnode.kids[0].kind == "a":
            return canonical_rule_name(rnode.kids[0].val)
    return None


@dataclass(frozen=True)
class CpcStaticStats:
    """Lightweight static metrics extracted directly from a `.cpc` script."""

    cmds: int
    steps: int
    assumes: int
    assume_pushes: int
    step_pops: int
    max_scope_depth: int
    ab_steps: int
    non_ab_rules: tuple[str, ...]
    parse_ok: bool

    @property
    def is_family_ab_only(self) -> bool:
        return self.parse_ok and len(self.non_ab_rules) == 0


def inspect_cpc_text(text: str) -> CpcStaticStats:
    """Parse a `.cpc` file iteratively and compute static step & rule stats."""
    try:
        cmds = commands_of(text)
    except ValueError:
        return CpcStaticStats(0, 0, 0, 0, 0, 0, 0, (), False)

    steps = 0
    assumes = 0
    pushes = 0
    pops = 0
    depth = 0
    max_depth = 0
    ab_steps = 0
    non_ab: set[str] = set()

    for cmd in cmds:
        head = cmd.head
        if head == "assume":
            assumes += 1
        elif head == "assume-push":
            pushes += 1
            depth += 1
            if depth > max_depth:
                max_depth = depth
        elif head in ("step", "step-pop"):
            steps += 1
            if head == "step-pop":
                pops += 1
                if depth > 0:
                    depth -= 1
            rname = extract_rule_name(cmd)
            if rname is not None:
                if rname in FAMILY_AB_CONSTRUCTORS:
                    ab_steps += 1
                else:
                    non_ab.add(rname)

    return CpcStaticStats(
        cmds=len(cmds),
        steps=steps,
        assumes=assumes,
        assume_pushes=pushes,
        step_pops=pops,
        max_scope_depth=max_depth,
        ab_steps=ab_steps,
        non_ab_rules=tuple(sorted(non_ab)),
        parse_ok=True,
    )


# ---------------------------------------------------------------------------
# Subprocess execution (wall_ms + per-child peak RSS via os.wait4)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ProcRunResult:
    """Raw subprocess execution result with per-process wall time and peak RSS."""

    argv: tuple[str, ...]
    returncode: int
    stdout: str
    stderr: str
    wall_ms: float
    rss_kb: int
    timed_out: bool


def _kill_process_tree(proc: subprocess.Popen[bytes]) -> None:
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except OSError:
        try:
            proc.kill()
        except OSError:
            pass


def run_checker_process(
    argv: Sequence[str],
    *,
    stdin_text: str | None = None,
    cwd: Path | None = None,
    timeout: float = 60.0,
) -> ProcRunResult:
    """Run a single checker process and measure exact `wall_ms` and child `rss_kb`."""
    cmd = list(argv)
    stdin_bytes = stdin_text.encode("utf-8") if stdin_text is not None else b""
    use_stdin = stdin_text is not None
    start_ns = time.perf_counter_ns()
    timed_out = False

    try:
        proc = subprocess.Popen(
            cmd,
            cwd=str(cwd) if cwd is not None else None,
            stdin=subprocess.PIPE if use_stdin else subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        )
    except OSError as exc:
        elapsed_ms = (time.perf_counter_ns() - start_ns) / 1_000_000.0
        return ProcRunResult(tuple(cmd), 127, "", str(exc), elapsed_ms, 0, False)

    assert proc.stdout is not None
    assert proc.stderr is not None
    out_chunks: list[bytes] = []
    err_chunks: list[bytes] = []
    sel = selectors.DefaultSelector()
    stdin_view = memoryview(stdin_bytes)
    stdin_pos = 0

    try:
        os.set_blocking(proc.stdout.fileno(), False)
        os.set_blocking(proc.stderr.fileno(), False)
        sel.register(proc.stdout, selectors.EVENT_READ, data="stdout")
        sel.register(proc.stderr, selectors.EVENT_READ, data="stderr")
        if use_stdin and proc.stdin is not None:
            if not stdin_bytes:
                proc.stdin.close()
            else:
                os.set_blocking(proc.stdin.fileno(), False)
                sel.register(proc.stdin, selectors.EVENT_WRITE, data="stdin")

        deadline = time.monotonic() + timeout
        while sel.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                timed_out = True
                _kill_process_tree(proc)
                break
            events = sel.select(timeout=remaining)
            if not events:
                timed_out = True
                _kill_process_tree(proc)
                break
            for key, _ in events:
                tag = key.data
                fd = key.fd
                if tag == "stdin":
                    assert proc.stdin is not None
                    try:
                        written = os.write(fd, stdin_view[stdin_pos : stdin_pos + 65536])
                        stdin_pos += written
                    except BlockingIOError:
                        continue
                    except BrokenPipeError:
                        stdin_pos = len(stdin_bytes)
                    if stdin_pos >= len(stdin_bytes):
                        sel.unregister(proc.stdin)
                        proc.stdin.close()
                else:
                    try:
                        chunk = os.read(fd, 65536)
                    except BlockingIOError:
                        continue
                    except OSError:
                        chunk = b""
                    if not chunk:
                        fileobj = key.fileobj
                        sel.unregister(fileobj)
                        fileobj.close()  # type: ignore[union-attr]
                    elif tag == "stdout":
                        out_chunks.append(chunk)
                    else:
                        err_chunks.append(chunk)
    finally:
        sel.close()
        for pipe in (proc.stdin, proc.stdout, proc.stderr):
            if pipe is not None and not pipe.closed:
                try:
                    pipe.close()
                except OSError:
                    pass

    rss_kb = 0
    if hasattr(os, "wait4"):
        _, status, rusage = os.wait4(proc.pid, 0)
        rc = os.waitstatus_to_exitcode(status)
        proc.returncode = rc
        rss_kb = int(getattr(rusage, "ru_maxrss", 0))
    else:
        rc = proc.wait()

    elapsed_ms = (time.perf_counter_ns() - start_ns) / 1_000_000.0
    if timed_out:
        rc = 124
    stdout = b"".join(out_chunks).decode("utf-8", errors="replace")
    stderr = b"".join(err_chunks).decode("utf-8", errors="replace")
    return ProcRunResult(tuple(cmd), rc, stdout, stderr, elapsed_ms, rss_kb, timed_out)


# ---------------------------------------------------------------------------
# Output & Verdict Parsing
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ParsedVerdict:
    """Normalized verdict and diagnostic counters parsed from checker output."""

    verdict: str  # "accept" | "reject" | "timeout" | "crash" | "error"
    is_parse_error: bool
    holes: int | None
    nodes: int | None
    steps: int | None
    checked_steps: int | None
    hole_rules: tuple[str, ...]
    reported_rss_kb: int | None
    detail: str


def _as_int(val: Any) -> int | None:
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, int):
        return val
    if isinstance(val, str) and re.fullmatch(r"-?\d+", val.strip()):
        return int(val.strip())
    return None


def _norm_verdict_token(tok: str) -> str | None:
    low = tok.strip().lower()
    if low in ("accept", "accepted", "pass", "ok", "true", "valid", "unsat", "1"):
        return "accept"
    if low in ("reject", "rejected", "fail", "failed", "false", "invalid", "0"):
        return "reject"
    if low in ("parse-error", "parse_error"):
        return "reject"
    if low == "timeout":
        return "timeout"
    if low == "crash":
        return "crash"
    if low in ("error", "other"):
        return "error"
    return None


def _try_parse_json_dict(stdout: str) -> dict[str, Any] | None:
    stripped = stdout.strip()
    if not stripped:
        return None
    candidates = [stripped]
    last_line = stripped.splitlines()[-1].strip()
    if last_line != stripped:
        candidates.append(last_line)
    for cand in candidates:
        if cand.startswith("{") and cand.endswith("}"):
            try:
                obj = json.loads(cand)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                return obj
    return None


def parse_checker_output(
    res: ProcRunResult, *, steps_only: bool = False
) -> ParsedVerdict:
    """Parse structured JSON, key=value, or `smtlib-cpc` checker outputs."""
    if res.timed_out:
        return ParsedVerdict(
            "timeout", False, None, None, None, None, (), None, f"timeout ({res.wall_ms:.0f}ms)"
        )

    combined_low = (res.stderr + "\n" + res.stdout).lower()
    if res.returncode < 0 or res.returncode >= 128:
        return ParsedVerdict(
            "crash", False, None, None, None, None, (), None, f"signal/exit {res.returncode}"
        )
    if any(marker in combined_low for marker in _CRASH_MARKERS):
        tail = (res.stderr.strip() or res.stdout.strip()).splitlines()[-1][:160]
        return ParsedVerdict("crash", False, None, None, None, None, (), None, tail)

    holes: int | None = None
    nodes: int | None = None
    steps: int | None = None
    checked_steps: int | None = None
    hole_rules: tuple[str, ...] = ()
    reported_rss: int | None = None
    explicit_verdict: str | None = None
    is_parse_err = False

    jobj = _try_parse_json_dict(res.stdout)
    if jobj is not None:
        holes = _as_int(jobj.get("holes", jobj.get("hole_count", jobj.get("n_holes"))))
        nodes = _as_int(jobj.get("nodes", jobj.get("node_count", jobj.get("n_nodes"))))
        steps = _as_int(jobj.get("steps", jobj.get("step_count", jobj.get("n_steps"))))
        checked_steps = _as_int(jobj.get("checked_steps"))
        reported_rss = _as_int(jobj.get("rss_kb"))
        raw_hr = jobj.get("hole_rules")
        if isinstance(raw_hr, list):
            hole_rules = tuple(canonical_rule_name(str(x)) for x in raw_hr if str(x))
        elif isinstance(raw_hr, str) and raw_hr.strip():
            hole_rules = tuple(
                canonical_rule_name(x.strip()) for x in raw_hr.split(",") if x.strip()
            )
        if isinstance(jobj.get("parse_error"), bool) and jobj["parse_error"]:
            is_parse_err = True
            explicit_verdict = "reject"
        elif "verdict" in jobj:
            explicit_verdict = _norm_verdict_token(str(jobj["verdict"]))
        elif "status" in jobj:
            explicit_verdict = _norm_verdict_token(str(jobj["status"]))
        elif "ok" in jobj and isinstance(jobj["ok"], bool):
            explicit_verdict = "accept" if jobj["ok"] else "reject"
        elif "check" in jobj and isinstance(jobj["check"], bool):
            chk = jobj["check"]
            ref = jobj.get("refutation", True)
            ok = chk if steps_only else (chk and bool(ref))
            explicit_verdict = "accept" if ok else "reject"

    # Key=Value / Text-Line parsing (fills anything missing from JSON)
    combined = res.stdout + "\n" + res.stderr
    if holes is None:
        m = re.search(r"\b(?:HOLES|holes|hole_count|n_holes)\s*[:=]\s*(\d+)\b", combined)
        if m:
            holes = int(m.group(1))
    if nodes is None:
        m = re.search(r"\b(?:NODES|nodes|node_count|n_nodes)\s*[:=]\s*(\d+)\b", combined)
        if m:
            nodes = int(m.group(1))
    if steps is None:
        m = re.search(r"\b(?:STEPS|steps|step_count|n_steps)\s*[:=]\s*(\d+)\b", combined)
        if m:
            steps = int(m.group(1))
    if checked_steps is None:
        m = re.search(r"\b(?:CHECKED_STEPS|checked_steps)\s*[:=]\s*(\d+)\b", combined)
        if m:
            checked_steps = int(m.group(1))
    if not hole_rules:
        m = re.search(r"\b(?:HOLE_RULES|hole_rules)\s*[:=]\s*([^\s;]+)", combined)
        if m and m.group(1).lower() not in ("none", "[]", "-"):
            hole_rules = tuple(
                canonical_rule_name(x.strip())
                for x in m.group(1).split(",")
                if x.strip()
            )
    if explicit_verdict is None:
        m_chk = re.search(r"^check:\s*(true|false)\s*$", res.stdout, re.M)
        m_ref = re.search(r"^refutation:\s*(true|false)\s*$", res.stdout, re.M)
        if m_chk:
            chk_ok = m_chk.group(1) == "true"
            ref_ok = True if steps_only or not m_ref else (m_ref.group(1) == "true")
            explicit_verdict = "accept" if (chk_ok and ref_ok) else "reject"
        else:
            m_v = re.search(
                r"\b(?:VERDICT|verdict|STATUS)\s*[:=]\s*([A-Za-z0-9_-]+)\b",
                res.stdout,
            )
            if m_v:
                explicit_verdict = _norm_verdict_token(m_v.group(1))

    if explicit_verdict == "accept" and res.returncode != 0:
        return ParsedVerdict(
            "error",
            False,
            holes,
            nodes,
            steps,
            checked_steps,
            hole_rules,
            reported_rss,
            f"contradictory accept with exit {res.returncode}",
        )
    if explicit_verdict is not None:
        verdict = explicit_verdict
    elif res.returncode == 0:
        verdict = "accept"
    else:
        verdict = "reject"

    if verdict == "reject" and not is_parse_err:
        if any(m in combined_low for m in _PARSE_ERR_MARKERS) and "check: false" not in combined_low:
            is_parse_err = True

    lines = (res.stderr.strip() or res.stdout.strip()).splitlines()
    detail = lines[-1][:160] if lines else f"exit {res.returncode}"
    return ParsedVerdict(
        verdict=verdict,
        is_parse_error=is_parse_err,
        holes=holes,
        nodes=nodes,
        steps=steps,
        checked_steps=checked_steps,
        hole_rules=hole_rules,
        reported_rss_kb=reported_rss,
        detail=detail,
    )


# ---------------------------------------------------------------------------
# Corpus discovery & command formatting
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CorpusItem:
    """Single `.cpc` (and optional `.smt2`) benchmark item to check."""

    relpath: str
    cpc_path: Path
    smt2_path: Path | None
    pool: str
    expected_verdict: str | None = None


def _load_manifest_expectations(manifest_path: Path) -> list[dict[str, Any]]:
    if manifest_path.suffix.lower() == ".json":
        obj = json.loads(manifest_path.read_text(encoding="utf-8"))
        if isinstance(obj, dict) and isinstance(obj.get("cases"), list):
            return list(obj["cases"])
        if isinstance(obj, list):
            return list(obj)
        raise ValueError(f"unsupported JSON manifest layout in {manifest_path}")

    with manifest_path.open("r", encoding="utf-8", newline="") as fh:
        lines = [ln for ln in fh if ln.strip() and not ln.startswith("#")]
    return list(csv.DictReader(lines, delimiter="\t"))


def discover_corpus(
    corpus_dir: Path | None,
    *,
    manifest_path: Path | None = None,
    only: Sequence[str] = (),
    exclude: Sequence[str] = (),
    mode: str = "auto",
    reject_dirs: tuple[str, ...] = ("rejects",),
) -> list[CorpusItem]:
    """Discover `.cpc` files and pair them with `.smt2` and expected verdicts."""
    items: list[CorpusItem] = []

    if manifest_path is not None:
        base_dir = corpus_dir if corpus_dir is not None else manifest_path.parent
        for row in _load_manifest_expectations(manifest_path):
            cpc_rel = str(row.get("cpc_path") or row.get("path") or "")
            if not cpc_rel:
                continue
            cpc_p = (base_dir / cpc_rel).resolve()
            smt2_rel = str(row.get("smt2_path") or "")
            smt2_p = (base_dir / smt2_rel).resolve() if smt2_rel else None
            if smt2_p is None:
                cand = cpc_p.with_suffix(".smt2")
                if cand.is_file():
                    smt2_p = cand
            exp = row.get("expected_verdict")
            items.append(
                CorpusItem(
                    relpath=cpc_rel,
                    cpc_path=cpc_p,
                    smt2_path=smt2_p,
                    pool=str(row.get("family") or row.get("pool") or "manifest"),
                    expected_verdict=str(exp) if exp else None,
                )
            )
    else:
        if corpus_dir is None or not corpus_dir.is_dir():
            raise FileNotFoundError(f"corpus directory does not exist: {corpus_dir}")
        for cpc_p in sorted(corpus_dir.rglob("*.cpc")):
            rel = cpc_p.relative_to(corpus_dir).as_posix()
            smt2_cand = cpc_p.with_suffix(".smt2")
            smt2_p = smt2_cand if smt2_cand.is_file() else None
            parts = Path(rel).parts
            pool = parts[0] if len(parts) > 1 else "root"
            in_reject = any(d in parts[:-1] for d in reject_dirs)
            if mode == "validate" or mode == "holes":
                exp: str | None = "accept"
            elif mode == "hole-free":
                exp = "reject" if in_reject else None
            elif mode == "auto":
                exp = "reject" if in_reject else "accept"
            else:
                exp = None
            items.append(
                CorpusItem(
                    relpath=rel,
                    cpc_path=cpc_p,
                    smt2_path=smt2_p,
                    pool=pool,
                    expected_verdict=exp,
                )
            )

    if only:
        items = [it for it in items if any(tok in it.relpath for tok in only)]
    if exclude:
        items = [it for it in items if not any(tok in it.relpath for tok in exclude)]
    return items


def build_checker_invocation(
    cmd_template: str | Sequence[str],
    cpc_path: Path,
    *,
    smt2_path: Path | None = None,
    relpath: str = "",
    use_stdin: bool = False,
    pass_smt2: bool = False,
) -> list[str]:
    """Expand `{cpc}`, `{smt2}`, `{stem}`, `{relpath}` placeholders in `--cmd`."""
    tokens = (
        shlex.split(cmd_template)
        if isinstance(cmd_template, str)
        else list(cmd_template)
    )
    if not tokens:
        raise ValueError("empty checker command")
    smt2_str = str(smt2_path) if smt2_path is not None else ""
    subs = {
        "{cpc}": str(cpc_path),
        "{smt2}": smt2_str,
        "{stem}": cpc_path.stem,
        "{relpath}": relpath or cpc_path.name,
    }
    had_cpc = any("{cpc}" in t for t in tokens)
    had_smt2 = any("{smt2}" in t for t in tokens)
    expanded: list[str] = []
    for tok in tokens:
        out = tok
        for k, v in subs.items():
            if k in out:
                out = out.replace(k, v)
        expanded.append(out)
    if pass_smt2 and not had_smt2 and smt2_path is not None:
        expanded.append(smt2_str)
    if not use_stdin and not had_cpc:
        expanded.append(str(cpc_path))
    return expanded


# ---------------------------------------------------------------------------
# Corpus Execution & Gate Verification
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FileRunRecord:
    """Collected per-file verdict, hole/node/step counts, timing, and RSS."""

    relpath: str
    pool: str
    expected_verdict: str | None
    verdict: str
    is_parse_error: bool
    returncode: int
    holes: int | None
    nodes: int | None
    steps: int | None
    checked_steps: int | None
    hole_rules: tuple[str, ...]
    wall_ms: float
    rss_kb: int
    static_cmds: int
    static_steps: int
    static_ab_only: bool
    compare_verdict: str | None = None
    verdict_parity: bool = True
    detail: str = ""

    def effective_steps(self) -> int:
        return self.steps if self.steps is not None else self.static_steps

    def effective_checked_steps(self) -> int:
        if self.checked_steps is not None:
            return self.checked_steps
        tot = self.effective_steps()
        if self.holes is not None:
            return max(0, tot - self.holes)
        return tot if self.verdict == "accept" else 0


@dataclass(frozen=True)
class GateCheckResult:
    """Result of evaluating one named acceptance gate."""

    gate: str
    passed: bool
    reason: str


def compute_log_log_slope(
    sizes: Sequence[float], times_ms: Sequence[float]
) -> float:
    """Ordinary least squares slope of `log(times_ms)` vs `log(sizes)`."""
    if len(sizes) != len(times_ms) or len(sizes) < 2:
        raise ValueError("need >= 2 matching (size, time_ms) points for slope fit")
    xs: list[float] = []
    ys: list[float] = []
    for s, t in zip(sizes, times_ms):
        if s <= 0 or t <= 0:
            raise ValueError(f"log-log fit requires positive values, got ({s}, {t})")
        xs.append(math.log(s))
        ys.append(math.log(t))
    mx = statistics.fmean(xs)
    my = statistics.fmean(ys)
    denom = sum((x - mx) ** 2 for x in xs)
    if denom == 0.0:
        raise ValueError("all sizes are identical; cannot fit log-log slope")
    numer = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return numer / denom


def _evaluate_one_item(
    item: CorpusItem,
    cmd_template: str,
    *,
    compare_cmd: str | None,
    timeout: float,
    use_stdin: bool,
    pass_smt2: bool,
    steps_only: bool,
    cwd: Path | None,
) -> FileRunRecord:
    cpc_text = item.cpc_path.read_text(encoding="utf-8", errors="replace")
    st = inspect_cpc_text(cpc_text)
    stdin_payload = cpc_text if use_stdin else None

    argv = build_checker_invocation(
        cmd_template,
        item.cpc_path,
        smt2_path=item.smt2_path,
        relpath=item.relpath,
        use_stdin=use_stdin,
        pass_smt2=pass_smt2,
    )
    proc_res = run_checker_process(argv, stdin_text=stdin_payload, cwd=cwd, timeout=timeout)
    parsed = parse_checker_output(proc_res, steps_only=steps_only)
    rss_kb = (
        parsed.reported_rss_kb
        if parsed.reported_rss_kb is not None
        else proc_res.rss_kb
    )

    cmp_verdict: str | None = None
    parity = True
    if compare_cmd is not None:
        cmp_argv = build_checker_invocation(
            compare_cmd,
            item.cpc_path,
            smt2_path=item.smt2_path,
            relpath=item.relpath,
            use_stdin=use_stdin,
            pass_smt2=pass_smt2,
        )
        cmp_res = run_checker_process(
            cmp_argv, stdin_text=stdin_payload, cwd=cwd, timeout=timeout
        )
        cmp_parsed = parse_checker_output(cmp_res, steps_only=steps_only)
        cmp_verdict = cmp_parsed.verdict
        parity = parsed.verdict == cmp_verdict

    return FileRunRecord(
        relpath=item.relpath,
        pool=item.pool,
        expected_verdict=item.expected_verdict,
        verdict=parsed.verdict,
        is_parse_error=parsed.is_parse_error,
        returncode=proc_res.returncode,
        holes=parsed.holes,
        nodes=parsed.nodes,
        steps=parsed.steps,
        checked_steps=parsed.checked_steps,
        hole_rules=parsed.hole_rules,
        wall_ms=round(proc_res.wall_ms, 3),
        rss_kb=rss_kb,
        static_cmds=st.cmds,
        static_steps=st.steps,
        static_ab_only=st.is_family_ab_only,
        compare_verdict=cmp_verdict,
        verdict_parity=parity,
        detail=parsed.detail,
    )


def evaluate_gates(
    records: Sequence[FileRunRecord],
    gates: Sequence[str],
    *,
    expected_total: int | None = None,
    expected_accepted: int | None = None,
    pinned_accepts: set[str] | None = None,
    max_large_triv_nodes: int = 200,
    min_checked_ratio: float = 0.883,
    min_checked_steps: int = 8465,
    strict_counts: bool = False,
    scale_points: Sequence[tuple[float, float]] = (),
    max_slope: float = 1.1,
) -> list[GateCheckResult]:
    """Evaluate requested Gate `G0.1`/`G0.2`/`G1.1`/`G1.2` assertions."""
    results: list[GateCheckResult] = []
    infra_bad = [r for r in records if r.verdict in ("timeout", "crash", "error")]
    accepted = [r for r in records if r.verdict == "accept"]
    total = len(records)

    for gate in gates:
        if gate == "G0.1":
            bad = [r for r in records if r.verdict != "accept"]
            if expected_total is not None and total != expected_total:
                results.append(
                    GateCheckResult(
                        "G0.1",
                        False,
                        f"expected {expected_total} proofs, got {total}",
                    )
                )
            elif bad:
                sample = ", ".join(f"{r.relpath}:{r.verdict}" for r in bad[:5])
                results.append(
                    GateCheckResult(
                        "G0.1",
                        False,
                        f"{len(bad)}/{total} failed validation ({sample})",
                    )
                )
            else:
                results.append(
                    GateCheckResult(
                        "G0.1", True, f"{total}/{total} proofs validated cleanly"
                    )
                )

        elif gate == "G0.2":
            triv = [
                r
                for r in records
                if Path(r.relpath).stem == "bv_bvult-large-triv"
            ]
            if not triv:
                results.append(
                    GateCheckResult(
                        "G0.2",
                        False,
                        "bv_bvult-large-triv not found in corpus run",
                    )
                )
                continue
            bad_triv = [
                r for r in triv if r.nodes is None or r.nodes > max_large_triv_nodes
            ]
            if bad_triv:
                desc = ", ".join(f"{r.relpath}:nodes={r.nodes}" for r in bad_triv)
                results.append(
                    GateCheckResult(
                        "G0.2",
                        False,
                        f"bv_bvult-large-triv node limit <= {max_large_triv_nodes} failed ({desc})",
                    )
                )
                continue
            slope_note = ""
            if scale_points:
                xs = [p[0] for p in scale_points]
                ys = [p[1] for p in scale_points]
                slope = compute_log_log_slope(xs, ys)
                if slope > max_slope:
                    results.append(
                        GateCheckResult(
                            "G0.2",
                            False,
                            f"log-log slope {slope:.3f} exceeds max {max_slope:.3f}",
                        )
                    )
                    continue
                slope_note = f", slope={slope:.3f} <= {max_slope:.3f}"
            node_val = triv[0].nodes
            results.append(
                GateCheckResult(
                    "G0.2",
                    True,
                    f"bv_bvult-large-triv nodes={node_val} <= {max_large_triv_nodes}{slope_note}",
                )
            )

        elif gate == "G1.1":
            mismatches = [r for r in records if not r.verdict_parity]
            unaccepted = [r for r in records if r.verdict != "accept"]
            tot_steps = sum(r.effective_steps() for r in records)
            chk_steps = sum(r.effective_checked_steps() for r in records)
            ratio = (chk_steps / tot_steps) if tot_steps > 0 else 0.0
            ab_holes = [
                (r.relpath, hr)
                for r in records
                for hr in r.hole_rules
                if hr in FAMILY_AB_CONSTRUCTORS
            ]
            if infra_bad or unaccepted:
                results.append(
                    GateCheckResult(
                        "G1.1",
                        False,
                        f"{len(unaccepted)}/{total} did not replay in holes mode",
                    )
                )
            elif mismatches:
                sample = ", ".join(r.relpath for r in mismatches[:5])
                results.append(
                    GateCheckResult(
                        "G1.1",
                        False,
                        f"{len(mismatches)} differential parity mismatch(es) ({sample})",
                    )
                )
            elif ab_holes:
                sample = ", ".join(f"{p}:{rule}" for p, rule in ab_holes[:5])
                results.append(
                    GateCheckResult(
                        "G1.1",
                        False,
                        f"hole emitted for Family A/B constructor ({sample})",
                    )
                )
            elif ratio + 1e-12 < min_checked_ratio:
                results.append(
                    GateCheckResult(
                        "G1.1",
                        False,
                        f"checked ratio {ratio:.4f} < {min_checked_ratio:.4f} "
                        f"({chk_steps}/{tot_steps})",
                    )
                )
            elif (strict_counts or tot_steps >= 9588) and chk_steps < min_checked_steps:
                results.append(
                    GateCheckResult(
                        "G1.1",
                        False,
                        f"checked steps {chk_steps} < {min_checked_steps}",
                    )
                )
            else:
                results.append(
                    GateCheckResult(
                        "G1.1",
                        True,
                        f"{total}/{total} replayed, {chk_steps}/{tot_steps} "
                        f"({100.0 * ratio:.2f}%) kernel-checked",
                    )
                )

        elif gate == "G1.2":
            holey_accepts = [
                r for r in accepted if r.holes is not None and r.holes > 0
            ]
            bad_rejects = [
                r
                for r in accepted
                if "rejects" in Path(r.relpath).parts
            ]
            if infra_bad:
                results.append(
                    GateCheckResult(
                        "G1.2", False, f"{len(infra_bad)} crash/timeout/error(s)"
                    )
                )
            elif holey_accepts:
                results.append(
                    GateCheckResult(
                        "G1.2",
                        False,
                        f"{len(holey_accepts)} accepted proof(s) reported holes > 0",
                    )
                )
            elif bad_rejects:
                results.append(
                    GateCheckResult(
                        "G1.2",
                        False,
                        f"known unsound reject proof accepted: {bad_rejects[0].relpath}",
                    )
                )
            elif pinned_accepts is not None:
                got_set = {r.relpath for r in accepted}
                if got_set != pinned_accepts:
                    extra = sorted(got_set - pinned_accepts)[:5]
                    missing = sorted(pinned_accepts - got_set)[:5]
                    results.append(
                        GateCheckResult(
                            "G1.2",
                            False,
                            f"accepted set != pinned ({len(got_set)} vs {len(pinned_accepts)}; "
                            f"extra={extra}, missing={missing})",
                        )
                    )
                else:
                    results.append(
                        GateCheckResult(
                            "G1.2",
                            True,
                            f"{len(got_set)}/{total} accepted matching pinned list",
                        )
                    )
            elif expected_accepted is not None and len(accepted) != expected_accepted:
                results.append(
                    GateCheckResult(
                        "G1.2",
                        False,
                        f"accepted {len(accepted)} != expected {expected_accepted}",
                    )
                )
            else:
                eligible = sum(1 for r in records if r.static_ab_only)
                results.append(
                    GateCheckResult(
                        "G1.2",
                        True,
                        f"{len(accepted)}/{total} hole-free accepted "
                        f"(static Family A/B eligible: {eligible})",
                    )
                )
        else:
            results.append(GateCheckResult(gate, False, f"unknown gate {gate!r}"))

    return results


def _load_scale_points(path: Path) -> list[tuple[float, float]]:
    obj = json.loads(path.read_text(encoding="utf-8"))
    rows = obj.get("records", obj.get("cases", obj)) if isinstance(obj, dict) else obj
    pts: list[tuple[float, float]] = []
    for row in rows:
        size = row.get("static_cmds") or row.get("expected_cmds") or row.get("steps") or row.get("param")
        wall = row.get("wall_ms") or row.get("median_ms")
        if size and wall:
            pts.append((float(size), float(wall)))
    return pts


def run_corpus(
    items: Sequence[CorpusItem],
    cmd_template: str,
    *,
    compare_cmd: str | None = None,
    jobs: int = 4,
    timeout: float = 60.0,
    use_stdin: bool = False,
    pass_smt2: bool = False,
    steps_only: bool = False,
    cwd: Path | None = None,
) -> list[FileRunRecord]:
    """Execute checker over all `items` in parallel and return sorted records."""
    if not items:
        return []
    workers = max(1, min(jobs, len(items)))
    records: list[FileRunRecord] = []
    with cf.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [
            pool.submit(
                _evaluate_one_item,
                item,
                cmd_template,
                compare_cmd=compare_cmd,
                timeout=timeout,
                use_stdin=use_stdin,
                pass_smt2=pass_smt2,
                steps_only=steps_only,
                cwd=cwd,
            )
            for item in items
        ]
        for fut in cf.as_completed(futs):
            records.append(fut.result())
    records.sort(key=lambda r: r.relpath)
    return records


def summarize_records(
    records: Sequence[FileRunRecord], gate_results: Sequence[GateCheckResult]
) -> dict[str, Any]:
    """Aggregate corpus run metrics into a JSON-serializable summary dict."""
    counts: dict[str, int] = {"accept": 0, "reject": 0, "timeout": 0, "crash": 0, "error": 0}
    for r in records:
        counts[r.verdict] = counts.get(r.verdict, 0) + 1
    walls = [r.wall_ms for r in records]
    rss_vals = [r.rss_kb for r in records]
    holes_known = [r.holes for r in records if r.holes is not None]
    nodes_known = [r.nodes for r in records if r.nodes is not None]
    tot_steps = sum(r.effective_steps() for r in records)
    chk_steps = sum(r.effective_checked_steps() for r in records)

    expect_mismatches = [
        r.relpath
        for r in records
        if r.expected_verdict is not None and r.verdict != r.expected_verdict
    ]

    return {
        "schema": 1,
        "total": len(records),
        "counts": counts,
        "expect_mismatches": expect_mismatches,
        "total_holes": sum(holes_known) if holes_known else None,
        "total_nodes": sum(nodes_known) if nodes_known else None,
        "max_nodes": max(nodes_known) if nodes_known else None,
        "total_steps": tot_steps,
        "checked_steps": chk_steps,
        "checked_ratio": round(chk_steps / tot_steps, 4) if tot_steps else 0.0,
        "static_ab_eligible": sum(1 for r in records if r.static_ab_only),
        "total_wall_ms": round(sum(walls), 3),
        "median_wall_ms": round(statistics.median(walls), 3) if walls else 0.0,
        "max_wall_ms": round(max(walls), 3) if walls else 0.0,
        "max_rss_kb": max(rss_vals) if rss_vals else 0,
        "gates": [asdict(g) for g in gate_results],
        "records": [asdict(r) for r in records],
    }


def write_json_report(out_json: Path | None, payload: Any) -> None:
    if out_json is not None:
        out_json.parent.mkdir(parents=True, exist_ok=True)
        out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")


def write_tsv_report(
    out_tsv: Path | None, cols: Sequence[str], rows: Sequence[dict[str, Any]]
) -> None:
    if out_tsv is not None:
        out_tsv.parent.mkdir(parents=True, exist_ok=True)
        with out_tsv.open("w", encoding="utf-8", newline="") as fh:
            writer = csv.DictWriter(fh, fieldnames=cols, delimiter="\t", extrasaction="ignore")
            writer.writeheader()
            for row in rows:
                writer.writerow(row)


def _write_outputs(
    summary: dict[str, Any],
    records: Sequence[FileRunRecord],
    out_json: Path | None,
    out_tsv: Path | None,
) -> None:
    write_json_report(out_json, summary)
    cols = [
        "relpath",
        "pool",
        "expected_verdict",
        "verdict",
        "returncode",
        "holes",
        "nodes",
        "steps",
        "checked_steps",
        "wall_ms",
        "rss_kb",
        "static_cmds",
        "static_steps",
        "static_ab_only",
        "compare_verdict",
        "verdict_parity",
        "detail",
    ]
    write_tsv_report(out_tsv, cols, [asdict(r) for r in records])


def _default_corpus_dir() -> Path:
    return Path(__file__).resolve().parents[2] / "test" / "cpc" / "corpus"


def add_common_cli_args(
    parser: argparse.ArgumentParser, *, default_timeout: float = 60.0
) -> None:
    """Register CLI flags shared by `run_corpus.py` and `run_mutants.py`."""
    parser.add_argument("--cmd", required=True, help="checker command (supports {cpc}, {smt2})")
    parser.add_argument(
        "--corpus-dir",
        type=Path,
        default=None,
        help="directory of .cpc fixtures (default: test/cpc/corpus)",
    )
    parser.add_argument("--manifest", type=Path, default=None, help="optional TSV/JSON manifest")
    parser.add_argument("--only", action="append", default=[], help="substring filter (repeatable)")
    parser.add_argument(
        "--exclude", action="append", default=[], help="substring exclusion (repeatable)"
    )
    parser.add_argument("--jobs", type=int, default=4, help="parallel workers (default: 4)")
    parser.add_argument("--timeout", type=float, default=default_timeout, help="timeout seconds")
    parser.add_argument("--stdin", action="store_true", help="feed .cpc file via stdin")
    parser.add_argument("--pass-smt2", action="store_true", help="append paired .smt2 path")
    parser.add_argument("--steps-only", action="store_true", help="treat check:true as accept")
    parser.add_argument("--out-json", type=Path, default=None)
    parser.add_argument("--out-tsv", type=Path, default=None)
    parser.add_argument("--quiet", action="store_true")


def discover_cli_items(args: argparse.Namespace, *, mode: str) -> list[CorpusItem] | None:
    """Discover `.cpc` fixtures from parsed CLI args, reporting errors to stderr."""
    corpus_dir = args.corpus_dir
    if corpus_dir is None and args.manifest is None:
        corpus_dir = _default_corpus_dir()
    try:
        items = discover_corpus(
            corpus_dir,
            manifest_path=args.manifest,
            only=args.only,
            exclude=args.exclude,
            mode=mode,
        )
    except FileNotFoundError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return None
    if not items:
        print("error: no .cpc fixtures discovered", file=sys.stderr)
        return None
    return items


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    add_common_cli_args(parser, default_timeout=60.0)
    parser.add_argument(
        "--compare-cmd",
        default=None,
        help="optional reference checker command for differential verdict parity (G1.1)",
    )
    parser.add_argument(
        "--mode",
        choices=("auto", "validate", "holes", "hole-free"),
        default="auto",
        help="expected verdict interpretation mode (default: auto)",
    )
    parser.add_argument(
        "--gate",
        action="append",
        default=[],
        help="check gate: G0.1, G0.2, G1.1, G1.2, or all (repeatable)",
    )
    parser.add_argument("--expected-total", type=int, default=None)
    parser.add_argument("--expected-accepted", type=int, default=None)
    parser.add_argument("--pinned-list", type=Path, default=None)
    parser.add_argument("--max-large-triv-nodes", type=int, default=200)
    parser.add_argument("--min-checked-ratio", type=float, default=0.883)
    parser.add_argument("--min-checked-steps", type=int, default=8465)
    parser.add_argument("--strict-counts", action="store_true")
    parser.add_argument("--scale-json", type=Path, default=None)
    parser.add_argument("--max-slope", type=float, default=1.1)
    args = parser.parse_args(argv)

    items = discover_cli_items(args, mode=args.mode)
    if items is None:
        return 2

    gates: list[str] = []
    for g in args.gate:
        if g == "all":
            for name in ("G0.1", "G0.2", "G1.1", "G1.2"):
                if name not in gates:
                    gates.append(name)
        elif g not in gates:
            gates.append(g)

    pinned_set: set[str] | None = None
    if args.pinned_list is not None:
        pinned_set = {
            ln.strip()
            for ln in args.pinned_list.read_text(encoding="utf-8").splitlines()
            if ln.strip() and not ln.strip().startswith("#")
        }

    scale_pts = _load_scale_points(args.scale_json) if args.scale_json else []
    records = run_corpus(
        items,
        args.cmd,
        compare_cmd=args.compare_cmd,
        jobs=args.jobs,
        timeout=args.timeout,
        use_stdin=args.stdin,
        pass_smt2=args.pass_smt2,
        steps_only=args.steps_only,
    )
    gate_results = evaluate_gates(
        records,
        gates,
        expected_total=args.expected_total,
        expected_accepted=args.expected_accepted,
        pinned_accepts=pinned_set,
        max_large_triv_nodes=args.max_large_triv_nodes,
        min_checked_ratio=args.min_checked_ratio,
        min_checked_steps=args.min_checked_steps,
        strict_counts=args.strict_counts,
        scale_points=scale_pts,
        max_slope=args.max_slope,
    )
    summary = summarize_records(records, gate_results)
    _write_outputs(summary, records, args.out_json, args.out_tsv)

    if not args.quiet:
        c = summary["counts"]
        print(
            f"corpus: {summary['total']} files | accept={c['accept']} "
            f"reject={c['reject']} timeout={c['timeout']} crash={c['crash']} "
            f"error={c['error']} | checked={summary['checked_steps']}/{summary['total_steps']} "
            f"({100.0 * summary['checked_ratio']:.2f}%) | "
            f"med={summary['median_wall_ms']:.2f}ms max={summary['max_wall_ms']:.2f}ms "
            f"max_rss={summary['max_rss_kb']}KB"
        )
        for g in gate_results:
            tag = "PASS" if g.passed else "FAIL"
            print(f"  gate {g.gate}: {tag} — {g.reason}")

    infra_fail = any(r.verdict in ("timeout", "crash", "error") for r in records)
    expect_fail = (not gates) and bool(summary["expect_mismatches"])
    gate_fail = any(not g.passed for g in gate_results)
    return 1 if (infra_fail or expect_fail or gate_fail) else 0


if __name__ == "__main__":
    raise SystemExit(main())
