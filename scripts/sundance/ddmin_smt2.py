#!/usr/bin/env python3
"""Delta-minimizer for SMT-LIB2 failure reproducers (`SUN-ROAD-3`).

Shrinks failing SMT-LIB2 scripts via command-level `ddmin`, conjunction flattening,
declaration pruning, and AST subterm simplification to `< 30` lines, and emits a
ready-to-paste `LeanQbeTest/T/` regression test skeleton.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
from typing import Any, Callable, Sequence, TypeVar

_SUNDANCE_DIR = Path(__file__).resolve().parent
if str(_SUNDANCE_DIR) not in sys.path:
  sys.path.insert(0, str(_SUNDANCE_DIR))

from model_checker import format_sexpr, parse_sexprs, split_smt2_commands  # noqa: E402

T = TypeVar("T")

_DECL_HEADS = frozenset({
    "set-logic",
    "set-option",
    "set-info",
    "declare-sort",
    "define-sort",
    "declare-const",
    "declare-fun",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "declare-datatype",
    "declare-datatypes",
})

_VARIADIC_DROP_HEADS = frozenset({
    "and",
    "or",
    "xor",
    "+",
    "*",
    "bvadd",
    "bvmul",
    "bvand",
    "bvor",
    "bvxor",
    "distinct",
})

_UNARY_UNWRAP_HEADS = frozenset({
    "not",
    "bvnot",
    "bvneg",
    "-",
    "abs",
    "to_real",
    "to_int",
})

_BINARY_ASSOC_HEADS = frozenset({"and", "or", "xor", "=>"})


class _BudgetExhausted(Exception):
  """Internal signal stopping search once the predicate evaluation budget ends."""


def ddmin_list(items: list[T], pred: Callable[[list[T]], bool]) -> list[T]:
  """Run classic Zeller/Hildebrandt delta-debugging (`ddmin`) over `items`."""
  cur = list(items)
  if not cur:
    return cur
  if len(cur) == 1:
    return [] if pred([]) else cur
  n = 2
  while len(cur) >= 2:
    chunk_size = max(1, (len(cur) + n - 1) // n)
    reduced = False
    for start in range(0, len(cur), chunk_size):
      complement = cur[:start] + cur[start + chunk_size :]
      if pred(complement):
        cur = complement
        n = max(n - 1, 2)
        reduced = True
        break
    if reduced:
      continue
    if n > 2:
      for start in range(0, len(cur), chunk_size):
        subset = cur[start : start + chunk_size]
        if len(subset) < len(cur) and pred(subset):
          cur = subset
          n = 2
          reduced = True
          break
      if reduced:
        continue
    if n >= len(cur):
      break
    n = min(len(cur), n * 2)
  if len(cur) == 1 and pred([]):
    return []
  return cur


def _parse_forms(smt2_src: str) -> list[Any]:
  """Parse an SMT-LIB2 script into top-level command S-expressions."""
  forms: list[Any] = []
  for cmd in split_smt2_commands(smt2_src):
    parsed = parse_sexprs(cmd)
    forms.extend(parsed)
  return forms


def _format_forms(forms: Sequence[Any]) -> str:
  """Render top-level command S-expressions one compact command per line."""
  return "\n".join(format_sexpr(form) for form in forms) + ("\n" if forms else "")


def _cmd_head(form: Any) -> str:
  """Return the lowercase head symbol of a command S-expression, if any."""
  if isinstance(form, list) and form and isinstance(form[0], str):
    return form[0].lower()
  return ""


def _flatten_conjunctions(forms: Sequence[Any]) -> list[Any]:
  """Split top-level `(assert (and c1 ... ck))` into separate assertions."""
  out: list[Any] = []
  for form in forms:
    if (
        isinstance(form, list)
        and len(form) == 2
        and _cmd_head(form) == "assert"
        and isinstance(form[1], list)
        and form[1]
        and form[1][0] == "and"
        and len(form[1]) >= 2
    ):
      for sub in form[1][1:]:
        out.append(["assert", sub])
    else:
      out.append(form)
  return out


def _simplify_local_term(term: Any) -> list[Any]:
  """Return candidate simpler forms directly derived from `term`."""
  if not isinstance(term, list) or not term:
    return []
  head = term[0] if isinstance(term[0], str) else ""
  cands: list[Any] = []

  if head in _UNARY_UNWRAP_HEADS and len(term) == 2:
    cands.append(term[1])
  elif head == "ite" and len(term) == 4:
    cands.append(term[2])
    cands.append(term[3])
  elif head in _BINARY_ASSOC_HEADS and len(term) == 3:
    cands.append(term[1])
    cands.append(term[2])
  elif head in _VARIADIC_DROP_HEADS and len(term) >= 4:
    for idx in range(1, len(term)):
      cands.append([head, *term[1:idx], *term[idx + 1 :]])
  elif head == "let" and len(term) == 3 and isinstance(term[1], list):
    if not term[1]:
      cands.append(term[2])
    else:
      cands.append(term[2])
      if len(term[1]) > 1:
        for idx in range(len(term[1])):
          trimmed = term[1][:idx] + term[1][idx + 1 :]
          cands.append(["let", trimmed, term[2]])
  elif head in ("forall", "exists") and len(term) == 3:
    cands.append(term[2])
  return cands


def _simplify_term_variants(term: Any, max_variants: int = 24) -> list[Any]:
  """Generate single-step simplified S-expression variants for `term`."""
  variants = list(_simplify_local_term(term))
  if len(variants) >= max_variants or not isinstance(term, list):
    return variants[:max_variants]
  for idx, child in enumerate(term):
    if idx == 0 and isinstance(child, str):
      continue
    for sub in _simplify_term_variants(child, max_variants=max_variants - len(variants)):
      variants.append([*term[:idx], sub, *term[idx + 1 :]])
      if len(variants) >= max_variants:
        return variants[:max_variants]
  return variants


def _sanitized_lean_ident(name: str) -> str:
  """Convert an arbitrary case name into a valid lowerCamel Lean identifier."""
  cleaned = re.sub(r"[^A-Za-z0-9_]", "_", name).strip("_")
  if not cleaned:
    cleaned = "minRepro"
  if cleaned[0].isdigit():
    cleaned = f"case_{cleaned}"
  return cleaned[0].lower() + cleaned[1:]


def to_lean_regression_skeleton(
    smt2_src: str,
    *,
    case_name: str = "minRepro",
    theory: str = "AUTO",
) -> str:
  """Format a minimized SMT-LIB2 reproducer as a `LeanQbeTest/T/` regression stub."""
  ident = _sanitized_lean_ident(case_name)
  escaped_lines = smt2_src.rstrip("\n").replace("\\", "\\\\").replace('"', '\\"')
  quoted_lines = [f'  "{line}\\n"' for line in escaped_lines.splitlines()] or ['  ""']
  smt2_expr = " ++\n".join(quoted_lines)
  return (
      "/-!\n"
      f"Minimal `{theory}` regression extracted by `scripts/sundance/ddmin_smt2.py`.\n"
      "-/\n\n"
      "section Regression\n\n"
      f"def {ident}Smt2 : String :=\n"
      f"{smt2_expr}\n\n"
      f"-- Paste into `LeanQbeTest/T/SundanceFrontendTest.lean` or a dedicated leaf test:\n"
      f"-- example : {ident}Smt2.length > 0 := by decide\n\n"
      "end Regression\n"
  )


class MinimizeResult:
  """Result bundle returned by `minimize_smt2`."""

  def __init__(
      self,
      *,
      smt2: str,
      orig_lines: int,
      final_lines: int,
      orig_commands: int,
      final_commands: int,
      eval_calls: int,
      lean_skeleton: str,
  ) -> None:
    self.smt2 = smt2
    self.orig_lines = orig_lines
    self.final_lines = final_lines
    self.orig_commands = orig_commands
    self.final_commands = final_commands
    self.eval_calls = eval_calls
    self.lean_skeleton = lean_skeleton

  def to_dict(self) -> dict[str, Any]:
    """Return a JSON-serializable summary of minimization statistics."""
    return {
        "orig_lines": self.orig_lines,
        "final_lines": self.final_lines,
        "orig_commands": self.orig_commands,
        "final_commands": self.final_commands,
        "eval_calls": self.eval_calls,
    }


def _shrink_command_stream(
    forms: list[Any], pred: Callable[[str], bool]
) -> list[Any]:
  """Run two-phase `ddmin` over script body assertions first, then declarations."""
  body_indices = [i for i, f in enumerate(forms) if _cmd_head(f) not in _DECL_HEADS]
  if len(body_indices) > 1:
    # Keep `(check-sat)` separate from `assert` shrinking so dead assertions drop fast.
    assert_indices = [i for i in body_indices if _cmd_head(forms[i]) != "check-sat"]
    if assert_indices:
      kept_assert = set(
          ddmin_list(
              assert_indices,
              lambda cand: pred(
                  _format_forms(
                      [
                          f
                          for idx, f in enumerate(forms)
                          if idx not in assert_indices or idx in cand
                      ]
                  )
              ),
          )
      )
      forms = [
          f
          for idx, f in enumerate(forms)
          if idx not in assert_indices or idx in kept_assert
      ]

  # Shrink declarations and remaining non-essential commands via ddmin.
  pinned = {i for i, f in enumerate(forms) if _cmd_head(f) == "check-sat"}
  if len(pinned) == len(forms):
    return forms
  shrinkable = [i for i in range(len(forms)) if i not in pinned]
  if shrinkable:
    kept = set(
        ddmin_list(
            shrinkable,
            lambda cand: pred(
                _format_forms(
                    [f for idx, f in enumerate(forms) if idx in pinned or idx in cand]
                )
            ),
        )
    )
    forms = [f for idx, f in enumerate(forms) if idx in pinned or idx in kept]
  return forms


def minimize_smt2(
    smt2_src: str,
    predicate: Callable[[str], bool],
    *,
    max_lines: int = 29,
    max_evals: int = 2000,
    case_name: str = "minRepro",
    theory: str = "AUTO",
) -> MinimizeResult:
  """Shrink a failing SMT-LIB2 script until no smaller failing candidate exists."""
  cache: dict[str, bool] = {}
  eval_calls = 0

  def cached_pred(candidate: str) -> bool:
    nonlocal eval_calls
    if candidate in cache:
      return cache[candidate]
    if eval_calls >= max_evals:
      raise _BudgetExhausted()
    eval_calls += 1
    res = bool(predicate(candidate))
    cache[candidate] = res
    return res

  if not cached_pred(smt2_src):
    raise ValueError("Initial SMT-LIB2 input does not trigger predicate")

  orig_lines = len(smt2_src.splitlines())
  forms = _parse_forms(smt2_src)
  orig_commands = len(forms)

  try:
    if cached_pred(_format_forms(forms)):
      forms = _shrink_command_stream(forms, cached_pred)
      flattened = _flatten_conjunctions(forms)
      if len(flattened) != len(forms) and cached_pred(_format_forms(flattened)):
        forms = _shrink_command_stream(flattened, cached_pred)

      # Subterm simplification fixpoint across remaining assertions.
      changed = True
      while changed:
        changed = False
        for idx, form in enumerate(forms):
          if _cmd_head(form) != "assert" or len(form) != 2:
            continue
          for alt in _simplify_term_variants(form[1]):
            trial = list(forms)
            trial[idx] = ["assert", alt]
            if cached_pred(_format_forms(trial)):
              forms = trial
              changed = True
              break
          if changed:
            break

      forms = _shrink_command_stream(forms, cached_pred)
      # Prefer single-pass check-sat minimization if script shrunk below threshold.
      if len(_format_forms(forms).splitlines()) > max_lines:
        forms = _shrink_command_stream(forms, cached_pred)
  except _BudgetExhausted:
    pass

  best_src = _format_forms(forms)
  if not cached_pred_safe(cache, best_src, smt2_src):
    best_src = smt2_src

  lean_stub = to_lean_regression_skeleton(best_src, case_name=case_name, theory=theory)
  return MinimizeResult(
      smt2=best_src,
      orig_lines=orig_lines,
      final_lines=len(best_src.splitlines()),
      orig_commands=orig_commands,
      final_commands=len(forms),
      eval_calls=eval_calls,
      lean_skeleton=lean_stub,
  )


def cached_pred_safe(cache: dict[str, bool], candidate: str, fallback: str) -> bool:
  """Return cached verdict for `candidate`, preferring fallback if unverified."""
  if candidate in cache:
    return cache[candidate]
  return candidate == fallback


def make_cmd_predicate(
    cmd_template: str,
    *,
    fail_on_nonzero: bool = True,
    regex: str | None = None,
    timeout_s: float = 5.0,
) -> Callable[[str], bool]:
  """Build a minimization predicate executing `cmd_template` on a temp `.smt2` file."""
  pattern = re.compile(regex, re.MULTILINE) if regex else None

  def _pred(smt2_src: str) -> bool:
    with tempfile.TemporaryDirectory() as tmpdir:
      path = Path(tmpdir) / "cand.smt2"
      path.write_text(smt2_src, encoding="utf-8")
      if "{file}" in cmd_template:
        argv = shlex.split(cmd_template.replace("{file}", str(path)))
      else:
        argv = [*shlex.split(cmd_template), str(path)]
      try:
        proc = subprocess.run(
            argv, capture_output=True, text=True, timeout=timeout_s, check=False
        )
      except subprocess.TimeoutExpired:
        return False
      combined = proc.stdout + "\n" + proc.stderr
      if pattern is not None:
        return bool(pattern.search(combined))
      if "AddressSanitizer" in combined or "UndefinedBehaviorSanitizer" in combined:
        return True
      return fail_on_nonzero and proc.returncode != 0

  return _pred


def main(argv: Sequence[str] | None = None) -> int:
  parser = argparse.ArgumentParser(description="Delta-minimize a failing SMT-LIB2 script")
  parser.add_argument("input", type=Path, help="Failing .smt2 input file")
  parser.add_argument("--cmd", required=True, help="Command with optional {file} placeholder")
  parser.add_argument("--regex", default=None, help="Match regex in stdout/stderr instead of exit!=0")
  parser.add_argument("--max-lines", type=int, default=29, help="Target max line count (default 29)")
  parser.add_argument("--max-evals", type=int, default=2000, help="Evaluation call budget")
  parser.add_argument("--timeout", type=float, default=5.0, help="Per-run timeout seconds")
  parser.add_argument("-o", "--out-smt2", type=Path, default=None, help="Write minimized .smt2")
  parser.add_argument("--lean-out", type=Path, default=None, help="Write Lean regression stub")
  parser.add_argument("--case-name", default="minRepro", help="Lean regression identifier prefix")
  parser.add_argument("--theory", default="AUTO", help="Theory label for Lean header comment")
  args = parser.parse_args(argv)

  src = args.input.read_text(encoding="utf-8")
  pred = make_cmd_predicate(
      args.cmd, fail_on_nonzero=(args.regex is None), regex=args.regex, timeout_s=args.timeout
  )
  res = minimize_smt2(
      src,
      pred,
      max_lines=args.max_lines,
      max_evals=args.max_evals,
      case_name=args.case_name,
      theory=args.theory,
  )
  if args.out_smt2:
    args.out_smt2.write_text(res.smt2, encoding="utf-8")
  else:
    sys.stdout.write(res.smt2)
  if args.lean_out:
    args.lean_out.write_text(res.lean_skeleton, encoding="utf-8")
  sys.stderr.write(json.dumps(res.to_dict()) + "\n")
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
