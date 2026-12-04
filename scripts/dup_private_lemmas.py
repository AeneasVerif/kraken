#!/usr/bin/env python3
"""Read-only analyzer for duplicate pure `private theorem`/`lemma` statements.

Scans Lean proof directories (default: `LeanQbe/T/Examples/{Kissat,Cec,Vibesat}/Proofs`),
parses `private theorem`/`lemma` signatures, filters to pure `BitVec`/`List`/`Nat`/`Option`
statements, alpha-renames binders canonically, and hashes statements to find clusters
occurring in >= 3 distinct files for potential promotion to `LeanQbe/T/Logic/Arith.lean`.
"""

from __future__ import annotations

import argparse
import collections
import dataclasses
import hashlib
import json
import sys
from pathlib import Path

DEFAULT_ROOTS: tuple[str, ...] = (
    "LeanQbe/T/Examples/Kissat/Proofs",
    "LeanQbe/T/Examples/Cec/Proofs",
    "LeanQbe/T/Examples/Vibesat/Proofs",
)

# Pure global type/constant roots allowed in candidates for `Logic/Arith.lean`.
PURE_ROOTS: frozenset[str] = frozenset({
    "BitVec", "List", "Nat", "Option",
    "Bool", "Prop", "Sort", "Type", "Fin", "Prod", "Unit", "PUnit", "Empty",
    "True", "False", "true", "false", "And", "Or", "Not", "Iff", "Eq", "Ne",
    "HEq", "Exists", "Subtype", "ite", "dite", "cond", "decide", "min", "max",
    "BEq", "Ord", "Ordering", "LT", "LE", "GE", "GT", "OfNat", "Neg",
    "Complement", "HAdd", "HSub", "HMul", "HDiv", "HMod", "HAnd", "HOr",
    "HXor", "HShiftLeft", "HShiftRight", "Max", "Min", "none", "some", "nil",
    "cons", "sorry", "admit",
})

# Syntax keywords that do not behave as global constant dependencies.
SYNTAX_KEYWORDS: frozenset[str] = frozenset({
    "forall", "exists", "fun", "let", "in", "if", "then", "else", "match",
    "with", "by", "have", "show", "at", "do", "return", "where",
})

UNICODE_OP_NORM: dict[str, str] = {
    "→": "->",
    "∀": "forall",
    "∃": "exists",
    "λ": "fun",
    "≤": "<=",
    "≥": ">=",
    "≠": "!=",
    "↔": "<->",
    "∧": "/\\",
    "∨": "\\/",
    "¬": "Not",
    "×": "*",
}

MULTI_OPS: tuple[str, ...] = (
    "<->", ":=", "=>", "->", "<-", "/\\", "\\/", "<=", ">=", "!=", "::",
    "++", "&&&", "|||", "^^^", "<<<", ">>>", "~~~", "&&", "||", "//", "|>",
    "<|", "**", "#[", ".{",
)

DECL_STOP_WORDS: frozenset[str] = frozenset({
    "private", "protected", "public", "theorem", "lemma", "def", "abbrev",
    "instance", "structure", "inductive", "class", "section", "namespace",
    "end", "open", "variable", "universe", "set_option", "attribute",
})

OPEN_DELIMS: frozenset[str] = frozenset({"(", "{", "[", "#[", ".{", "⦃", "⟨"})
CLOSE_FOR: dict[str, str] = {
    "(": ")",
    "{": "}",
    "[": "]",
    "#[": "]",
    ".{": "}",
    "⦃": "⦄",
    "⟨": "⟩",
}
CLOSE_DELIMS: frozenset[str] = frozenset(CLOSE_FOR.values())
BINDER_OPENS: frozenset[str] = frozenset({"(", "{", "[", "⦃"})


@dataclasses.dataclass(frozen=True)
class Token:
    kind: str  # "IDENT", "LIT", "OP"
    val: str
    line: int
    col: int


@dataclasses.dataclass(frozen=True)
class LemmaOccurrence:
    file: str
    line: int
    name: str
    canonical: str
    stmt_hash: str


@dataclasses.dataclass(frozen=True)
class DuplicateCluster:
    stmt_hash: str
    canonical: str
    file_count: int
    occurrence_count: int
    occurrences: tuple[LemmaOccurrence, ...]


def strip_comments_and_strings(src: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string/char
    literals while preserving exact newline structure."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            out.append('""')
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else "")
                    i += 2
                    continue
                if c == '"':
                    i += 1
                    break
                if c == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "'" and i + 1 < n and not (src[i + 1].isspace()):
            # Heuristic for Lean char literals `'a'` or `'\n'`, avoiding type primes `α'`.
            if src[i + 1] == "\\":
                end = i + 2
                while end < n and src[end] != "'" and src[end] != "\n":
                    end += 1
                if end < n and src[end] == "'":
                    out.append(" '' ")
                    i = end + 1
                    continue
            elif i + 2 < n and src[i + 2] == "'" and src[i + 1] != "'":
                out.append(" '' ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _is_ident_start(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def _is_ident_cont(ch: str) -> bool:
    return ch == "_" or ch == "'" or ch.isalnum() or ch in "₀₁₂₃₄₅₆₇₈₉"


def tokenize_lean(cleaned: str) -> list[Token]:
    """Tokenize comment/string-stripped Lean source into IDENT, LIT, and OP tokens."""
    tokens: list[Token] = []
    n = len(cleaned)
    i = 0
    line = 1
    line_start = 0
    while i < n:
        ch = cleaned[i]
        if ch == "\n":
            line += 1
            i += 1
            line_start = i
            continue
        if ch.isspace():
            i += 1
            continue
        col = i - line_start
        if ch == '"' and i + 1 < n and cleaned[i + 1] == '"':
            tokens.append(Token("LIT", '""', line, col))
            i += 2
            continue
        if ch == "'" and i + 1 < n and cleaned[i + 1] == "'":
            tokens.append(Token("LIT", "''", line, col))
            i += 2
            continue
        if ch.isdigit():
            j = i
            if cleaned.startswith(("0x", "0X", "0b", "0B", "0o", "0O"), j):
                j += 2
                while j < n and (cleaned[j].isalnum() or cleaned[j] == "_"):
                    j += 1
            else:
                while j < n and (cleaned[j].isdigit() or cleaned[j] == "_"):
                    j += 1
            if j < n and cleaned[j] == "#":
                k = j + 1
                while k < n and cleaned[k].isdigit():
                    k += 1
                if k > j + 1:
                    j = k
            tokens.append(Token("LIT", cleaned[i:j], line, col))
            i = j
            continue
        if _is_ident_start(ch):
            # Keep single `_` as OP wildcard if standalone; identifiers start with alpha or `_x`.
            j = i + 1
            while j < n and _is_ident_cont(cleaned[j]):
                j += 1
            word = cleaned[i:j]
            if word == "_":
                tokens.append(Token("OP", "_", line, col))
            else:
                norm = UNICODE_OP_NORM.get(word, word)
                kind = "OP" if norm != word else "IDENT"
                tokens.append(Token(kind, norm, line, col))
            i = j
            continue
        if ch in UNICODE_OP_NORM:
            tokens.append(Token("OP", UNICODE_OP_NORM[ch], line, col))
            i += 1
            continue
        matched = None
        for op in MULTI_OPS:
            if cleaned.startswith(op, i):
                matched = op
                break
        if matched is not None:
            tokens.append(Token("OP", matched, line, col))
            i += len(matched)
            continue
        tokens.append(Token("OP", ch, line, col))
        i += 1
    return tokens


def _find_decl_line_prefix_ok(tokens: list[Token], idx: int) -> bool:
    """Return True if `private` at `idx` starts a top-level declaration on its line."""
    line = tokens[idx].line
    j = idx - 1
    while j >= 0 and tokens[j].line == line:
        v = tokens[j].val
        if v not in ("noncomputable", "protected", "scoped", "local", "@", "[", "]", ","):
            # Allow attributes like `@[simp] private theorem ...` on same line.
            if v in ("]",):
                return True
            # Walk back over `@[...]` on same line if present.
            in_attr = False
            k = idx - 1
            ok = True
            depth = 0
            while k >= 0 and tokens[k].line == line:
                kv = tokens[k].val
                if kv == "]":
                    depth += 1
                elif kv == "[":
                    depth -= 1
                elif kv == "@" and depth == 0:
                    in_attr = True
                elif depth == 0 and kv not in ("noncomputable", "protected", "scoped", "local"):
                    if not in_attr:
                        ok = False
                        break
                    in_attr = False
                k -= 1
            return ok
        j -= 1
    return True


def _extract_raw_decls(tokens: list[Token]) -> list[tuple[int, str, list[Token], list[Token]]]:
    """Extract `(line, name, binder_tokens, type_tokens)` for each `private theorem`/`lemma`."""
    decls: list[tuple[int, str, list[Token], list[Token]]] = []
    n = len(tokens)
    stack: list[str] = []
    i = 0
    while i < n:
        tok = tokens[i]
        if (
            not stack
            and tok.kind == "IDENT"
            and tok.val == "private"
            and i + 2 < n
            and tokens[i + 1].kind == "IDENT"
            and tokens[i + 1].val in ("theorem", "lemma")
            and tokens[i + 2].kind == "IDENT"
            and _find_decl_line_prefix_ok(tokens, i)
        ):
            decl_line = tok.line
            decl_col = tok.col
            j = i + 2
            name_parts = [tokens[j].val]
            j += 1
            while j + 1 < n and tokens[j].val == "." and tokens[j + 1].kind == "IDENT":
                name_parts.append(tokens[j + 1].val)
                j += 2
            decl_name = ".".join(name_parts)
            # Skip optional `.{u, v}` universe parameters.
            if j < n and tokens[j].val == ".{":
                u_depth = 1
                j += 1
                while j < n and u_depth > 0:
                    if tokens[j].val in OPEN_DELIMS:
                        u_depth += 1
                    elif tokens[j].val in CLOSE_DELIMS:
                        u_depth -= 1
                    j += 1
            # Scan binders up to top-level `:`.
            b_start = j
            b_stack: list[str] = []
            colon_idx = -1
            while j < n:
                t = tokens[j]
                if not b_stack:
                    if t.val == ":":
                        colon_idx = j
                        break
                    if t.val in (":=", "where"):
                        break
                    if t.kind == "IDENT" and t.val in DECL_STOP_WORDS and t.line > decl_line:
                        break
                if t.val in OPEN_DELIMS:
                    b_stack.append(CLOSE_FOR[t.val])
                elif t.val in CLOSE_DELIMS and b_stack and t.val == b_stack[-1]:
                    b_stack.pop()
                j += 1
            if colon_idx != -1:
                binder_toks = tokens[b_start:colon_idx]
                t_start = colon_idx + 1
                j = t_start
                t_stack: list[str] = []
                while j < n:
                    t = tokens[j]
                    if not t_stack:
                        if t.val in (":=", "where"):
                            break
                        if t.val == "|" and t.line > decl_line and t.col <= decl_col + 4:
                            break
                        if t.kind == "IDENT" and t.val in DECL_STOP_WORDS and t.line > decl_line:
                            if t.col <= decl_col:
                                break
                    if t.val in OPEN_DELIMS:
                        t_stack.append(CLOSE_FOR[t.val])
                    elif t.val in CLOSE_DELIMS and t_stack and t.val == t_stack[-1]:
                        t_stack.pop()
                    j += 1
                type_toks = tokens[t_start:j]
                if type_toks:
                    decls.append((decl_line, decl_name, binder_toks, type_toks))
                i = j
                continue
        if tok.val in OPEN_DELIMS:
            stack.append(CLOSE_FOR[tok.val])
        elif tok.val in CLOSE_DELIMS and stack and tok.val == stack[-1]:
            stack.pop()
        i += 1
    return decls


def _strip_outer_parens(tokens: list[Token]) -> list[Token]:
    """Strip matching outer `(` `)` if they span the entire token slice."""
    cur = tokens
    while len(cur) >= 2 and cur[0].val == "(" and cur[-1].val == ")":
        depth = 0
        wraps_all = True
        for k, tok in enumerate(cur):
            if tok.val in OPEN_DELIMS:
                depth += 1
            elif tok.val in CLOSE_DELIMS:
                depth -= 1
                if depth == 0 and k != len(cur) - 1:
                    wraps_all = False
                    break
        if wraps_all:
            cur = cur[1:-1]
        else:
            break
    return cur


def _split_delim_groups(tokens: list[Token]) -> list[list[Token]]:
    """Split adjacent binder groups `(a : T) {b : U} [C]` into individual groups."""
    groups: list[list[Token]] = []
    n = len(tokens)
    i = 0
    while i < n:
        tok = tokens[i]
        if tok.val not in BINDER_OPENS:
            return []
        close = CLOSE_FOR[tok.val]
        stack = [close]
        j = i + 1
        while j < n and stack:
            t = tokens[j]
            if t.val in OPEN_DELIMS:
                stack.append(CLOSE_FOR[t.val])
            elif t.val in CLOSE_DELIMS and t.val == stack[-1]:
                stack.pop()
            j += 1
        if stack:
            return []
        groups.append(tokens[i:j])
        i = j
    return groups


def _check_pure_and_subst(
    tokens: list[Token],
    env: dict[str, str],
    local_counter: list[int],
    used_placeholders: set[str],
) -> tuple[bool, list[str]]:
    """Alpha-rename bound vars (tracking placeholder uses) and check constant purity."""
    tokens = _strip_outer_parens(tokens)
    if not tokens:
        return False, []
    out: list[str] = []
    n = len(tokens)
    i = 0
    while i < n:
        tok = tokens[i]
        prev_dot = i > 0 and tokens[i - 1].val == "."
        next_dot = i + 1 < n and tokens[i + 1].val == "."

        # Handle nested quantifiers / lambdas: `forall x y, body`, `exists x, body`, `fun x => body`
        if tok.val in ("forall", "exists", "fun") and not prev_dot:
            sep = "=>" if tok.val == "fun" else ","
            depth = 0
            sep_idx = -1
            for k in range(i + 1, n):
                tv = tokens[k].val
                if tv in OPEN_DELIMS:
                    depth += 1
                elif tv in CLOSE_DELIMS and depth > 0:
                    depth -= 1
                elif depth == 0 and tv == sep:
                    sep_idx = k
                    break
            if sep_idx != -1:
                b_toks = tokens[i + 1:sep_idx]
                inner_env = dict(env)
                b_strs: list[str] = []
                # Parse binder items: either `(x : T)`/`{x : T}` groups or bare idents `x y`.
                if b_toks and b_toks[0].val in BINDER_OPENS:
                    groups = _split_delim_groups(b_toks)
                    if not groups:
                        return False, []
                    for grp in groups:
                        open_v, inner = grp[0].val, grp[1:-1]
                        if open_v == "[" and not any(t.val == ":" for t in inner):
                            ok_ty, ty_s = _check_pure_and_subst(
                                inner, inner_env, local_counter, used_placeholders
                            )
                            if not ok_ty:
                                return False, []
                            b_strs.append(f"[{' '.join(ty_s)}]")
                            continue
                        colon_pos = _find_depth0(inner, ":")
                        if colon_pos == -1:
                            return False, []
                        names_t = inner[:colon_pos]
                        ty_t = inner[colon_pos + 1:]
                        ok_ty, ty_s = _check_pure_and_subst(
                            ty_t, inner_env, local_counter, used_placeholders
                        )
                        if not ok_ty or not all(x.kind == "IDENT" for x in names_t):
                            return False, []
                        ty_str = _format_tokens(ty_s)
                        for x in names_t:
                            lid = f"__L{local_counter[0]}__"
                            local_counter[0] += 1
                            inner_env[x.val] = lid
                            b_strs.append(f"({lid} : {ty_str})")
                else:
                    # Bare `∀ x y, ...` or typed single `∀ x : T, ...`
                    colon_pos = _find_depth0(b_toks, ":")
                    if colon_pos != -1:
                        names_t = b_toks[:colon_pos]
                        ty_t = b_toks[colon_pos + 1:]
                        ok_ty, ty_s = _check_pure_and_subst(
                            ty_t, inner_env, local_counter, used_placeholders
                        )
                        if not ok_ty or not all(x.kind == "IDENT" for x in names_t):
                            return False, []
                        ty_str = _format_tokens(ty_s)
                        for x in names_t:
                            lid = f"__L{local_counter[0]}__"
                            local_counter[0] += 1
                            inner_env[x.val] = lid
                            b_strs.append(f"({lid} : {ty_str})")
                    else:
                        if not b_toks or not all(x.kind == "IDENT" for x in b_toks):
                            return False, []
                        for x in b_toks:
                            lid = f"__L{local_counter[0]}__"
                            local_counter[0] += 1
                            inner_env[x.val] = lid
                            b_strs.append(lid)
                ok_body, body_s = _check_pure_and_subst(
                    tokens[sep_idx + 1:], inner_env, local_counter, used_placeholders
                )
                if not ok_body:
                    return False, []
                out.append(tok.val)
                out.extend(b_strs)
                out.append(sep)
                out.extend(body_s)
                break

        if tok.val == "let" and not prev_dot:
            depth = 0
            assign_idx = -1
            semi_or_in = -1
            for k in range(i + 1, n):
                tv = tokens[k].val
                if tv in OPEN_DELIMS:
                    depth += 1
                elif tv in CLOSE_DELIMS and depth > 0:
                    depth -= 1
                elif depth == 0:
                    if tv == ":=" and assign_idx == -1:
                        assign_idx = k
                    elif tv in (";", "in") and assign_idx != -1:
                        semi_or_in = k
                        break
            if assign_idx != -1 and semi_or_in != -1 and i + 1 < assign_idx:
                var_tok = tokens[i + 1]
                if var_tok.kind == "IDENT":
                    val_toks = tokens[assign_idx + 1:semi_or_in]
                    ok_val, val_s = _check_pure_and_subst(
                        val_toks, env, local_counter, used_placeholders
                    )
                    if not ok_val:
                        return False, []
                    inner_env = dict(env)
                    lid = f"__L{local_counter[0]}__"
                    local_counter[0] += 1
                    inner_env[var_tok.val] = lid
                    ok_rest, rest_s = _check_pure_and_subst(
                        tokens[semi_or_in + 1:], inner_env, local_counter, used_placeholders
                    )
                    if not ok_rest:
                        return False, []
                    out.extend([
                        "let", lid, ":=", _format_tokens(val_s),
                        ";", _format_tokens(rest_s),
                    ])
                    break

        if tok.kind == "IDENT":
            if prev_dot:
                # Field or qualified member (e.g. `x.toNat` or `BitVec.toNat_add`).
                out.append(tok.val)
            elif tok.val in SYNTAX_KEYWORDS:
                out.append(tok.val)
            elif tok.val in env:
                mapped = env[tok.val]
                if mapped.startswith("__B"):
                    used_placeholders.add(mapped)
                out.append(mapped)
            elif next_dot and tok.val in PURE_ROOTS:
                out.append(tok.val)
            elif tok.val in PURE_ROOTS:
                out.append(tok.val)
            elif i > 0 and tokens[i - 1].val == "(" and i + 1 < n and tokens[i + 1].val == ":=":
                # Named argument `(foo := bar)`.
                out.append(tok.val)
            else:
                return False, []
        else:
            out.append(tok.val)
        i += 1
    return True, out


def _find_depth0(tokens: list[Token], target: str) -> int:
    stack: list[str] = []
    for idx, tok in enumerate(tokens):
        if not stack and tok.val == target:
            return idx
        if tok.val in OPEN_DELIMS:
            stack.append(CLOSE_FOR[tok.val])
        elif tok.val in CLOSE_DELIMS and stack and tok.val == stack[-1]:
            stack.pop()
    return -1


def _format_tokens(parts: list[str]) -> str:
    """Format canonical token strings cleanly, collapsing spacing around `.` and delims."""
    if not parts:
        return ""
    res: list[str] = []
    no_space_before = {".", ",", ";", ")", "}", "]", "⦄", "⟩"}
    no_space_after = {".", "(", "{", "[", "#[", ".{", "⦃", "⟨"}
    for idx, p in enumerate(parts):
        if idx > 0:
            prev = parts[idx - 1]
            if p in no_space_before or prev in no_space_after:
                pass
            elif p == "[" and prev.startswith(("__B", "__L", "v")):
                # Preserve `xs[i]` indexing without inserting a space.
                pass
            else:
                res.append(" ")
        res.append(p)
    return "".join(res)


def _peel_arrow_chain(tokens: list[Token]) -> list[list[Token]]:
    """Split top-level `A -> B -> C` into `[A, B, C]`, keeping quantifier tails intact."""
    parts: list[list[Token]] = []
    cur: list[Token] = []
    stack: list[str] = []
    for idx, tok in enumerate(tokens):
        prev_dot = idx > 0 and tokens[idx - 1].val == "."
        if not stack and not prev_dot and tok.val in ("forall", "exists", "fun", "let"):
            cur.extend(tokens[idx:])
            break
        if not stack and tok.val == "->":
            parts.append(cur)
            cur = []
            continue
        cur.append(tok)
        if tok.val in OPEN_DELIMS:
            stack.append(CLOSE_FOR[tok.val])
        elif tok.val in CLOSE_DELIMS and stack and tok.val == stack[-1]:
            stack.pop()
    parts.append(cur)
    return parts


def canonicalize_statement(
    binder_toks: list[Token],
    type_toks: list[Token],
) -> str | None:
    """Validate purity (BitVec/List/Nat/Option) and return alpha-canonicalized statement."""
    groups: list[list[Token]] = []
    if binder_toks:
        groups = _split_delim_groups(binder_toks)
        if not groups:
            return None

    env: dict[str, str] = {}
    used_placeholders: set[str] = set()
    local_counter = [0]
    binder_entries: list[tuple[str | None, str, bool]] = []
    b_idx = 0

    for grp in groups:
        open_v, inner = grp[0].val, grp[1:-1]
        if open_v == "[" and _find_depth0(inner, ":") == -1:
            ok_ty, ty_parts = _check_pure_and_subst(inner, env, local_counter, used_placeholders)
            if not ok_ty:
                return None
            binder_entries.append((None, _format_tokens(ty_parts), True))
            continue
        colon_pos = _find_depth0(inner, ":")
        if colon_pos == -1:
            return None
        names_t = inner[:colon_pos]
        ty_t = inner[colon_pos + 1:]
        if not names_t or not all(x.kind == "IDENT" for x in names_t):
            return None
        ok_ty, ty_parts = _check_pure_and_subst(ty_t, env, local_counter, used_placeholders)
        if not ok_ty:
            return None
        ty_str = _format_tokens(ty_parts)
        for nm in names_t:
            ph = f"__B{b_idx}__"
            b_idx += 1
            env[nm.val] = ph
            binder_entries.append((ph, ty_str, open_v == "["))

    # Also peel top-level leading `forall` inside `type_toks` if present.
    cur_type = _strip_outer_parens(type_toks)
    while cur_type and cur_type[0].val == "forall":
        comma_pos = _find_depth0(cur_type[1:], ",")
        if comma_pos == -1:
            break
        q_toks = cur_type[1:1 + comma_pos]
        next_type = _strip_outer_parens(cur_type[2 + comma_pos:])
        if q_toks and q_toks[0].val in BINDER_OPENS:
            q_groups = _split_delim_groups(q_toks)
            if not q_groups:
                return None
            for grp in q_groups:
                open_v, inner = grp[0].val, grp[1:-1]
                if open_v == "[" and _find_depth0(inner, ":") == -1:
                    ok_ty, ty_parts = _check_pure_and_subst(
                        inner, env, local_counter, used_placeholders
                    )
                    if not ok_ty:
                        return None
                    binder_entries.append((None, _format_tokens(ty_parts), True))
                    continue
                cpos = _find_depth0(inner, ":")
                if cpos == -1:
                    return None
                names_t = inner[:cpos]
                ty_t = inner[cpos + 1:]
                if not names_t or not all(x.kind == "IDENT" for x in names_t):
                    return None
                ok_ty, ty_parts = _check_pure_and_subst(
                    ty_t, env, local_counter, used_placeholders
                )
                if not ok_ty:
                    return None
                ty_str = _format_tokens(ty_parts)
                for nm in names_t:
                    ph = f"__B{b_idx}__"
                    b_idx += 1
                    env[nm.val] = ph
                    binder_entries.append((ph, ty_str, open_v == "["))
        else:
            cpos = _find_depth0(q_toks, ":")
            if cpos == -1:
                if q_toks and all(x.kind == "IDENT" for x in q_toks):
                    break
                return None
            names_t = q_toks[:cpos]
            ty_t = q_toks[cpos + 1:]
            if not names_t or not all(x.kind == "IDENT" for x in names_t):
                return None
            ok_ty, ty_parts = _check_pure_and_subst(ty_t, env, local_counter, used_placeholders)
            if not ok_ty:
                return None
            ty_str = _format_tokens(ty_parts)
            for nm in names_t:
                ph = f"__B{b_idx}__"
                b_idx += 1
                env[nm.val] = ph
                binder_entries.append((ph, ty_str, False))
        cur_type = next_type

    arrow_parts = _peel_arrow_chain(cur_type)
    canon_arrows: list[str] = []
    for part in arrow_parts:
        ok_p, p_toks = _check_pure_and_subst(part, env, local_counter, used_placeholders)
        if not ok_p:
            return None
        canon_arrows.append(_format_tokens(p_toks))

    # Map used top-level binder placeholders sequentially to `v0, v1, ...`, and nested
    # quantifier/lambda placeholders to `l0, l1, ...`.
    final_map: dict[str, str] = {}
    v_idx = 0
    for ph, _, _ in binder_entries:
        if ph is not None and ph in used_placeholders:
            final_map[ph] = f"v{v_idx}"
            v_idx += 1

    # Re-index local quantifier placeholders deterministically.
    l_seen: dict[str, str] = {}

    def finalize_str(s: str) -> str:
        for ph, vn in final_map.items():
            s = s.replace(ph, vn)
        # Also normalize nested `__L...__` in first-appearance order.
        idx = 0
        out_chunks: list[str] = []
        while idx < len(s):
            if s.startswith("__L", idx):
                end = s.find("__", idx + 3)
                if end != -1 and s[idx + 3:end].isdigit():
                    key = s[idx:end + 2]
                    if key not in l_seen:
                        l_seen[key] = f"l{len(l_seen)}"
                    out_chunks.append(l_seen[key])
                    idx = end + 2
                    continue
            out_chunks.append(s[idx])
            idx += 1
        return "".join(out_chunks)

    var_binders: list[str] = []
    hyps: list[str] = []
    for ph, ty_str, is_inst in binder_entries:
        ft = finalize_str(ty_str)
        if is_inst:
            if ph is not None and ph in final_map:
                hyps.append(f"[{final_map[ph]} : {ft}]")
            else:
                hyps.append(f"[{ft}]")
        elif ph is not None and ph in final_map:
            var_binders.append(f"({final_map[ph]} : {ft})")
        else:
            hyps.append(ft)

    final_arrows = [finalize_str(a) for a in canon_arrows]
    hyps.extend(final_arrows[:-1])
    concl = final_arrows[-1]

    head_parts: list[str] = []
    if var_binders:
        head_parts.append("∀ " + " ".join(var_binders) + ",")
    tail_parts = [f"({h})" if " -> " in h else h for h in hyps] + [concl]
    return (" ".join(head_parts + [" -> ".join(tail_parts)])).strip()


def analyze_source(src: str, file_label: str) -> tuple[int, list[LemmaOccurrence]]:
    """Analyze a single Lean source string and return `(raw_count, pure_occurrences)`."""
    cleaned = strip_comments_and_strings(src)
    tokens = tokenize_lean(cleaned)
    raw = _extract_raw_decls(tokens)
    pure_occs: list[LemmaOccurrence] = []
    for decl_line, decl_name, binder_toks, type_toks in raw:
        canon = canonicalize_statement(binder_toks, type_toks)
        if canon is None:
            continue
        h = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]
        pure_occs.append(LemmaOccurrence(
            file=file_label,
            line=decl_line,
            name=decl_name,
            canonical=canon,
            stmt_hash=h,
        ))
    return len(raw), pure_occs


def find_duplicate_clusters(
    root: Path,
    rel_roots: tuple[str, ...] = DEFAULT_ROOTS,
    min_files: int = 3,
) -> dict[str, object]:
    """Scan `.lean` files under `rel_roots` and return duplicate clusters `>= min_files`."""
    files_scanned = 0
    raw_total = 0
    pure_total = 0
    by_hash: dict[str, list[LemmaOccurrence]] = collections.defaultdict(list)
    active_roots: list[str] = []

    for rel in rel_roots:
        rpath = (root / rel).resolve()
        if not rpath.is_dir():
            continue
        active_roots.append(rel)
        for path in sorted(rpath.rglob("*.lean")):
            files_scanned += 1
            rel_file = path.relative_to(root.resolve()).as_posix()
            src = path.read_text(encoding="utf-8")
            raw_cnt, pure_occs = analyze_source(src, rel_file)
            raw_total += raw_cnt
            pure_total += len(pure_occs)
            for occ in pure_occs:
                by_hash[occ.stmt_hash].append(occ)

    clusters: list[DuplicateCluster] = []
    for stmt_hash, occs in by_hash.items():
        distinct_files = {o.file for o in occs}
        if len(distinct_files) >= min_files:
            clusters.append(DuplicateCluster(
                stmt_hash=stmt_hash,
                canonical=occs[0].canonical,
                file_count=len(distinct_files),
                occurrence_count=len(occs),
                occurrences=tuple(sorted(occs, key=lambda o: (o.file, o.line))),
            ))

    clusters.sort(key=lambda c: (-c.file_count, -c.occurrence_count, c.canonical))
    return {
        "active_roots": active_roots,
        "files_scanned": files_scanned,
        "private_theorems_total": raw_total,
        "pure_candidates_total": pure_total,
        "min_files": min_files,
        "cluster_count": len(clusters),
        "clusters": clusters,
    }


def _parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Find duplicate pure BitVec/List/Nat/Option private theorems across proofs."
    )
    p.add_argument("--root", type=Path, default=Path("."), help="Repository root directory")
    p.add_argument(
        "--roots",
        nargs="+",
        default=list(DEFAULT_ROOTS),
        help="Relative directories to scan for .lean files",
    )
    p.add_argument(
        "--min-files", type=int, default=3, help="Minimum distinct files per cluster (default: 3)"
    )
    p.add_argument(
        "--top", type=int, default=10, help="Number of top clusters to print (default: 10)"
    )
    p.add_argument("--json", action="store_true", help="Emit JSON output")
    return p.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    res = find_duplicate_clusters(
        root=args.root,
        rel_roots=tuple(args.roots),
        min_files=args.min_files,
    )
    clusters: list[DuplicateCluster] = res["clusters"]  # type: ignore[assignment]
    if args.json:
        payload = {
            **{k: v for k, v in res.items() if k != "clusters"},
            "clusters": [
                {
                    **dataclasses.asdict(c),
                    "occurrences": [dataclasses.asdict(o) for o in c.occurrences],
                }
                for c in clusters[: args.top]
            ],
        }
        print(json.dumps(payload, indent=2))
        return 0

    print(
        f"dup_private_lemmas: scanned {res['files_scanned']} files across "
        f"{res['active_roots']} | raw={res['private_theorems_total']} | "
        f"pure={res['pure_candidates_total']} | clusters(>={args.min_files} files)="
        f"{res['cluster_count']}"
    )
    for idx, c in enumerate(clusters[: args.top], start=1):
        print(
            f"#{idx} [{c.stmt_hash}] files={c.file_count} "
            f"occs={c.occurrence_count}: {c.canonical}"
        )
        for occ in c.occurrences[:5]:
            print(f"    {occ.file}:{occ.line}: {occ.name}")
        if len(c.occurrences) > 5:
            print(f"    ... (+{len(c.occurrences) - 5} more)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
