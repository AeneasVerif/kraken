#!/usr/bin/env python3
"""Shared pure-Python SMT-LIB 2.6 S-expression tokenizer, parser, and formatter.

Reused across `scripts/sundance/model_checker.py` and `tools/vibebv/smt2_to_bvp1.py`
so both SMT-LIB2 toolchains share one canonical lexical/syntactic implementation.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class StrLit:
    """SMT-LIB2 string literal token."""

    text: str


@dataclass(frozen=True)
class Keyword:
    """SMT-LIB2 `:keyword` token."""

    name: str


@dataclass(frozen=True)
class QuotedSym:
    """SMT-LIB2 quoted `|symbol|` token."""

    name: str


def sym_name(tok: Any, *, error_cls: type[Exception] = ValueError) -> str:
    """Extract raw symbol name from `str` or `QuotedSym`."""
    if isinstance(tok, QuotedSym):
        return tok.name
    if isinstance(tok, str):
        return tok
    raise error_cls(f"expected symbol, got {tok!r}")


def is_sym(tok: Any, expected: str | None = None) -> bool:
    """Return True if `tok` is a symbol (`str` or `QuotedSym`), optionally matching `expected`."""
    if isinstance(tok, (str, QuotedSym)):
        name = tok.name if isinstance(tok, QuotedSym) else tok
        return True if expected is None else name == expected
    return False


def tokenize_smt2(
    src: str,
    *,
    error_cls: type[Exception] = ValueError,
    wrap_quoted_and_keywords: bool = True,
) -> list[Any]:
    """Tokenize SMT-LIB 2.6 source into `(`, `)`, strings, keywords, and symbols."""
    tokens: list[Any] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if ch == ";":
            nl = src.find("\n", i + 1)
            i = n if nl < 0 else nl + 1
            continue
        if ch in "()":
            tokens.append(ch)
            i += 1
            continue
        if ch == '"':
            i += 1
            chars: list[str] = []
            closed = False
            while i < n:
                c = src[i]
                if c == '"':
                    if i + 1 < n and src[i + 1] == '"':
                        chars.append('"')
                        i += 2
                    else:
                        i += 1
                        closed = True
                        break
                else:
                    chars.append(c)
                    i += 1
            if not closed:
                raise error_cls("unterminated string literal")
            tokens.append(StrLit("".join(chars)))
            continue
        if ch == "|":
            end = src.find("|", i + 1)
            if end < 0:
                raise error_cls("unterminated quoted symbol '|...|'")
            sym = src[i + 1 : end]
            if "\\" in sym:
                raise error_cls("backslash disallowed in quoted symbol")
            tokens.append(QuotedSym(sym) if wrap_quoted_and_keywords else sym)
            i = end + 1
            continue
        start = i
        while i < n and src[i] not in " \t\r\n();\"|":
            i += 1
        atom = src[start:i]
        if wrap_quoted_and_keywords and atom.startswith(":"):
            tokens.append(Keyword(atom))
        else:
            tokens.append(atom)
    return tokens


def parse_sexprs(
    src: str,
    *,
    error_cls: type[Exception] = ValueError,
    wrap_quoted_and_keywords: bool = True,
) -> list[Any]:
    """Parse SMT-LIB2 source iteratively into nested S-expression lists."""
    tokens = tokenize_smt2(
        src,
        error_cls=error_cls,
        wrap_quoted_and_keywords=wrap_quoted_and_keywords,
    )
    stack: list[list[Any]] = [[]]
    for tok in tokens:
        if tok == "(":
            stack.append([])
        elif tok == ")":
            if len(stack) == 1:
                raise error_cls("unmatched closing ')'")
            finished = stack.pop()
            stack[-1].append(finished)
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise error_cls("unclosed '(' at EOF")
    return stack[0]


def format_sexpr(expr: Any) -> str:
    """Format a parsed S-expression back into canonical SMT-LIB2 text."""
    if isinstance(expr, list):
        return "(" + " ".join(format_sexpr(x) for x in expr) + ")"
    if isinstance(expr, StrLit):
        return '"' + expr.text.replace('"', '""') + '"'
    if isinstance(expr, QuotedSym):
        return f"|{expr.name}|"
    if isinstance(expr, Keyword):
        return expr.name
    return str(expr)


def split_smt2_commands(
    src: str, *, error_cls: type[Exception] = ValueError
) -> list[str]:
    """Return formatted top-level command S-expressions from an SMT-LIB2 script."""
    return [format_sexpr(cmd) for cmd in parse_sexprs(src, error_cls=error_cls)]
