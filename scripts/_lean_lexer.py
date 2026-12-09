"""Pure Lean 4 lexical stripper (comments, normal/raw/interpolated strings, chars, guillemets)."""

from __future__ import annotations

import re

_STRIP_NORMAL_RE = re.compile(r'--|/-|"|\'|«')
_STRIP_INTERP_CODE_RE = re.compile(r'--|/-|"|\'|«|\{|\}')
_STRIP_COMMENT_RE = re.compile(r'/-|-/')
_STRIP_STR_RE = re.compile(r'\\|"')
_STRIP_INTERP_STR_RE = re.compile(r'\\|"|\{')
_GUILLEMET_SANITIZE_RE = re.compile(r'["\'/{}\-\\]')
_INTERP_PREFIX_TAIL_RE = re.compile(
    r"(?:^|(?<=[^\w'.!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    r"\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f]))"
    r"(?:s|m|f|println)!$"
)


def _scan_lean_lines(src: str) -> tuple[str, list[bool], str | None]:
    """Strip Lean comments, normal/raw/interpolated strings, and char literals; flag doc opens & EOF state."""
    out: list[str] = []
    doc_opens: list[bool] = []
    cur_doc = False
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_interp_str = False
    prev_bang_ident = False
    interp_braces: list[int] = []
    find_nl = src.find
    count_nl = src.count
    search_normal = _STRIP_NORMAL_RE.search
    search_interp_code = _STRIP_INTERP_CODE_RE.search
    search_comment = _STRIP_COMMENT_RE.search
    search_str = _STRIP_STR_RE.search
    search_interp_str = _STRIP_INTERP_STR_RE.search
    search_interp_tail = _INTERP_PREFIX_TAIL_RE.search

    def _record_newlines(nl_cnt: int, *, emit: bool) -> None:
        nonlocal cur_doc
        if nl_cnt <= 0:
            return
        if emit:
            out.append("\n" * nl_cnt)
        if cur_doc:
            doc_opens.append(True)
            if nl_cnt > 1:
                doc_opens.extend([False] * (nl_cnt - 1))
            cur_doc = False
        else:
            doc_opens.extend([False] * nl_cnt)

    while i < n:
        if depth > 0:
            m = search_comment(src, i)
            pos = m.start() if m else n
            _record_newlines(count_nl("\n", i, pos), emit=True)
            if m is None:
                break
            depth += 1 if src[pos] == "/" else -1
            i = pos + 2
            continue

        if in_str or in_interp_str:
            m = (search_str if in_str else search_interp_str)(src, i)
            pos = m.start() if m else n
            _record_newlines(count_nl("\n", i, pos), emit=True)
            if m is None:
                break
            ch_s = src[pos]
            if ch_s == "\\":
                if pos + 1 < n:
                    if src[pos + 1] == "\n":
                        _record_newlines(1, emit=True)
                    i = pos + 2
                else:
                    i = pos + 1
            elif ch_s == '"':
                in_str = in_interp_str = False
                prev_bang_ident = False
                i = pos + 1
            else:
                out.append(" {")
                interp_braces.append(1)
                in_interp_str = False
                prev_bang_ident = False
                i = pos + 1
            continue

        m = (search_interp_code if interp_braces else search_normal)(src, i)
        if m is None:
            out.append(src[i:])
            _record_newlines(count_nl("\n", i, n), emit=False)
            break

        pos = m.start()
        ch = src[pos]
        if ch == '"':
            h = pos
            while h > i and src[h - 1] == "#":
                h -= 1
            if (
                h > i
                and src[h - 1] == "r"
                and (h - 1 == 0 or not (src[h - 2].isalnum() or src[h - 2] in "_'!?"))
            ):
                r_start = h - 1
                if r_start > i:
                    out.append(src[i:r_start])
                    _record_newlines(count_nl("\n", i, r_start), emit=False)
                out.append('""')
                prev_bang_ident = False
                n_hashes = pos - h
                close_delim = '"' + ("#" * n_hashes)
                end_pos = find_nl(close_delim, pos + 1)
                if end_pos == -1:
                    _record_newlines(count_nl("\n", pos + 1, n), emit=True)
                    in_str = True
                    break
                _record_newlines(count_nl("\n", pos + 1, end_pos), emit=True)
                i = end_pos + 1 + n_hashes
                continue

        if pos > i:
            chunk = src[i:pos]
            out.append(chunk)
            _record_newlines(count_nl("\n", i, pos), emit=False)
            end_ws = pos
            while end_ws > i and src[end_ws - 1].isspace():
                end_ws -= 1
            if end_ws > i:
                lo = max(0, end_ws - 10)
                prev_bang_ident = bool(search_interp_tail(src[lo:end_ws]))

        if ch == "-":
            nl = find_nl("\n", pos + 2)
            if nl == -1:
                break
            i = nl
        elif ch == "/":
            if not interp_braces and pos + 2 < n and src[pos + 2] in ("!", "-"):
                cur_doc = True
            depth = 1
            i = pos + 2
        elif ch == '"':
            if prev_bang_ident:
                in_interp_str = True
            else:
                in_str = True
            prev_bang_ident = False
            out.append('""')
            i = pos + 1
        elif ch == "«":
            prev_bang_ident = False
            end_g = find_nl("»", pos + 1)
            if end_g == -1:
                out.append("«")
                i = pos + 1
            else:
                inner = src[pos + 1 : end_g]
                _record_newlines(count_nl("\n", pos + 1, end_g), emit=False)
                out.append("«" + _GUILLEMET_SANITIZE_RE.sub("_", inner) + "»")
                i = end_g + 1
        elif ch == "{":
            prev_bang_ident = False
            interp_braces[-1] += 1
            out.append("{")
            i = pos + 1
        elif ch == "}":
            prev_bang_ident = False
            interp_braces[-1] -= 1
            if interp_braces[-1] == 0:
                interp_braces.pop()
                out.append('} ""')
                in_interp_str = True
            else:
                out.append("}")
            i = pos + 1
        else:
            if pos == 0 or not (src[pos - 1].isalnum() or src[pos - 1] in "_'"):
                if pos + 3 < n and src[pos + 1] == "\\" and src[pos + 2] != "\n":
                    j = pos + 3
                    while j < n and src[j] != "\n" and src[j] != "'" and j - pos < 12:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append("''")
                        prev_bang_ident = False
                        i = j + 1
                        continue
                elif (
                    pos + 2 < n
                    and src[pos + 1] not in ("\\", "\n", "'")
                    and src[pos + 2] == "'"
                ):
                    out.append("''")
                    prev_bang_ident = False
                    i = pos + 3
                    continue
            prev_bang_ident = False
            out.append("'")
            i = pos + 1

    doc_opens.append(cur_doc)
    if depth > 0:
        unclosed_err: str | None = "unterminated block comment at EOF"
    elif in_interp_str:
        unclosed_err = "unterminated interpolated string at EOF"
    elif interp_braces:
        unclosed_err = "unterminated string interpolation hole at EOF"
    elif in_str:
        unclosed_err = "unterminated string literal at EOF"
    else:
        unclosed_err = None
    return "".join(out), doc_opens, unclosed_err


def _strip_lean_lines(src: str) -> tuple[str, list[bool]]:
    """Strip Lean comments, normal/raw/interpolated strings, and char literals; flag doc opens."""
    cleaned, doc_opens, _ = _scan_lean_lines(src)
    return cleaned, doc_opens


def strip_lean_code_checked(src: str) -> tuple[str, str | None]:
    """Strip Lean comments/strings/chars and also return any unclosed EOF lexer error."""
    cleaned, _, unclosed_err = _scan_lean_lines(src)
    return cleaned, unclosed_err


def strip_lean_code(src: str) -> str:
    """Strip Lean comments, strings, and char literals, preserving line numbers."""
    cleaned, _, _ = _scan_lean_lines(src)
    return cleaned
