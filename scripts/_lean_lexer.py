"""Pure Lean 4 lexical stripper (comments, normal/raw/interpolated strings, chars, guillemets)."""

from __future__ import annotations

import re

_STRIP_NORMAL_RE = re.compile(r'--|/-|"|\'|«')
_STRIP_INTERP_CODE_RE = re.compile(r'--|/-|"|\'|«|\{|\}')
_STRIP_COMMENT_RE = re.compile(r'/-|-/')
_STRIP_STR_RE = re.compile(r'\\|"')
_STRIP_INTERP_STR_RE = re.compile(r'\\|"|\{')
_GUILLEMET_SANITIZE_RE = re.compile(r'["\'/{}\-\\]')
_IDENT_BOUNDARY_S = (
    r"(?:^|(?<=[^\w'.!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    r"\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f]))"
)
_INTERP_PREFIX_TAIL_RE = re.compile(
    _IDENT_BOUNDARY_S
    + r"(?:(?:s|m|f|println|v|reportIssue|reportDbgIssue|reportEMatchIssue)!"
    + r"|dbg_trace|throwError"
    + r"|(?:Macro\.trace|trace_goal|trace)\[(?:[^\[\]\"()\n]|«[^»\n]+»)+\])$"
)
_ONE_ARG_INTERP_MACROS = frozenset(
    {"throwErrorAt", "throwNamedError", "logNamedError", "logNamedWarning"}
)
_TWO_ARG_INTERP_MACROS = frozenset(
    {"throwNamedErrorAt", "logNamedErrorAt", "logNamedWarningAt"}
)
_INTERP_ARG_TOK_RE = re.compile(
    r"«[^»\n]+»|:=|=>|<\||`\(|[()\[\]{};,|$]|(?:``|`)?[^\s()\[\]{};,|$«»`]+"
)
_EXTERN_ATTR_TAIL_RE = re.compile(
    r'@\[[^\]"]*\bextern(?:\s+(?:c|inline|\d+|[A-Za-z_]\w*))*$'
)

_CONFIG_KW_RE = re.compile(r"\(\s*«?config»?\s*:=")
_DECIDE_IDENT_BOUNDARY_L = (
    r"(?<![.\w'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    r"\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f])"
)
_DECIDE_IDENT_BOUNDARY_R = (
    r"(?![\w'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    r"\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f])"
)
_DECIDE_WORD_RE = re.compile(
    rf"«[^»\n]*»|{_DECIDE_IDENT_BOUNDARY_L}decide{_DECIDE_IDENT_BOUNDARY_R}"
)
_OPT_FLAG_RE = re.compile(
    r"[+-](?:«[^»\n]+»|[^\W\d][\w'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]*)"
)
_OPT_VAL_HEAD_RE = re.compile(
    r"\s*(«[^»\n]+»|[^\W\d][\w'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]*)\s*:="
)


class _SpanMatch:
    """Minimal `re.Match`-compatible span for balanced `decide` option scanning."""

    __slots__ = ("_text", "_start", "_end")

    def __init__(self, text: str, start: int, end: int) -> None:
        self._text = text
        self._start = start
        self._end = end

    def start(self) -> int:
        return self._start

    def end(self) -> int:
        return self._end

    def group(self, idx: int = 0) -> str:
        if idx != 0:
            raise IndexError(idx)
        return self._text[self._start : self._end]


def _find_matching_rparen(text: str, lparen: int, cache: dict[int, int]) -> int | None:
    """Return index just after the `)` matching `text[lparen]`, skipping `«...»`, in O(N)."""
    cached = cache.get(lparen)
    if cached is not None:
        return cached if cached >= 0 else None
    n = len(text)
    stk = [lparen]
    k = lparen + 1
    while k < n and stk:
        ch = text[k]
        if ch == "(":
            stk.append(k)
        elif ch == ")":
            open_p = stk.pop()
            cache[open_p] = k + 1
            if not stk:
                return k + 1
        elif ch == "«":
            eg = text.find("»", k + 1)
            if eg == -1:
                break
            k = eg
        k += 1
    for open_p in stk:
        cache[open_p] = -1
    return None


def iter_decide_config_matches(text: str):
    """Yield `_SpanMatch` spans for `decide ... (config := ...)` with arbitrary paren depth."""
    if "decide" not in text or not _CONFIG_KW_RE.search(text):
        return
    n = len(text)
    paren_cache: dict[int, int] = {}
    for m in _DECIDE_WORD_RE.finditer(text):
        if m.group(0) != "decide":
            continue
        j = m.end()
        while j < n:
            while j < n and text[j].isspace():
                j += 1
            if j >= n:
                break
            ch = text[j]
            if ch in "+-":
                mf = _OPT_FLAG_RE.match(text, j)
                if mf is None:
                    break
                j = mf.end()
            elif ch == "(":
                mh = _OPT_VAL_HEAD_RE.match(text, j + 1)
                if mh is None:
                    break
                if mh.group(1) in ("config", "«config»"):
                    yield _SpanMatch(text, m.start(), mh.end())
                    break
                end_p = _find_matching_rparen(text, j, paren_cache)
                if end_p is None:
                    break
                j = end_p
            else:
                break


class BannedTokenScanner:
    """Combines a compiled token regex with O(N) balanced-paren `decide` config scanning."""

    def __init__(self, regex: re.Pattern[str]) -> None:
        self._re = regex
        self.pattern = f"{regex.pattern}|<decide-opt-cfg:v1>"

    def search(self, text: str) -> re.Match[str] | _SpanMatch | None:
        m = self._re.search(text)
        if "decide" not in text:
            return m
        dm = next(iter_decide_config_matches(text), None)
        if m is None:
            return dm
        if dm is None:
            return m
        return m if m.start() <= dm.start() else dm

    def finditer(self, text: str):
        if "decide" not in text:
            return self._re.finditer(text)
        dec_hits = list(iter_decide_config_matches(text))
        if not dec_hits:
            return self._re.finditer(text)
        all_hits: list[re.Match[str] | _SpanMatch] = [*self._re.finditer(text), *dec_hits]
        all_hits.sort(key=lambda hit: hit.start())
        return iter(all_hits)


def _update_interp_pending(
    src: str,
    start: int,
    end: int,
    pending: int,
    arg_depth: int,
    ready: bool,
    after_ident_apos: bool = False,
) -> tuple[int, int, bool]:
    """Track immediate and 1/2-arg built-in `interpolatedStr` prefixes across code chunks."""
    end_ws = end
    while end_ws > start and src[end_ws - 1].isspace():
        end_ws -= 1
    if end_ws == start:
        return pending, arg_depth, ready

    chunk = src[start:end]
    if pending == 0 and arg_depth == 0 and "Error" not in chunk and "Warning" not in chunk:
        lo = max(0, end_ws - 120)
        return 0, 0, bool(_INTERP_PREFIX_TAIL_RE.search(src[lo:end_ws]))

    last_end = 0
    just_finished_arg = False
    for m in _INTERP_ARG_TOK_RE.finditer(chunk):
        tok = m.group(0)
        had_no_ws = m.start() == last_end
        last_end = m.end()
        if m.start() == 0 and after_ident_apos:
            tok = "'" + tok
        if arg_depth > 0:
            just_finished_arg = False
            if tok in ("(", "[", "{", "`("):
                arg_depth += 1
            elif tok in (")", "]", "}"):
                arg_depth -= 1
                if arg_depth == 0:
                    pending = max(0, pending - 1)
                    ready = pending == 0
                    just_finished_arg = True
        elif pending > 0:
            just_finished_arg = False
            if tok in ("(", "[", "{", "`("):
                arg_depth = 1
                ready = False
            elif tok in (";", ",", ":=", "=>", "|", "<|", "$"):
                pending = 0
                ready = False
            else:
                pending -= 1
                ready = pending == 0
                just_finished_arg = True
        else:
            if just_finished_arg and had_no_ws and tok in ("[", "("):
                arg_depth = 1
                pending = 1
                ready = False
                just_finished_arg = False
                continue
            just_finished_arg = False
            if tok in _ONE_ARG_INTERP_MACROS:
                pending = 1
                ready = False
            elif tok in _TWO_ARG_INTERP_MACROS:
                pending = 2
                ready = False
            else:
                ready = False
    if arg_depth == 0 and pending == 0 and not ready:
        lo = max(0, end_ws - 120)
        ready = bool(_INTERP_PREFIX_TAIL_RE.search(src[lo:end_ws]))
    return pending, arg_depth, ready


def _find_matching_rcomment(src: str, open_pos: int, cache: dict[int, int]) -> int | None:
    """Return index just after `-/` closing `src[open_pos:open_pos+2]`, or None if unclosed."""
    cached = cache.get(open_pos)
    if cached is not None:
        return cached if cached >= 0 else None
    stk = [open_pos]
    j = open_pos + 2
    search_comment = _STRIP_COMMENT_RE.search
    while stk:
        m = search_comment(src, j)
        if m is None:
            break
        p = m.start()
        if src[p] == "/":
            stk.append(p)
        else:
            op = stk.pop()
            cache[op] = p + 2
            if not stk:
                return p + 2
        j = p + 2
    for op in stk:
        cache[op] = -1
    return None


def _try_spec_interp_str(
    src: str, qpos: int, comment_cache: dict[int, int]
) -> tuple[list[str], int, int] | None:
    """Speculatively scan `"..."` as `interpolatedStr` if all `{...}` close before `"`."""
    n = len(src)
    j = qpos + 1
    segs = ['""']
    nl_total = 0
    count_nl = src.count
    find_nl = src.find
    search_interp_str = _STRIP_INTERP_STR_RE.search
    search_interp_code = _STRIP_INTERP_CODE_RE.search
    while j < n:
        m = search_interp_str(src, j)
        if m is None:
            return None
        p = m.start()
        nl = count_nl("\n", j, p)
        if nl:
            segs.append("\n" * nl)
            nl_total += nl
        ch_s = src[p]
        if ch_s == "\\":
            if p + 1 < n:
                if src[p + 1] == "\n":
                    segs.append("\n")
                    nl_total += 1
                j = p + 2
            else:
                return None
        elif ch_s == '"':
            return segs, nl_total, p + 1
        else:
            segs.append(" {")
            j = p + 1
            b = 1
            while j < n and b > 0:
                mk = search_interp_code(src, j)
                if mk is None:
                    return None
                pk = mk.start()
                if pk > j:
                    ck = src[j:pk]
                    segs.append(ck)
                    nl_total += ck.count("\n")
                chk = src[pk]
                if chk == "-":
                    nl_p = find_nl("\n", pk + 2)
                    if nl_p == -1:
                        return None
                    j = nl_p
                elif chk == "/":
                    end_c = _find_matching_rcomment(src, pk, comment_cache)
                    if end_c is None:
                        return None
                    nl_c = count_nl("\n", pk + 2, end_c)
                    if nl_c:
                        segs.append("\n" * nl_c)
                        nl_total += nl_c
                    j = end_c
                elif chk == '"':
                    return None
                elif chk == "«":
                    eg = find_nl("»", pk + 1)
                    if eg == -1:
                        return None
                    inner = src[pk + 1 : eg]
                    nl_total += inner.count("\n")
                    segs.append("«" + _GUILLEMET_SANITIZE_RE.sub("_", inner) + "»")
                    j = eg + 1
                elif chk == "{":
                    b += 1
                    segs.append("{")
                    j = pk + 1
                elif chk == "}":
                    b -= 1
                    segs.append('} ""' if b == 0 else "}")
                    j = pk + 1
                else:
                    if pk == 0 or not (src[pk - 1].isalnum() or src[pk - 1] in "_'"):
                        if pk + 3 < n and src[pk + 1] == "\\" and src[pk + 2] != "\n":
                            k = pk + 3
                            while k < n and src[k] != "\n" and src[k] != "'" and k - pk < 12:
                                k += 1
                            if k < n and src[k] == "'":
                                segs.append("''")
                                j = k + 1
                                continue
                        elif (
                            pk + 2 < n
                            and src[pk + 1] not in ("\\", "\n", "'")
                            and src[pk + 2] == "'"
                        ):
                            segs.append("''")
                            j = pk + 3
                            continue
                    segs.append("'")
                    j = pk + 1
            if b != 0:
                return None
    return None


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
    interp_ready = False
    pending_args = 0
    arg_depth = 0
    after_ident_apos = False
    interp_braces: list[int] = []
    comment_cache: dict[int, int] = {}
    find_nl = src.find
    count_nl = src.count
    search_normal = _STRIP_NORMAL_RE.search
    search_interp_code = _STRIP_INTERP_CODE_RE.search
    search_comment = _STRIP_COMMENT_RE.search
    search_str = _STRIP_STR_RE.search
    search_interp_str = _STRIP_INTERP_STR_RE.search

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
                interp_ready = False
                after_ident_apos = False
                i = pos + 1
            else:
                out.append(" {")
                interp_braces.append(1)
                in_interp_str = False
                interp_ready = False
                after_ident_apos = False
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
                    pre = src[i:r_start]
                    out.append(pre)
                    _record_newlines(count_nl("\n", i, r_start), emit=False)
                    pending_args, arg_depth, interp_ready = _update_interp_pending(
                        src, i, r_start, pending_args, arg_depth, interp_ready, after_ident_apos
                    )
                after_ident_apos = False
                out.append('""')
                if arg_depth == 0 and pending_args > 0:
                    pending_args -= 1
                    interp_ready = pending_args == 0
                else:
                    interp_ready = False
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
            pending_args, arg_depth, interp_ready = _update_interp_pending(
                src, i, pos, pending_args, arg_depth, interp_ready, after_ident_apos
            )
            after_ident_apos = False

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
            if interp_ready and arg_depth == 0:
                in_interp_str = True
                interp_ready = False
                pending_args = 0
                out.append('""')
                i = pos + 1
            else:
                if arg_depth == 0 and pending_args > 0:
                    pending_args -= 1
                interp_ready = False
                tail_txt = "".join(out[-8:])[-200:].rstrip() if out else ""
                in_extern_attr = "@" in tail_txt and bool(_EXTERN_ATTR_TAIL_RE.search(tail_txt))
                spec = None if in_extern_attr else _try_spec_interp_str(src, pos, comment_cache)
                if spec is not None:
                    segs, nl_cnt, next_i = spec
                    out.extend(segs)
                    _record_newlines(nl_cnt, emit=False)
                    i = next_i
                else:
                    in_str = True
                    out.append('""')
                    i = pos + 1
        elif ch == "«":
            dot_cont = pos > 0 and src[pos - 1] == "."
            after_ident_apos = False
            if arg_depth == 0 and pending_args > 0:
                pending_args -= 1
                interp_ready = pending_args == 0
            elif not (arg_depth == 0 and dot_cont and interp_ready):
                interp_ready = False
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
            interp_ready = False
            after_ident_apos = False
            if pending_args > 0 or arg_depth > 0:
                arg_depth += 1
            interp_braces[-1] += 1
            out.append("{")
            i = pos + 1
        elif ch == "}":
            interp_ready = False
            after_ident_apos = False
            if arg_depth > 0:
                arg_depth -= 1
                if arg_depth == 0:
                    pending_args = max(0, pending_args - 1)
            interp_braces[-1] -= 1
            if interp_braces[-1] == 0:
                interp_braces.pop()
                pending_args = 0
                arg_depth = 0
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
                        after_ident_apos = False
                        if arg_depth == 0 and pending_args > 0:
                            pending_args -= 1
                            interp_ready = pending_args == 0
                        else:
                            interp_ready = False
                        i = j + 1
                        continue
                elif (
                    pos + 2 < n
                    and src[pos + 1] not in ("\\", "\n", "'")
                    and src[pos + 2] == "'"
                ):
                    out.append("''")
                    after_ident_apos = False
                    if arg_depth == 0 and pending_args > 0:
                        pending_args -= 1
                        interp_ready = pending_args == 0
                    else:
                        interp_ready = False
                    i = pos + 3
                    continue
            interp_ready = False
            after_ident_apos = pos > 0 and (
                src[pos - 1].isalnum() or src[pos - 1] in "_'"
            )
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
