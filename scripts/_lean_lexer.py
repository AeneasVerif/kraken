"""Pure Lean 4 lexical stripper, header import parser, and single-file source hygiene auditor."""

from __future__ import annotations

import re
from bisect import bisect_right
from collections.abc import Iterable, Mapping
from collections.abc import Set as AbstractSet
from dataclasses import dataclass

_STRIP_NORMAL_RE = re.compile(r'--|/-|"|\'|«')
_STRIP_INTERP_CODE_RE = re.compile(r'--|/-|"|\'|«|\{|\}')
_STRIP_COMMENT_RE = re.compile(r'/-|-/')
_STRIP_STR_RE = re.compile(r'\\|"')
_STRIP_INTERP_STR_RE = re.compile(r'\\|"|\{')
_GUILLEMET_SANITIZE_RE = re.compile(r'["\'/{}\-\\\[\]]')
_LEAN_ID_FIRST_ASCII = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_")
_LEAN_ID_REST_ASCII = frozenset(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'!?"
)


def _is_lean_letter_like(cp: int) -> bool:
    return (
        (0x03B1 <= cp <= 0x03C9 and cp != 0x03BB)
        or (0x0391 <= cp <= 0x03A9 and cp != 0x03A0 and cp != 0x03A3)
        or (0x03CA <= cp <= 0x03FB)
        or (0x1F00 <= cp <= 0x1FFE)
        or (0x2100 <= cp <= 0x214F)
        or (0x1D49C <= cp <= 0x1D59F)
        or (0x00C0 <= cp <= 0x00FF and cp != 0x00D7 and cp != 0x00F7)
        or (0x0100 <= cp <= 0x017F)
    )


def _is_lean_subscript_alnum(cp: int) -> bool:
    return (
        (0x2080 <= cp <= 0x2089)
        or (0x2090 <= cp <= 0x209C)
        or (0x1D62 <= cp <= 0x1D6A)
        or cp == 0x2C7C
    )


def _is_lean_id_first(ch: str) -> bool:
    cp = ord(ch)
    if cp < 128:
        return ch in _LEAN_ID_FIRST_ASCII
    return _is_lean_letter_like(cp)


def _is_lean_id_rest(ch: str) -> bool:
    cp = ord(ch)
    if cp < 128:
        return ch in _LEAN_ID_REST_ASCII
    return _is_lean_letter_like(cp) or _is_lean_subscript_alnum(cp)


def _is_lean_id_cont_before(src: str, pos: int) -> bool:
    """Return True iff `src[pos]` continues an unquoted Lean 4 identifier."""
    if pos <= 0 or not _is_lean_id_rest(src[pos - 1]):
        return False
    k = pos - 1
    while k > 0 and _is_lean_id_rest(src[k - 1]):
        k -= 1
    return _is_lean_id_first(src[k])


def _custom_interp_prefix_kind(
    src: str, pos: int, cmt_ends: Mapping[int, int]
) -> int:
    """Classify prefix before `src[pos] == '"'`: 2 = adjacent `<id>!"`, 1 = spaced ident, 0 = other."""
    if pos > 0 and src[pos - 1] == "!" and _is_lean_id_cont_before(src, pos):
        return 2
    k = pos - 1
    while k >= 0:
        cmt_start = cmt_ends.get(k + 1)
        if cmt_start is not None:
            k = cmt_start - 1
            continue
        if src[k].isspace():
            k -= 1
            continue
        if src[k] == "»" or _is_lean_id_cont_before(src, k + 1):
            return 1
        return 0
    return 0


def _plain_span_code_and_desync(src: str, start: int, end: int) -> tuple[str, bool, int]:
    """Scan `src[start:end]` as plain Lean code/strings/comments; return `(code, desynced, block_cmts)`."""
    i = start
    in_s = False
    depth = 0
    block_cmts = 0
    last_str_close = -1
    out: list[str] = []
    search_str = _STRIP_STR_RE.search
    search_norm = _STRIP_NORMAL_RE.search
    search_cmt = _STRIP_COMMENT_RE.search
    while i < end:
        if depth > 0:
            m = search_cmt(src, i, end)
            if m is None:
                break
            p = m.start()
            depth += 1 if src[p] == "/" else -1
            i = p + 2
            if depth == 0:
                out.append(" ")
            continue
        if in_s:
            m = search_str(src, i, end)
            if m is None:
                break
            p = m.start()
            if src[p] == "\\":
                if p + 1 >= end:
                    break
                i = p + 2
            else:
                in_s = False
                last_str_close = p
                i = p + 1
            continue
        m = search_norm(src, i, end)
        pos = m.start() if m is not None else end
        if m is not None and src[pos] == '"':
            h = pos
            while h > i and src[h - 1] == "#":
                h -= 1
            if (
                h > i
                and src[h - 1] == "r"
                and (
                    h - 1 == 0
                    or (src[h - 2] != "." and not _is_lean_id_cont_before(src, h - 1))
                )
            ):
                r_start = h - 1
                if r_start > i:
                    out.append(src[i:r_start])
                n_hashes = pos - h
                close_delim = '"' + ("#" * n_hashes)
                end_raw = src.find(close_delim, pos + 1, end)
                if end_raw == -1:
                    in_s = True
                    break
                out.append('""')
                last_str_close = end_raw + n_hashes
                i = end_raw + 1 + n_hashes
                continue
        if pos > i:
            out.append(src[i:pos])
        if m is None:
            break
        ch = src[pos]
        if ch == '"':
            out.append('""')
            in_s = True
            i = pos + 1
        elif ch == "-":
            nl = src.find("\n", pos + 2, end)
            if nl == -1:
                break
            i = nl
        elif ch == "/":
            block_cmts += 1
            depth = 1
            i = pos + 2
        elif ch == "«":
            eg = src.find("»", pos + 1, end)
            if eg == -1:
                out.append("«")
                i = pos + 1
            else:
                out.append("«" + _GUILLEMET_SANITIZE_RE.sub("_", src[pos + 1 : eg]) + "»")
                i = eg + 1
        else:
            if not _is_lean_id_cont_before(src, pos):
                if pos + 3 < end and src[pos + 1] == "\\" and src[pos + 2] != "\n":
                    k = pos + 3
                    while k < end and src[k] != "\n" and src[k] != "'" and k - pos < 12:
                        k += 1
                    if k < end and src[k] == "'":
                        out.append("''")
                        i = k + 1
                        continue
                elif (
                    pos + 2 < end
                    and src[pos + 1] not in ("\\", "\n", "'")
                    and src[pos + 2] == "'"
                ):
                    out.append("''")
                    i = pos + 3
                    continue
            out.append("'")
            i = pos + 1
    return "".join(out), (in_s or depth > 0 or last_str_close != end - 1), block_cmts
_IDENT_BOUNDARY_S = (
    r"(?:^|(?<=[^\w'.!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    r"\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f]))"
)
_INTERP_SIMPLE_PREFIX_TAIL_RE = re.compile(
    _IDENT_BOUNDARY_S
    + r"(?:(?:s|m|f|println|v|reportIssue|reportDbgIssue|reportEMatchIssue)!"
    + r"|dbg_trace|throwError)$"
)
_TRACE_HEAD_TAIL_RE = re.compile(
    _IDENT_BOUNDARY_S + r"(?:Macro\.trace|trace_goal|trace)$"
)
_ONE_ARG_INTERP_MACROS = frozenset(
    {"throwErrorAt", "throwNamedError", "logNamedError", "logNamedWarning"}
)
_TWO_ARG_INTERP_MACROS = frozenset(
    {"throwNamedErrorAt", "logNamedErrorAt", "logNamedWarningAt"}
)
_INTERP_OPEN_BRACKETS = frozenset({"(", "[", "{", "⟨", "`(", "`["})
_INTERP_CLOSE_BRACKETS = frozenset({")", "]", "}", "⟩"})
_INTERP_ABORT_TOKS = frozenset({";", ",", ":=", "=>", "|", "<|", "$"})
_INTERP_ARG_TOK_RE = re.compile(
    r"«[^»\n]+»|:=|=>|<\||`[\(\[]|[()\[\]{}⟨⟩;,|$]|(?:``|`)?[^\s()\[\]{}⟨⟩;,|$«»`]+"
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


_IDENT_GUILLEMET_RE = re.compile(r"«([A-Za-z_][A-Za-z0-9_']*)»")


def _unquote_ident_guillemets(text: str) -> tuple[str, list[int], list[int]]:
    """Unquote ASCII-ident `«id»` -> `id` (preserving `«axiom»`); return `(norm, pos, deltas)`."""
    parts: list[str] = []
    shift_pos: list[int] = []
    shift_deltas: list[int] = []
    last = 0
    norm_len = 0
    removed = 0
    for m in _IDENT_GUILLEMET_RE.finditer(text):
        ident = m.group(1)
        if ident == "axiom":
            continue
        s, e = m.start(), m.end()
        if s > last:
            parts.append(text[last:s])
            norm_len += s - last
        removed += 1
        shift_pos.append(norm_len)
        shift_deltas.append(removed)
        parts.append(ident)
        norm_len += len(ident)
        removed += 1
        shift_pos.append(norm_len)
        shift_deltas.append(removed)
        last = e
    if not shift_pos:
        return text, shift_pos, shift_deltas
    if last < len(text):
        parts.append(text[last:])
    return "".join(parts), shift_pos, shift_deltas


def _map_unquoted_span(
    text: str, start: int, end: int, shift_pos: list[int], shift_deltas: list[int]
) -> _SpanMatch:
    i_s = bisect_right(shift_pos, start)
    raw_s = start + (shift_deltas[i_s - 1] if i_s else 0)
    if raw_s > 0 and text[raw_s - 1] == "«":
        raw_s -= 1
    if end > start:
        i_e = bisect_right(shift_pos, end - 1)
        raw_e = end + (shift_deltas[i_e - 1] if i_e else 0)
    else:
        raw_e = raw_s
    if raw_e < len(text) and text[raw_e] == "»":
        raw_e += 1
    return _SpanMatch(text, raw_s, raw_e)


class BannedTokenScanner:
    """Combines a compiled token regex with O(N) balanced-paren `decide` & guillemet scanning."""

    def __init__(self, regex: re.Pattern[str]) -> None:
        self._re = regex
        self.pattern = f"{regex.pattern}|<decide-opt-cfg:v2>"

    def search(self, text: str) -> re.Match[str] | _SpanMatch | None:
        best: re.Match[str] | _SpanMatch | None = self._re.search(text)
        if "decide" in text:
            dm = next(iter_decide_config_matches(text), None)
            if dm is not None and (best is None or dm.start() < best.start()):
                best = dm
        if "«" in text:
            norm, s_pos, s_del = _unquote_ident_guillemets(text)
            if s_pos:
                nm = self._re.search(norm)
                if nm is not None:
                    mapped = _map_unquoted_span(text, nm.start(), nm.end(), s_pos, s_del)
                    if best is None or mapped.start() < best.start():
                        best = mapped
        return best

    def finditer(self, text: str):
        has_dec = "decide" in text
        has_g = "«" in text
        if not has_dec and not has_g:
            return self._re.finditer(text)
        all_hits: list[re.Match[str] | _SpanMatch] = list(self._re.finditer(text))
        seen_spans = {(h.start(), h.end()) for h in all_hits}
        if has_dec:
            for dm in iter_decide_config_matches(text):
                sp = (dm.start(), dm.end())
                if sp not in seen_spans:
                    seen_spans.add(sp)
                    all_hits.append(dm)
        if has_g:
            norm, s_pos, s_del = _unquote_ident_guillemets(text)
            if s_pos:
                for nm in self._re.finditer(norm):
                    mapped = _map_unquoted_span(text, nm.start(), nm.end(), s_pos, s_del)
                    sp = (mapped.start(), mapped.end())
                    if sp not in seen_spans:
                        seen_spans.add(sp)
                        all_hits.append(mapped)
        all_hits.sort(key=lambda hit: hit.start())
        return iter(all_hits)


def _has_interp_prefix_tail(
    src: str, end_ws: int, cmt_ends: Mapping[int, int]
) -> bool:
    """Return True if `src[:end_ws]` ends with an immediate 0-arg `interpolatedStr` prefix."""
    if end_ws <= 0:
        return False
    if src[end_ws - 1] != "]":
        lo = max(0, end_ws - 40)
        return bool(_INTERP_SIMPLE_PREFIX_TAIL_RE.search(src[lo:end_ws]))
    k = end_ws - 2
    has_ident_ch = False
    while k >= 0:
        cmt_start = cmt_ends.get(k + 1)
        if cmt_start is not None:
            k = cmt_start - 1
            continue
        ch = src[k]
        if ch == "»":
            open_g = src.rfind("«", 0, k)
            if open_g == -1 or "\n" in src[open_g:k]:
                return False
            has_ident_ch = True
            k = open_g - 1
            continue
        if ch == "[":
            if not has_ident_ch:
                return False
            lo = max(0, k - 24)
            return bool(_TRACE_HEAD_TAIL_RE.search(src[lo:k]))
        if ch in '](){}";':
            return False
        if not ch.isspace():
            has_ident_ch = True
        k -= 1
    return False


def _update_interp_pending(
    src: str,
    start: int,
    end: int,
    pending: int,
    arg_depth: int,
    ready: bool,
    cmt_ends: Mapping[int, int],
    after_ident_apos: bool = False,
    arg_tail: bool = False,
) -> tuple[int, int, bool, bool]:
    """Track immediate and 1/2-arg built-in `interpolatedStr` prefixes across code chunks."""
    end_ws = end
    while end_ws > start and src[end_ws - 1].isspace():
        end_ws -= 1
    if end_ws == start:
        return pending, arg_depth, ready, False

    chunk = src[start:end]
    if (
        pending == 0
        and arg_depth == 0
        and not arg_tail
        and "Error" not in chunk
        and "Warning" not in chunk
    ):
        return 0, 0, _has_interp_prefix_tail(src, end_ws, cmt_ends), False

    last_end = 0
    just_finished_arg = arg_tail
    for m in _INTERP_ARG_TOK_RE.finditer(chunk):
        tok = m.group(0)
        had_no_ws = m.start() == last_end
        last_end = m.end()
        if m.start() == 0 and after_ident_apos:
            tok = "'" + tok
        if arg_depth > 0:
            just_finished_arg = False
            ready = False
            if tok in _INTERP_OPEN_BRACKETS:
                arg_depth += 1
            elif tok in _INTERP_CLOSE_BRACKETS:
                arg_depth -= 1
                if arg_depth == 0:
                    pending = max(0, pending - 1)
                    ready = pending == 0
                    just_finished_arg = True
        elif just_finished_arg and had_no_ws:
            if tok in _INTERP_OPEN_BRACKETS:
                arg_depth = 1
                pending += 1
                ready = False
                just_finished_arg = False
            elif tok in _INTERP_CLOSE_BRACKETS or tok in _INTERP_ABORT_TOKS:
                pending = 0
                ready = False
                just_finished_arg = False
            else:
                ready = pending == 0
                just_finished_arg = True
        elif pending > 0:
            just_finished_arg = False
            if tok in _INTERP_OPEN_BRACKETS:
                arg_depth = 1
                ready = False
            elif tok in _INTERP_CLOSE_BRACKETS or tok in _INTERP_ABORT_TOKS:
                pending = 0
                ready = False
            else:
                pending -= 1
                ready = pending == 0
                just_finished_arg = True
        else:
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
        ready = _has_interp_prefix_tail(src, end_ws, cmt_ends)
    elif arg_depth > 0 and _has_interp_prefix_tail(src, end_ws, cmt_ends):
        ready = True
    new_arg_tail = arg_depth == 0 and just_finished_arg and (last_end == len(chunk))
    return pending, arg_depth, ready, new_arg_tail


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


_MAX_SPEC_INTERP_DEPTH = 16


def _skip_ws_and_cmts_back(src: str, pos: int, cmt_ends: Mapping[int, int]) -> int:
    k = pos
    while k > 0:
        cmt_start = cmt_ends.get(k)
        if cmt_start is not None:
            k = cmt_start
            continue
        if src[k - 1].isspace():
            k -= 1
            continue
        break
    return k


def _try_spec_interp_str(
    src: str,
    qpos: int,
    comment_cache: dict[int, int],
    track_states: bool = False,
    *,
    keep_strings: bool = False,
    allow_nested_str: bool = False,
    allow_multiline_nested_str: bool = False,
    _depth: int = 0,
) -> tuple[list[str], int, list[tuple[int, bool]], int, bool, int] | None:
    """Speculatively scan `"..."` as `interpolatedStr` if all `{...}` close before `"`."""
    if _depth >= _MAX_SPEC_INTERP_DEPTH:
        return None
    n = len(src)
    j = qpos + 1
    segs = ['"' if keep_strings else '""']
    nl_total = 0
    spec_states: list[tuple[int, bool]] = []
    used_nested_str = False
    spec_block_cmts = 0
    count_nl = src.count
    find_nl = src.find
    search_interp_str = _STRIP_INTERP_STR_RE.search
    search_interp_code = _STRIP_INTERP_CODE_RE.search
    search_comment = _STRIP_COMMENT_RE.search
    search_str = _STRIP_STR_RE.search
    while j < n:
        m = search_interp_str(src, j)
        if m is None:
            return None
        p = m.start()
        nl = count_nl("\n", j, p)
        if keep_strings:
            if p > j:
                segs.append(src[j:p])
        elif nl:
            segs.append("\n" * nl)
        if nl:
            nl_total += nl
            if track_states:
                spec_states.extend([(0, True)] * nl)
        ch_s = src[p]
        if ch_s == "\\":
            if p + 1 < n:
                if keep_strings:
                    segs.append(src[p : p + 2])
                elif src[p + 1] == "\n":
                    segs.append("\n")
                if src[p + 1] == "\n":
                    nl_total += 1
                    if track_states:
                        spec_states.append((0, True))
                j = p + 2
            else:
                return None
        elif ch_s == '"':
            if keep_strings:
                segs.append('"')
            return segs, nl_total, spec_states, p + 1, used_nested_str, spec_block_cmts
        else:
            segs.append("{" if keep_strings else " {")
            j = p + 1
            b = 1
            hole_cmt_ends: dict[int, int] = {}
            while j < n and b > 0:
                mk = search_interp_code(src, j)
                if mk is None:
                    return None
                pk = mk.start()
                chk = src[pk]
                if chk == '"':
                    h = pk
                    while h > j and src[h - 1] == "#":
                        h -= 1
                    if (
                        allow_nested_str
                        and h > j
                        and src[h - 1] == "r"
                        and (
                            h - 1 == 0
                            or (src[h - 2] != "." and not _is_lean_id_cont_before(src, h - 1))
                        )
                    ):
                        r_start = h - 1
                        if r_start > j:
                            ck = src[j:r_start]
                            segs.append(ck)
                            nl_k = ck.count("\n")
                            if nl_k:
                                nl_total += nl_k
                                if track_states:
                                    spec_states.extend([(0, True)] * nl_k)
                        n_hashes = pk - h
                        close_delim = '"' + ("#" * n_hashes)
                        end_raw = find_nl(close_delim, pk + 1)
                        if end_raw == -1:
                            return None
                        nl_r = count_nl("\n", pk + 1, end_raw)
                        if nl_r and not allow_multiline_nested_str:
                            return None
                        end_after = end_raw + 1 + n_hashes
                        if keep_strings:
                            segs.append(src[r_start:end_after])
                        else:
                            segs.append('""' + ("\n" * nl_r))
                        if nl_r:
                            nl_total += nl_r
                            if track_states:
                                spec_states.extend([(0, True)] * nl_r)
                        used_nested_str = True
                        j = end_after
                        continue
                if pk > j:
                    ck = src[j:pk]
                    segs.append(ck)
                    nl_k = ck.count("\n")
                    if nl_k:
                        nl_total += nl_k
                        if track_states:
                            spec_states.extend([(0, True)] * nl_k)
                if chk == "-":
                    nl_p = find_nl("\n", pk + 2)
                    if nl_p == -1:
                        return None
                    hole_cmt_ends[nl_p] = pk
                    j = nl_p
                elif chk == "/":
                    end_c = _find_matching_rcomment(src, pk, comment_cache)
                    if end_c is None:
                        return None
                    spec_block_cmts += 1
                    hole_cmt_ends[end_c] = pk
                    if track_states:
                        cdepth = 1
                        cj = pk + 2
                        had_nl = False
                        while cj < end_c:
                            mc = search_comment(src, cj, end_c)
                            cpos = mc.start() if mc else end_c
                            nl_c = count_nl("\n", cj, cpos)
                            if nl_c:
                                had_nl = True
                                segs.append("\n" * nl_c)
                                nl_total += nl_c
                                spec_states.extend([(cdepth, True)] * nl_c)
                            if mc is None:
                                break
                            cdepth += 1 if src[cpos] == "/" else -1
                            cj = cpos + 2
                        if not had_nl:
                            segs.append(" ")
                    else:
                        nl_c = count_nl("\n", pk + 2, end_c)
                        if nl_c:
                            segs.append("\n" * nl_c)
                            nl_total += nl_c
                        else:
                            segs.append(" ")
                    j = end_c
                elif chk == '"':
                    if not allow_nested_str:
                        return None
                    bs = 0
                    bk = pk - 1
                    while bk >= j and src[bk] == "\\":
                        bs += 1
                        bk -= 1
                    if bs % 2 == 1:
                        return None
                    end_ws = _skip_ws_and_cmts_back(src, pk, hole_cmt_ends)
                    is_direct_interp = (
                        _has_interp_prefix_tail(src, end_ws, hole_cmt_ends)
                        or _custom_interp_prefix_kind(src, pk, hole_cmt_ends) == 2
                    )
                    if is_direct_interp:
                        rec = _try_spec_interp_str(
                            src,
                            pk,
                            comment_cache,
                            track_states,
                            keep_strings=keep_strings,
                            allow_nested_str=True,
                            allow_multiline_nested_str=True,
                            _depth=_depth + 1,
                        )
                        if rec is not None:
                            r_segs, r_nl, r_states, r_next, _r_used, r_bcmts = rec
                            segs.extend(r_segs)
                            nl_total += r_nl
                            spec_block_cmts += r_bcmts
                            if track_states and r_states:
                                spec_states.extend(r_states)
                            used_nested_str = True
                            j = r_next
                            continue
                    sj = pk + 1
                    end_q = -1
                    while sj < n:
                        ms = search_str(src, sj)
                        if ms is None:
                            return None
                        ps = ms.start()
                        if src[ps] == "\\":
                            if ps + 1 >= n:
                                return None
                            sj = ps + 2
                        else:
                            end_q = ps
                            break
                    if end_q == -1:
                        return None
                    if not is_direct_interp and "{" in src[pk + 1 : end_q]:
                        rec = _try_spec_interp_str(
                            src,
                            pk,
                            comment_cache,
                            track_states,
                            keep_strings=keep_strings,
                            allow_nested_str=True,
                            allow_multiline_nested_str=True,
                            _depth=_depth + 1,
                        )
                        if rec is not None:
                            r_segs, r_nl, r_states, r_next, _r_used, r_bcmts = rec
                            _, r_desynced, r_plain_bcmts = _plain_span_code_and_desync(
                                src, pk, r_next
                            )
                            if (
                                r_desynced
                                or r_plain_bcmts > r_bcmts
                                or (
                                    not keep_strings
                                    and _SPEC_SUSPICIOUS_RE.search("".join(r_segs)) is not None
                                )
                            ):
                                segs.extend(r_segs)
                                nl_total += r_nl
                                spec_block_cmts += r_bcmts
                                if track_states and r_states:
                                    spec_states.extend(r_states)
                                used_nested_str = True
                                j = r_next
                                continue
                    nl_s = count_nl("\n", pk + 1, end_q)
                    if nl_s and not allow_multiline_nested_str:
                        return None
                    if keep_strings:
                        segs.append(src[pk : end_q + 1])
                    else:
                        segs.append('""' + ("\n" * nl_s))
                    if nl_s:
                        nl_total += nl_s
                        if track_states:
                            spec_states.extend([(0, True)] * nl_s)
                    used_nested_str = True
                    j = end_q + 1
                elif chk == "«":
                    eg = find_nl("»", pk + 1)
                    if eg == -1:
                        return None
                    inner = src[pk + 1 : eg]
                    nl_g = inner.count("\n")
                    if nl_g:
                        nl_total += nl_g
                        if track_states:
                            spec_states.extend([(0, True)] * nl_g)
                    if keep_strings:
                        segs.append(src[pk : eg + 1])
                    else:
                        segs.append("«" + _GUILLEMET_SANITIZE_RE.sub("_", inner) + "»")
                    j = eg + 1
                elif chk == "{":
                    b += 1
                    segs.append("{")
                    j = pk + 1
                elif chk == "}":
                    b -= 1
                    segs.append("}" if keep_strings else ('} ""' if b == 0 else "}"))
                    j = pk + 1
                else:
                    if not _is_lean_id_cont_before(src, pk):
                        if pk + 3 < n and src[pk + 1] == "\\" and src[pk + 2] != "\n":
                            k = pk + 3
                            while k < n and src[k] != "\n" and src[k] != "'" and k - pk < 12:
                                k += 1
                            if k < n and src[k] == "'":
                                segs.append(src[pk : k + 1] if keep_strings else "''")
                                j = k + 1
                                continue
                        elif (
                            pk + 2 < n
                            and src[pk + 1] not in ("\\", "\n", "'")
                            and src[pk + 2] == "'"
                        ):
                            segs.append(src[pk : pk + 3] if keep_strings else "''")
                            j = pk + 3
                            continue
                    segs.append("'")
                    j = pk + 1
            if b != 0:
                return None
    return None


def scan_lean(
    src: str,
    *,
    keep_strings: bool = False,
    track_states: bool = False,
    preserve_guillemets: bool = False,
) -> tuple[str, list[tuple[int, bool]], list[bool], str | None]:
    """Lex Lean 4 comments, normal/raw/interpolated strings, guillemets, and char literals."""
    out: list[str] = []
    states: list[tuple[int, bool]] = [(0, False)] if track_states else []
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
    arg_tail = False
    after_ident_apos = False
    str_finished_arg = False
    interp_braces: list[list[int]] = []
    comment_cache: dict[int, int] = {}
    cmt_ends: dict[int, int] = {}
    block_cmt_start = -1
    block_cmt_has_nl = False
    find_nl = src.find
    count_nl = src.count
    search_normal = _STRIP_NORMAL_RE.search
    search_interp_code = _STRIP_INTERP_CODE_RE.search
    search_comment = _STRIP_COMMENT_RE.search
    search_str = _STRIP_STR_RE.search
    search_interp_str = _STRIP_INTERP_STR_RE.search

    def _record_newlines(nl_cnt: int) -> None:
        nonlocal cur_doc
        if nl_cnt <= 0:
            return
        if cur_doc:
            doc_opens.append(True)
            if nl_cnt > 1:
                doc_opens.extend([False] * (nl_cnt - 1))
            cur_doc = False
        else:
            doc_opens.extend([False] * nl_cnt)

    def _emit_span(a: int, b: int, *, emit_text: bool, in_lit: bool) -> None:
        if b <= a:
            return
        nl = count_nl("\n", a, b)
        if emit_text:
            out.append(src[a:b])
        elif nl:
            out.append("\n" * nl)
        if nl:
            _record_newlines(nl)
            if track_states:
                states.extend([(depth, in_lit)] * nl)

    while i < n:
        if depth > 0:
            m = search_comment(src, i)
            pos = m.start() if m else n
            if not block_cmt_has_nl and "\n" in src[i:pos]:
                block_cmt_has_nl = True
            _emit_span(i, pos, emit_text=False, in_lit=bool(interp_braces))
            if m is None:
                break
            depth += 1 if src[pos] == "/" else -1
            i = pos + 2
            if depth == 0:
                if not block_cmt_has_nl:
                    out.append(" ")
                cmt_ends[i] = block_cmt_start
            continue

        if in_str or in_interp_str:
            m = (search_str if in_str else search_interp_str)(src, i)
            pos = m.start() if m else n
            _emit_span(i, pos, emit_text=keep_strings, in_lit=True)
            if m is None:
                break
            ch_s = src[pos]
            if ch_s == "\\":
                if pos + 1 < n:
                    if keep_strings:
                        out.append(src[pos : pos + 2])
                    elif src[pos + 1] == "\n":
                        out.append("\n")
                    if src[pos + 1] == "\n":
                        _record_newlines(1)
                        if track_states:
                            states.append((0, True))
                    i = pos + 2
                else:
                    if keep_strings:
                        out.append("\\")
                    i = pos + 1
            elif ch_s == '"':
                if keep_strings:
                    out.append('"')
                in_str = in_interp_str = False
                interp_ready = str_finished_arg and (pending_args == 0)
                arg_tail = str_finished_arg
                str_finished_arg = False
                after_ident_apos = False
                i = pos + 1
            else:
                out.append("{" if keep_strings else " {")
                interp_braces.append([pending_args, arg_depth, 1])
                pending_args = 0
                arg_depth = 0
                in_interp_str = False
                interp_ready = False
                arg_tail = False
                str_finished_arg = False
                after_ident_apos = False
                i = pos + 1
            continue

        m = (search_interp_code if interp_braces else search_normal)(src, i)
        if m is None:
            _emit_span(i, n, emit_text=True, in_lit=bool(interp_braces))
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
                and (
                    h - 1 == 0
                    or (src[h - 2] != "." and not _is_lean_id_cont_before(src, h - 1))
                )
            ):
                r_start = h - 1
                if r_start > i:
                    _emit_span(i, r_start, emit_text=True, in_lit=bool(interp_braces))
                    pending_args, arg_depth, interp_ready, arg_tail = _update_interp_pending(
                        src,
                        i,
                        r_start,
                        pending_args,
                        arg_depth,
                        interp_ready,
                        cmt_ends,
                        after_ident_apos,
                        arg_tail,
                    )
                after_ident_apos = False
                if arg_depth == 0 and not arg_tail and pending_args > 0:
                    pending_args -= 1
                    interp_ready = pending_args == 0
                    arg_tail = True
                else:
                    interp_ready = False
                    arg_tail = False
                n_hashes = pos - h
                close_delim = '"' + ("#" * n_hashes)
                end_pos = find_nl(close_delim, pos + 1)
                if end_pos == -1:
                    if keep_strings:
                        _emit_span(r_start, n, emit_text=True, in_lit=True)
                    else:
                        out.append('""')
                        _emit_span(pos + 1, n, emit_text=False, in_lit=True)
                    in_str = True
                    break
                end_after = end_pos + 1 + n_hashes
                if keep_strings:
                    _emit_span(r_start, end_pos, emit_text=True, in_lit=True)
                    out.append(src[end_pos:end_after])
                else:
                    out.append('""')
                    _emit_span(pos + 1, end_pos, emit_text=False, in_lit=True)
                i = end_after
                continue

        if pos > i:
            _emit_span(i, pos, emit_text=True, in_lit=bool(interp_braces))
            pending_args, arg_depth, interp_ready, arg_tail = _update_interp_pending(
                src,
                i,
                pos,
                pending_args,
                arg_depth,
                interp_ready,
                cmt_ends,
                after_ident_apos,
                arg_tail,
            )
            after_ident_apos = False

        if ch == "-":
            after_ident_apos = False
            arg_tail = False
            nl = find_nl("\n", pos + 2)
            if nl == -1:
                break
            cmt_ends[nl] = pos
            i = nl
        elif ch == "/":
            after_ident_apos = False
            arg_tail = False
            if not interp_braces and pos + 2 < n and src[pos + 2] in ("!", "-"):
                cur_doc = True
            block_cmt_start = pos
            block_cmt_has_nl = False
            depth = 1
            i = pos + 2
        elif ch == '"':
            if interp_ready:
                in_interp_str = True
                interp_ready = False
                arg_tail = False
                str_finished_arg = False
                if arg_depth == 0:
                    pending_args = 0
                out.append('"' if keep_strings else '""')
                i = pos + 1
            else:
                took_arg = False
                if arg_depth == 0 and not arg_tail and pending_args > 0:
                    pending_args -= 1
                    took_arg = True
                interp_ready = False
                arg_tail = False
                tail_txt = "".join(out[-8:])[-200:].rstrip() if out else ""
                in_extern_attr = "@" in tail_txt and bool(_EXTERN_ATTR_TAIL_RE.search(tail_txt))
                pfx_kind = (
                    0 if in_extern_attr else _custom_interp_prefix_kind(src, pos, cmt_ends)
                )
                if not in_extern_attr:
                    spec = _try_spec_interp_str(
                        src,
                        pos,
                        comment_cache,
                        track_states,
                        keep_strings=keep_strings,
                        allow_nested_str=True,
                        allow_multiline_nested_str=True,
                    )
                    if spec is not None:
                        segs, nl_cnt, spec_states, next_i, used_nested, spec_bcmts = spec
                        adopt_spec = True
                        extra_plain = ""
                        if pfx_kind <= 1 and (used_nested or (keep_strings and pfx_kind == 0)):
                            plain_code, desynced, plain_bcmts = _plain_span_code_and_desync(
                                src, pos, next_i
                            )
                            has_desync = desynced or plain_bcmts > spec_bcmts
                            if keep_strings:
                                adopt_spec = has_desync
                            else:
                                adopt_spec = has_desync or bool(
                                    _SPEC_SUSPICIOUS_RE.search("".join(segs))
                                )
                                if adopt_spec and not desynced and plain_code:
                                    extra_plain = " " + plain_code.replace("\n", " ")
                        if adopt_spec:
                            out.extend(segs)
                            if extra_plain:
                                out.append(extra_plain)
                            _record_newlines(nl_cnt)
                            if track_states and spec_states:
                                states.extend(spec_states)
                            if took_arg:
                                interp_ready = pending_args == 0
                                arg_tail = True
                            i = next_i
                            continue
                str_finished_arg = took_arg
                in_str = True
                out.append('"' if keep_strings else '""')
                i = pos + 1
        elif ch == "«":
            after_ident_apos = False
            end_g = find_nl("»", pos + 1)
            if arg_depth == 0:
                if arg_tail:
                    interp_ready = pending_args == 0
                    arg_tail = end_g != -1
                elif pending_args > 0:
                    pending_args -= 1
                    interp_ready = pending_args == 0
                    arg_tail = end_g != -1
                else:
                    interp_ready = False
                    arg_tail = False
            if end_g == -1:
                out.append("«")
                i = pos + 1
            elif keep_strings:
                _emit_span(pos, end_g, emit_text=True, in_lit=True)
                out.append("»")
                i = end_g + 1
            else:
                inner = src[pos + 1 : end_g]
                nl_cnt = inner.count("\n")
                _record_newlines(nl_cnt)
                if track_states and nl_cnt:
                    states.extend([(0, True)] * nl_cnt)
                out.append(
                    "«"
                    + (inner if preserve_guillemets else _GUILLEMET_SANITIZE_RE.sub("_", inner))
                    + "»"
                )
                i = end_g + 1
        elif ch == "{":
            after_ident_apos = False
            if arg_depth > 0:
                arg_depth += 1
            elif arg_tail:
                arg_depth = 1
                pending_args += 1
            elif pending_args > 0:
                arg_depth = 1
            interp_ready = False
            arg_tail = False
            interp_braces[-1][2] += 1
            out.append("{")
            i = pos + 1
        elif ch == "}":
            after_ident_apos = False
            interp_braces[-1][2] -= 1
            if interp_braces[-1][2] == 0:
                pending_args, arg_depth, _ = interp_braces.pop()
                interp_ready = False
                arg_tail = False
                out.append("}" if keep_strings else '} ""')
                in_interp_str = True
            else:
                if arg_depth > 0:
                    arg_depth -= 1
                    if arg_depth == 0:
                        pending_args = max(0, pending_args - 1)
                        interp_ready = pending_args == 0
                        arg_tail = True
                    else:
                        interp_ready = False
                        arg_tail = False
                else:
                    interp_ready = False
                    arg_tail = False
                out.append("}")
            i = pos + 1
        else:
            if not _is_lean_id_cont_before(src, pos):
                if pos + 3 < n and src[pos + 1] == "\\" and src[pos + 2] != "\n":
                    j = pos + 3
                    while j < n and src[j] != "\n" and src[j] != "'" and j - pos < 12:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append(src[pos : j + 1] if keep_strings else "''")
                        after_ident_apos = False
                        if arg_depth == 0 and not arg_tail and pending_args > 0:
                            pending_args -= 1
                            interp_ready = pending_args == 0
                            arg_tail = True
                        else:
                            interp_ready = False
                            arg_tail = False
                        i = j + 1
                        continue
                elif (
                    pos + 2 < n
                    and src[pos + 1] not in ("\\", "\n", "'")
                    and src[pos + 2] == "'"
                ):
                    out.append(src[pos : pos + 3] if keep_strings else "''")
                    after_ident_apos = False
                    if arg_depth == 0 and not arg_tail and pending_args > 0:
                        pending_args -= 1
                        interp_ready = pending_args == 0
                        arg_tail = True
                    else:
                        interp_ready = False
                        arg_tail = False
                    i = pos + 3
                    continue
            after_ident_apos = _is_lean_id_cont_before(src, pos)
            if arg_depth == 0 and arg_tail:
                interp_ready = pending_args == 0
            else:
                interp_ready = False
                arg_tail = False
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
    return "".join(out), states, doc_opens, unclosed_err


def _scan_lean_lines(src: str) -> tuple[str, list[bool], str | None]:
    """Strip Lean comments, normal/raw/interpolated strings, and char literals; flag doc opens & EOF state."""
    cleaned, _, doc_opens, unclosed_err = scan_lean(src, keep_strings=False, track_states=False)
    return cleaned, doc_opens, unclosed_err


def _strip_lean_lines(src: str) -> tuple[str, list[bool]]:
    """Strip Lean comments, normal/raw/interpolated strings, and char literals; flag doc opens."""
    cleaned, _, doc_opens, _ = scan_lean(src, keep_strings=False, track_states=False)
    return cleaned, doc_opens


def strip_lean_code_checked(src: str) -> tuple[str, str | None]:
    """Strip Lean comments/strings/chars and also return any unclosed EOF lexer error."""
    cleaned, _, _, unclosed_err = scan_lean(src, keep_strings=False, track_states=False)
    return cleaned, unclosed_err


def strip_lean_code(src: str) -> str:
    """Strip Lean comments, strings, and char literals, preserving line numbers."""
    return scan_lean(src, keep_strings=False, track_states=False)[0]


strip_comments_and_strings = strip_lean_code
strip_comments_and_strings_checked = strip_lean_code_checked


def strip_comments_only(src: str) -> str:
    """Strip Lean line/block comments while preserving strings and line structure."""
    return scan_lean(src, keep_strings=True, track_states=False)[0]


def line_start_states(src: str) -> list[tuple[int, bool]]:
    """Return `(block_comment_depth, in_literal_or_interp)` at the start of each 0-indexed line."""
    return scan_lean(src, keep_strings=False, track_states=True)[1]


_IDENT_FIRST_RE_S = (
    r"(?:[^\W\d\u03bb\u03a0\u03a3\u2080-\u2089]"
    r"|[\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f])"
)
_IDENT_REST_RE_S = (
    r"(?:[^\W\u03bb\u03a0\u03a3]"
    r"|['!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
    r"\u2100-\u214f\u1f00-\u1ffe\U0001d49c-\U0001d59f])"
)
_UNQUOTED_IDENT_PART_RE_S = rf"(?:{_IDENT_FIRST_RE_S}{_IDENT_REST_RE_S}*)"
_IDENT_PART_RE_S = rf"(?:{_UNQUOTED_IDENT_PART_RE_S}|«[^«»\n]+»)"
_UNQUOTED_MOD_IDENT_RE_S = rf"{_UNQUOTED_IDENT_PART_RE_S}(?:\.{_UNQUOTED_IDENT_PART_RE_S})*"
_MOD_IDENT_RE_S = rf"{_IDENT_PART_RE_S}(?:\.{_IDENT_PART_RE_S})*"

IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(public|private)\s+)?(?:(meta)\s+)?import\s+(?:(all)\s+)?"
    rf"(?!all(?:\s|$))({_MOD_IDENT_RE_S})(?:\s+(--.*))?\s*$"
)
IMPORT_RE = IMPORT_LINE_RE

_FAST_SINGLE_IMPORT_RE = re.compile(
    r"^(?:(public|private)\s+)?(?:(meta)\s+)?import\s+(?:(all)\s+)?"
    rf"(?!all$)({_UNQUOTED_MOD_IDENT_RE_S})$"
)
_HDR_MOD_TOKEN_RE = re.compile(_MOD_IDENT_RE_S)


def normalize_module_ident(raw_mod: str) -> str:
    """Normalize a Lean module identifier by unquoting any `«...»` components."""
    return raw_mod.replace("«", "").replace("»", "") if "«" in raw_mod else raw_mod


@dataclass(frozen=True)
class ImportEntry:
    """Single parsed Lean import statement for 3-way merge algebra."""

    module: str
    is_public: bool
    is_meta: bool = False
    is_all: bool = False
    comment: str | None = None

    @property
    def key(self) -> tuple[str, bool]:
        """Identity key `(module, is_meta)` allowing normal + meta import pairs."""
        return (self.module, self.is_meta)

    @property
    def tier(self) -> tuple[int, bool, bool]:
        """Deterministic formatting tier matching LeanQbe conventions."""
        if self.is_public and not self.is_meta and not self.is_all:
            return (0, False, False)
        if self.is_public and self.is_meta and not self.is_all:
            return (1, False, False)
        if not self.is_public and not self.is_meta and not self.is_all:
            return (2, False, False)
        if not self.is_public and not self.is_meta and self.is_all:
            return (3, False, False)
        if not self.is_public and self.is_meta and not self.is_all:
            return (4, False, False)
        if not self.is_public and self.is_meta and self.is_all:
            return (5, False, False)
        return (6 if not self.is_public else 1, self.is_meta, self.is_all)

    def format_line(self) -> str:
        """Render canonical Lean import line."""
        parts: list[str] = []
        if self.is_public:
            parts.append("public")
        if self.is_meta:
            parts.append("meta")
        parts.append("import")
        if self.is_all:
            parts.append("all")
        parts.append(self.module)
        line = " ".join(parts)
        if self.comment:
            line = f"{line} {self.comment}"
        return line


@dataclass(frozen=True)
class ImportStmt:
    """Parsed Lean import statement with line number and visibility."""

    line: int
    module: str
    is_public: bool
    is_meta: bool = False
    is_all: bool = False
    comment: str | None = None

    def to_entry(self) -> ImportEntry:
        """Convert to line-free `ImportEntry`."""
        return ImportEntry(
            module=self.module,
            is_public=self.is_public,
            is_meta=self.is_meta,
            is_all=self.is_all,
            comment=self.comment,
        )


@dataclass
class ParsedLeanFile:
    """Split representation of a Lean file's top header and body."""

    preamble: str
    has_module: bool
    has_prelude: bool
    blank_after_module: bool
    imports: dict[tuple[str, bool], ImportEntry]
    sep_blank_lines: int
    body: str
    has_header: bool


def advance_block_comment(raw: str, depth: int) -> int:
    """Update nested `/- ... -/` comment depth across one line."""
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        nxt = raw[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if ch == "-" and nxt == "/":
            depth = max(0, depth - 1)
            i += 2
            continue
        i += 1
    return depth


def strip_comments_line(raw_line: str, depth: int) -> tuple[str, int, bool]:
    """Strip `--` and nested `/- ... -/` comments from a single line."""
    if depth == 0:
        if "-" not in raw_line:
            return raw_line.strip(), 0, False
        if "/-" not in raw_line:
            return raw_line.split("--", 1)[0].strip(), 0, False
    elif "/-" not in raw_line and "-/" not in raw_line:
        return "", depth, False

    out: list[str] = []
    i = 0
    n = len(raw_line)
    saw_doc_open = False
    while i < n:
        ch = raw_line[i]
        nxt = raw_line[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth = max(0, depth - 1)
                if depth == 0:
                    out.append(" ")
                i += 2
                continue
            i += 1
            continue
        if ch == "-" and nxt == "-":
            break
        if ch == "/" and nxt == "-":
            if i + 2 < n and raw_line[i + 2] == "!":
                saw_doc_open = True
            depth = 1
            i += 2
            continue
        out.append(ch)
        i += 1
    return "".join(out).strip(), depth, saw_doc_open


def _parse_imports_lines(lines: Iterable[str]) -> tuple[bool, list[ImportStmt]]:
    """Parse Lean 4 header imports across newlines, block comments, `prelude`, and guillemets."""
    uses_mod = seen_mod = seen_pre = seen_imp = False
    imports: list[ImportStmt] = []
    depth = state = imp_line = 0
    imp_vis: str | None = None
    imp_meta = False
    match_fast = _FAST_SINGLE_IMPORT_RE.match
    match_tok = _HDR_MOD_TOKEN_RE.match

    for lineno, raw_line in enumerate(lines, start=1):
        if depth == 0 and state == 0 and "-" not in raw_line and "«" not in raw_line:
            s = raw_line.strip()
            if not s:
                continue
            if s == "module" and not (seen_mod or seen_pre or seen_imp):
                uses_mod = seen_mod = True
                continue
            if s == "prelude" and not (seen_pre or seen_imp):
                seen_pre = True
                continue
            if s[0] not in ("i", "p", "m"):
                break
            m = match_fast(s)
            if m is not None:
                seen_imp = True
                vis = m.group(1)
                is_pub = (vis == "public") if uses_mod else (vis != "private")
                imports.append(
                    ImportStmt(
                        lineno, m.group(4), is_pub, m.group(2) is not None, m.group(3) is not None
                    )
                )
                continue

        pos, n, stop = 0, len(raw_line), False
        while pos < n:
            if depth > 0:
                m_c = _STRIP_COMMENT_RE.search(raw_line, pos)
                if m_c is None:
                    break
                depth += 1 if raw_line[m_c.start()] == "/" else -1
                pos = m_c.start() + 2
                continue
            while pos < n and raw_line[pos].isspace():
                pos += 1
            if pos >= n or raw_line.startswith("--", pos):
                break
            if raw_line.startswith("/-", pos):
                if raw_line.startswith(("/-!", "/--"), pos):
                    if state in (3, 4):
                        raise ValueError(
                            f"line {lineno}: unexpected doc comment after `import`"
                        )
                    stop = True
                    break
                depth = 1
                pos += 2
                continue
            m_tok = match_tok(raw_line, pos)
            if m_tok is None:
                if state in (3, 4):
                    raise ValueError(
                        f"line {lineno}: invalid token after `import`: {raw_line[pos:]!r}"
                    )
                stop = True
                break
            raw_tok, pos = m_tok.group(0), m_tok.end()
            if state == 0:
                if raw_tok == "module" and not (seen_mod or seen_pre or seen_imp):
                    uses_mod = seen_mod = True
                elif raw_tok == "prelude" and not (seen_pre or seen_imp):
                    seen_pre = True
                elif raw_tok in ("public", "private"):
                    imp_line, imp_vis, imp_meta, state = lineno, raw_tok, False, 1
                elif raw_tok == "meta":
                    imp_line, imp_vis, imp_meta, state = lineno, None, True, 2
                elif raw_tok == "import":
                    imp_line, imp_vis, imp_meta, state = lineno, None, False, 3
                else:
                    stop = True
                    break
            elif state == 1 and raw_tok == "meta":
                imp_meta, state = True, 2
            elif state in (1, 2) and raw_tok == "import":
                state = 3
            elif state in (1, 2):
                stop = True
                break
            elif state == 3 and raw_tok == "all":
                state = 4
            else:
                if pos < n and not (
                    raw_line[pos].isspace() or raw_line.startswith(("--", "/-"), pos)
                ):
                    raise ValueError(
                        f"line {lineno}: unexpected character {raw_line[pos]!r} "
                        f"after import module {raw_tok!r}"
                    )
                rem = raw_line[pos:].strip()
                cmt = rem if rem.startswith("--") else None
                if cmt is not None:
                    pos = n
                is_pub = (imp_vis == "public") if uses_mod else (imp_vis != "private")
                imports.append(
                    ImportStmt(
                        imp_line,
                        normalize_module_ident(raw_tok),
                        is_pub,
                        imp_meta,
                        state == 4,
                        cmt,
                    )
                )
                seen_imp, state = True, 0
        if stop:
            break
    if state in (3, 4):
        raise ValueError(f"line {imp_line}: incomplete `import` statement at end of header")
    return uses_mod, imports


def parse_imports_text(text: str) -> tuple[bool, list[ImportStmt]]:
    """Parse header import statements from an in-memory Lean source string."""
    return _parse_imports_lines(text.splitlines())


def parse_header_imports(src: str) -> list[tuple[int, str, bool, bool, bool]]:
    """Parse Lean 4 header imports `(line, module, is_public, is_meta, is_all)` across lines/comments."""
    return [
        (imp.line, imp.module, imp.is_public, imp.is_meta, imp.is_all)
        for imp in parse_imports_text(src)[1]
    ]


def seen_module_or_import(has_module: bool, seen_import: bool) -> bool:
    """Return True if `module` or any `import` has already been parsed."""
    return has_module or seen_import


def split_lean_file(text: str) -> ParsedLeanFile:
    """Parse top-of-file module/prelude/import header separately from the body."""
    lines = text.splitlines(keepends=True)
    n = len(lines)
    preamble_lines: list[str] = []
    pending: list[str] = []
    imports: dict[tuple[str, bool], ImportEntry] = {}
    has_module = False
    has_prelude = False
    seen_header_token = False
    seen_import = False
    blank_after_module = False
    last_hdr_idx = -1
    depth = 0

    for i, raw in enumerate(lines):
        if depth > 0:
            pending.append(raw)
            depth = advance_block_comment(raw, depth)
            continue
        s = raw.strip()
        if not s:
            pending.append(raw)
            continue
        if s.startswith("--"):
            pending.append(raw)
            continue
        if s.startswith("/-!"):
            break
        if s.startswith("/-"):
            depth = advance_block_comment(raw, 0)
            pending.append(raw)
            continue
        if s == "module" and not seen_module_or_import(has_module, seen_import):
            preamble_lines.extend(pending)
            pending.clear()
            has_module = True
            seen_header_token = True
            last_hdr_idx = i
            continue
        if s == "prelude" and not seen_import:
            if not seen_header_token:
                preamble_lines.extend(pending)
            pending.clear()
            has_prelude = True
            seen_header_token = True
            last_hdr_idx = i
            continue
        m = IMPORT_LINE_RE.match(raw)
        if m:
            if not seen_header_token:
                preamble_lines.extend(pending)
            elif not seen_import and any(not p.strip() for p in pending):
                blank_after_module = True
            pending.clear()
            seen_header_token = True
            seen_import = True
            last_hdr_idx = i
            entry = ImportEntry(
                module=normalize_module_ident(m.group(4)),
                is_public=(m.group(1) == "public"),
                is_meta=(m.group(2) is not None),
                is_all=(m.group(3) is not None),
                comment=m.group(5),
            )
            prev = imports.get(entry.key)
            if prev is None:
                imports[entry.key] = entry
            else:
                imports[entry.key] = ImportEntry(
                    module=entry.module,
                    is_public=(prev.is_public and entry.is_public),
                    is_meta=entry.is_meta,
                    is_all=(prev.is_all or entry.is_all),
                    comment=prev.comment or entry.comment,
                )
            continue
        break

    if last_hdr_idx == -1:
        return ParsedLeanFile(
            preamble="",
            has_module=False,
            has_prelude=False,
            blank_after_module=False,
            imports={},
            sep_blank_lines=0,
            body=text,
            has_header=False,
        )

    body_start = last_hdr_idx + 1
    sep_blanks = 0
    while body_start < n and not lines[body_start].strip():
        sep_blanks += 1
        body_start += 1
    body = "".join(lines[body_start:])
    return ParsedLeanFile(
        preamble="".join(preamble_lines),
        has_module=has_module,
        has_prelude=has_prelude,
        blank_after_module=blank_after_module,
        imports=imports,
        sep_blank_lines=sep_blanks,
        body=body,
        has_header=True,
    )


DEFAULT_MAX_LOC = 2500
DEFAULT_MAX_COL = 100
DEFAULT_MAX_DECL_LOC = 450
DEFAULT_MAX_PROOF_THM_LOC = DEFAULT_MAX_DECL_LOC

PROOF_SHARD_PREFIXES: tuple[str, ...] = (
    "LeanQbe/T/Examples/Kissat/Proofs/",
    "LeanQbe/T/Examples/Bitblast/Proofs/",
    "LeanQbe/T/Examples/Arisca/Proofs/",
    "LeanQbe/T/Examples/Vibesat/Proofs/",
    "LeanQbe/T/Examples/Cec/Proofs/",
    "LeanQbe/T/Examples/Cec/FrontDoor/Proofs/",
    "LeanQbe/T/Examples/Cec/Bmc/Proofs/",
    "LeanQbe/T/Examples/Cec/Witness/Proofs/",
    "LeanQbe/T/Examples/LratBytes/Proofs/",
    "LeanQbe/T/Examples/Kissat/Proof/",
    "LeanQbe/T/Examples/Bitblast/Proof/",
    "LeanQbe/T/Examples/Arisca/Proof/",
)
BANNED_TOKEN_CORE_WORDS_S = (
    r"sorry|sorryAx|mkSorry|mkLabeledSorry|evalNativeDecide|elabNativeDecideCore"
    r"|evalDecideCore|elabDecideConfig|nativeEqTrue|admit|bv_decide|native_decide"
    r"|ofReduceBool|ofReduceNat|trustCompiler|elabAxiom|skipKernelTC|addDeclCore"
    r"|addDeclWithoutChecking|setImplementedBy"
    r"|addSimpleGroundDecl|simpleGroundDeclExt|SimpleGroundArg|rawReference"
    r"|saveImpureDeclCore|saveImpureDecl|saveBaseDeclCore|saveMonoDeclCore"
    r"|impureExt|closedTermCacheExt|impureSigExt|declOrderExt|setDecl"
    r"|markMeta|setDeclMeta|metaExt|declMetaExt|cacheClosedTermName"
    r"|recordFinalImpureDecl|saveImpure|cacheSpec|setDeclPublic"
    r"|postponedCompileDeclsExt|resumeCompilation|builtinPassManager|passManagerExt"
    r"|addFunctionSummary|functionSummariesExt|setDeclTransparent"
    r"|baseTransparentDeclsExt|monoTransparentDeclsExt|impureTransparentDeclsExt"
    r"|markNoConfusion|noConfusionExt|markSparseCasesOn|sparseCasesOnExt|sparseCasesOnInfoExt"
)
REPO_P03_CORE_WORDS_S = (
    r"sorryAx|mkSorry|mkLabeledSorry|evalNativeDecide|elabNativeDecideCore"
    r"|evalDecideCore|elabDecideConfig|elabAxiom|skipKernelTC|addDeclCore"
    r"|addDeclWithoutChecking|nativeEqTrue|setImplementedBy"
    r"|addSimpleGroundDecl|simpleGroundDeclExt|SimpleGroundArg|rawReference"
    r"|saveImpureDeclCore|saveImpureDecl|saveBaseDeclCore|saveMonoDeclCore"
    r"|impureExt|closedTermCacheExt|impureSigExt|declOrderExt|setDecl"
    r"|markMeta|setDeclMeta|metaExt|declMetaExt|cacheClosedTermName"
    r"|recordFinalImpureDecl|saveImpure|cacheSpec|setDeclPublic"
    r"|postponedCompileDeclsExt|resumeCompilation|builtinPassManager|passManagerExt"
    r"|addFunctionSummary|functionSummariesExt|setDeclTransparent"
    r"|baseTransparentDeclsExt|monoTransparentDeclsExt|impureTransparentDeclsExt"
    r"|markNoConfusion|noConfusionExt|markSparseCasesOn|sparseCasesOnExt|sparseCasesOnInfoExt"
)
NATIVE_CFG_PRE_RE_S = (
    r"\b(?:native|config|DecideConfig|evalDecideCore|elabDecideConfig"
    r"|elabNativeDecideCore|mkLabeledSorry|skipKernelTC|addDecl|addDeclCore"
    r"|addDeclWithoutChecking|nativeEqTrue|setImplementedBy|csimp|CSimp"
    r"|externAttr|implementedByAttr|Attribute|ScopedEnvExtension"
    r"|SimpleScopedEnvExtension|MapDeclarationExtension|PersistentEnvExtension"
    r"|EnvExtension|toEnvExtension|declMapExt|KVMap|Options|setBool"
    r"|addSimpleGroundDecl|simpleGroundDeclExt|SimpleGroundArg|rawReference"
    r"|saveImpureDeclCore|saveImpureDecl|saveBaseDeclCore|saveMonoDeclCore"
    r"|impureExt|closedTermCacheExt|impureSigExt|declOrderExt|setDecl"
    r"|markMeta|setDeclMeta|metaExt|declMetaExt|cacheClosedTermName"
    r"|recordFinalImpureDecl|saveImpure|cacheSpec|setDeclPublic"
    r"|postponedCompileDeclsExt|resumeCompilation|builtinPassManager|passManagerExt"
    r"|addFunctionSummary|functionSummariesExt|setDeclTransparent"
    r"|baseTransparentDeclsExt|monoTransparentDeclsExt|impureTransparentDeclsExt"
    r"|markNoConfusion|noConfusionExt|markSparseCasesOn|sparseCasesOnExt|sparseCasesOnInfoExt"
    r"|getLocalImpureDecl|Decl|IR|baseExt|monoExt)\b|«decide»"
)
NATIVE_CFG_RE_S = (
    r"\+(?:native\b|«native»)|(?:^[ \t]*|(?:[({,;]|with\b)\s*)«?native»?\s*:="
    r"|«decide»|(?:«DecideConfig»|\bDecideConfig\b)"
)
PROG_OVERRIDE_RE_S = (
    r"\bCSimp(?:\s*\.\s*ext(?:\s*\.\s*ext)?)?(?:\s*\))*"
    r"\s*\.\s*(?:add(?:LocalEntry|ScopedEntry|Entry|Core)?|modifyState|setState)\b"
    r"|\b(?:externAttr|implementedByAttr)(?:\s*\.\s*ext)?(?:\s*\))*"
    r"\s*\.\s*(?:setParam|addEntry|modifyState|setState)\b"
    r"|\bAttribute\s*\.\s*add\b"
    r"|\b(?:Simple)?ScopedEnvExtension\s*\.\s*(?:addLocalEntry|addLocal|addScopedEntry|addEntry|addCore|modifyState|setState)\b"
    r"|\bMapDeclarationExtension\s*\.\s*insert\b"
    r"|\bPersistentEnvExtension\s*\.\s*(?:addEntry|setState|modifyState)\b"
    r"|\b(?:Lean\s*\.\s*)?IR\s*\.\s*(?:addDecl|declMapExt|compile|toIR)\b|\bdeclMapExt\b"
    r"|\bDecl\s*\.\s*save\b|\bgetLocalImpureDecl\?(?![A-Za-z0-9_'])"
    r"|\b(?:LCNF\s*\.\s*)?(?:baseExt|monoExt)\s*\.\s*(?:addEntry|modifyState|setState)\b"
    r"|\b(?:to)?EnvExtension\s*\.\s*(?:modifyState|setState)\b"
    r"|\bKVMap\s*\.\s*(?:setBool|insert|set)\b|\bOptions\s*\.\s*setBool\b"
    r"|\.\s*setBool(?=\s+(?!\s|`(?:pp|trace)\.))")
ATTR_OVERRIDE_PRE_RE = re.compile(r"\b(?:extern|implemented_by|csimp)\b")
AXIOM_DECL_CTOR_RE = re.compile(r"(?<![A-Za-z0-9_'])axiomDecl(?![A-Za-z0-9_'])")
AXIOM_BYPASS_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:axiomInfo|AxiomVal|addDeclWithoutChecking|elabAxiom)(?![A-Za-z0-9_'])"
)
REPO_P03_PRE_RE = re.compile(
    r"\b(?:axiom|sorryAx|mkSorry|evalNativeDecide|elabAxiom)\b"
    rf"|{NATIVE_CFG_PRE_RE_S}"
)
REPO_P03_TOK_RE = BannedTokenScanner(
    re.compile(
        r"(?<!«)\baxiom\b"
        rf"|\b(?:{REPO_P03_CORE_WORDS_S})\b"
        rf"|{PROG_OVERRIDE_RE_S}"
        r"|@\[[^\]]*\bcsimp\b|\battribute\s*\[[^\]]*\b(?:extern|implemented_by|csimp)\b"
        rf"|{NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
)
BANNED_TOKEN_RE = BannedTokenScanner(
    re.compile(
        rf"\b(?:{BANNED_TOKEN_CORE_WORDS_S})\b"
        rf"|{PROG_OVERRIDE_RE_S}"
        r"|@\[[^\]]*\bcsimp\b|\battribute\s*\[[^\]]*\b(?:implemented_by|extern|csimp)\b"
        rf"|{NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
)
BANNED_ATTR_RE = re.compile(
    r"(?:@|\battribute\s*)\[[^\]]*(?:\b|«)(?:implemented_by|extern|csimp)(?:\b|»)",
    re.DOTALL,
)
EXTERN_C_INLINE_POLYFILL_ALLOWLIST: frozenset[str] = frozenset(
    {"LeanQbe/T/FastInterp/ByteArrayLE.lean"}
)
EXTERN_C_INLINE_FFI_ALLOWLIST: frozenset[str] = frozenset(
    {
        "native/LeanQbeNative.lean",
        "bv_decide_qbe/BvDecideQbePlugin.lean",
    }
)
_ATTR_BLOCK_RE = re.compile(r"@\[[^\]]*\]")
_EXTERN_C_INLINE_ATTR_RE = re.compile(
    r'^@\[(?:\s*(?:expose|inline)\s*,)*\s*extern\s+c\s+inline\s+""'
    r'(?:\s*,\s*(?:expose|inline))*\s*\]$'
)
_POLYFILL_OPAQUE_RE = re.compile(r"\bopaque\b")
_SINGLE_IMPORT_LINE_RE = re.compile(
    rf"^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+{_MOD_IDENT_RE_S}$"
)
LONG_LINE_ALLOWLIST: frozenset[str] = frozenset({"examples/wordloop/WordLoop.lean"})
BANNED_TOKEN_ALLOWLIST: Mapping[str, frozenset[str]] = {
    "examples/wordloop/WordLoopExec.lean": frozenset({"native_decide"}),
    "LeanQbeTest/T/Std3GuardTest.lean": frozenset(
        {
            "setImplementedBy",
            "externAttr.setParam",
            "nativeEqTrue",
            "addSimpleGroundDecl",
            "rawReference",
            "saveImpureDeclCore",
            "impureExt",
            "markNoConfusion",
            "noConfusionExt",
            "markSparseCasesOn",
        }
    ),
    "LeanQbeTest/T/SoundnessP0TcbGuardTest.lean": frozenset(
        {"CSimp.add", "externAttr.setParam"}
    ),
    "attest/Test/AttestTest.lean": frozenset(
        {"setImplementedBy", "CSimp.add", "skipKernelTC"}
    ),
    "LeanQbe/T/AsmV2/ImageCheckElabCore.lean": frozenset({"setDeclMeta"}),
    "LeanQbe/T/LeanLCNF/BasicElab.lean": frozenset({"getLocalImpureDecl?"}),
    "LeanQbe/T/LeanLCNF/C0ExternElab.lean": frozenset({"getLocalImpureDecl?"}),
    "LeanQbe/T/LeanLCNF/Splice.lean": frozenset({"markMeta", "setDeclMeta"}),
    "bv_decide_qbe/BvDecideQbeTest/UnitTest.lean": frozenset({"addDeclCore"}),
    "tier1/Bench/GrindCheckers/Common/MetaBench.lean": frozenset({"addDeclCore"}),
    "tier1/Examples/PolyDenote/bench/Bench.lean": frozenset({"addDeclCore"}),
}
SKIP_KERNEL_TC_READONLY_FILES: frozenset[str] = frozenset(
    {
        "LeanQbe/T/Native/Std3GuardElab.lean",
        "attest/LeanQbeAttest.lean",
    }
)
DECL_MAP_EXT_READONLY_FILES: frozenset[str] = frozenset(
    {
        "LeanQbe/T/Native/Std3GuardElab.lean",
        "LeanQbe/T/Native/Std3GuardCInit.lean",
        "scripts/AuditAxiomsIR.lean",
        "scripts/AuditAxiomsCInit.lean",
        "tier1/Bao1xNetlist/JitCecCore.lean",
    }
)
LCNF_EXT_TCB_FILES: frozenset[str] = frozenset(
    {
        "LeanQbe/T/Native/Std3GuardElab.lean",
        "LeanQbe/T/Native/Std3GuardCInit.lean",
        "scripts/AuditAxioms.lean",
        "scripts/AuditAxiomsIR.lean",
        "scripts/AuditAxiomsC.lean",
        "scripts/AuditAxiomsCInit.lean",
    }
)
LCNF_JIT_CEC_AUDIT_FILES: frozenset[str] = frozenset(
    {
        "tier1/Bao1xNetlist/JitCecCore.lean",
    }
)
LCNF_JIT_CEC_AUDIT_TOKENS: frozenset[str] = frozenset(
    {
        "builtinPassManager",
        "closedTermCacheExt",
        "declMetaExt",
        "functionSummariesExt",
        "impureExt",
        "impureSigExt",
        "metaExt",
    }
)
LCNF_EXT_TCB_TOKENS: frozenset[str] = frozenset(
    {
        "impureExt",
        "closedTermCacheExt",
        "impureSigExt",
        "declOrderExt",
        "metaExt",
        "declMetaExt",
        "passManagerExt",
        "builtinPassManager",
        "postponedCompileDeclsExt",
        "functionSummariesExt",
        "noConfusionExt",
        "sparseCasesOnExt",
        "sparseCasesOnInfoExt",
        "IR.toIR",
        "SimpleGroundArg",
        "rawReference",
        "toEnvExtension.setState",
        "toEnvExtension.modifyState",
        "EnvExtension.setState",
        "EnvExtension.modifyState",
    }
)
LCNF_SNAP_RESTORE_FILES: frozenset[str] = frozenset(
    {
        "LeanQbe/T/Examples/Quartz/Elab/PackageElab.lean",
        "LeanQbe/T/Examples/Quartz/Elab/StructElab.lean",
        "LeanQbe/T/Frontend/C0/BlobElab.lean",
        "LeanQbe/T/Frontend/C0/ConstTableElab.lean",
    }
)
_LCNF_BM_MUT_RE = re.compile(
    r"^(?:LCNF\s*\.\s*)?(?:baseExt|monoExt)\s*\.\s*(?:addEntry|modifyState|setState)$"
)
_LCNF_SNAP_SET_RE = re.compile(r"^LCNF\s*\.\s*(?:baseExt|monoExt)\s*\.\s*setState$")
_READONLY_GET_RE = re.compile(r"\.get(?![A-Za-z0-9_'])")
_READONLY_DECL_MAP_RE = re.compile(
    r"\s*\.\s*(?:getModule(?:IR)?Entries|getState)(?![A-Za-z0-9_'])"
)
_SAFE_ADD_DECL_CORE_CALL_RE = re.compile(
    r"\.addDeclCore\s+\d+\s+\d+\s+[A-Za-z_][A-Za-z0-9_']*\s+none(?=\s*(?:\)|with\b))"
)
DYNAMIC_SET_BOOL_TEST_ALLOWLIST: frozenset[str] = frozenset(
    {
        "LeanQbeTest/T/SoundnessP0TcbGuardTest.lean",
        "LeanQbeTest/T/Std3GuardTest.lean",
        "attest/Test/AttestCommon.lean",
        "attest/Test/AttestInterpTest.lean",
        "attest/Test/AttestTest.lean",
    }
)
SORRY_AX_NEGATIVE_TEST_ALLOWLIST: frozenset[str] = frozenset(
    {
        "attest/Test/AttestTest.lean",
        "attest/Test/AttestInterpTest.lean",
        "attest/Test/AttestCommon.lean",
    }
)
UNSAFE_ALLOWLIST: frozenset[str] = frozenset({"examples/wordloop/WordLoopExec.lean"})
AXIOM_DECL_RE = re.compile(r"(?<!«)\baxiom\b")
BAD_IMPORT_ALL_RE = re.compile(
    r"^\s*(?:public\s+(?:meta\s+)?import\s+all\b"
    r"|(?:meta\s+)?import\s+all\s+LeanQbe\b)"
)
ANY_IMPORT_ALL_RE = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+all\b")
CONFLICT_RE = re.compile(r"^(?:<{7}|={7}|>{7})(?: |$)")
EXPOSE_ATTR_RE = re.compile(r"@\[[^\]]*\bexpose\b[^\]]*\]")
ANY_ATTR_RE = re.compile(r"@\[[^\]]*\]")
THM_DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|local|scoped|"
    r"meta|nonrec)\s+)*(?:theorem|lemma)\b(?:\s+([^\s:({\[<\"|]+))?"
)
DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|example|structure|inductive|class|"
    r"opaque|macro|macro_rules|elab|elab_rules)\b(?:\s+([^\s:({\[<\"|]+))?"
)
MODIFIER_ONLY_RE = re.compile(
    r"^(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|unsafe|"
    r"partial|local|scoped|meta|nonrec)(?:\s+|$))+$"
)
NS_OPEN_RE = re.compile(r"^namespace\s+(\S+)")
SEC_OPEN_RE = re.compile(
    r"^(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable)\s+)*"
    r"section(?:\s+(\S+))?(?:\s|$)"
)
MUTUAL_OPEN_RE = re.compile(r"^mutual(?:\s|$)")
END_SCOPE_RE = re.compile(r"^end(?:\s+(\S+))?(?:\s|$)")
TOP_DECL_RE = re.compile(
    r"^(?:(?:public|private|protected|noncomputable|unsafe|partial|local|"
    r"scoped|meta|nonrec)\s+)*(?:(?:theorem|lemma|def|abbrev|structure|"
    r"inductive|class|instance|axiom|opaque|example|macro|macro_rules|syntax|"
    r"elab|elab_rules|declare_syntax_cat|section|namespace|end|open|variable|"
    r"universe|set_option|attribute|mutual|initialize|builtin_initialize|"
    r"register_simp_attr|deriving|export|notation|infix|infixl|infixr|"
    r"prefix|postfix|run_cmd|#print|#check|#guard|#eval|#reduce)\b"
    r"|c0_[A-Za-z0-9_]*!(?:\s|$))"
)
_AUDIT_BANNED_PRE_RE = re.compile(
    r"\b(?:sorry|sorryAx|mkSorry|evalNativeDecide|admit|bv_decide|native_decide"
    r"|ofReduceBool|ofReduceNat|trustCompiler|elabAxiom|axiom|opaque|extern|implemented_by)\b"
    rf"|{NATIVE_CFG_PRE_RE_S}"
)
_SPEC_SUSPICIOUS_RE = re.compile(
    rf"{_AUDIT_BANNED_PRE_RE.pattern}"
    r"|\b(?:unsafe|evalExpr|evalConst|evalDecl|addDecl|axiomDecl|axiomInfo|AxiomVal"
    r"|setInterpHook|interpHookRef|tryInterpHook|InterpHook|interpHook|_interp_hook_obs"
    r"|runAttestedWith)\b|\bimport\s+all\b|«"
)
_MULTILINE_NATIVE_CFG_RE = BannedTokenScanner(re.compile(NATIVE_CFG_RE_S, re.MULTILINE))
_MULTILINE_PROG_OVERRIDE_RE = BannedTokenScanner(re.compile(PROG_OVERRIDE_RE_S, re.MULTILINE))
_WEIRD_NEWLINES = ("\r", "\x0b", "\x0c", "\x85", "\u2028", "\u2029")
UNSAFE_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_'.])unsafe(?![A-Za-z0-9_'])")


def is_proof_shard_path(rel_path: str) -> bool:
    """Return True if `rel_path` is a P0-5 `*/Proofs/` (or legacy `*/Proof/`) shard."""
    return rel_path.startswith(PROOF_SHARD_PREFIXES)


def is_allowed_extern_attr(rel_path: str, cleaned_attr: str) -> bool:
    """True when `cleaned_attr` is an allowlisted `@[... extern c inline ""]` attribute."""
    norm = rel_path.lstrip("./")
    return (
        (norm in EXTERN_C_INLINE_POLYFILL_ALLOWLIST or norm in EXTERN_C_INLINE_FFI_ALLOWLIST)
        and bool(_EXTERN_C_INLINE_ATTR_RE.match(cleaned_attr.strip()))
    )


def is_allowed_banned_match(
    rel_path: str,
    text: str,
    m: re.Match[str] | _SpanMatch,
    *,
    extra_allowed: AbstractSet[str] = frozenset(),
    allow_quoted_sorry_ax: bool | None = None,
) -> bool:
    """True when a single banned-token match `m` in `text` is allowlisted for `rel_path`."""
    norm = rel_path.lstrip("./")
    tok = " ".join(m.group(0).split())
    allowed = BANNED_TOKEN_ALLOWLIST.get(norm, frozenset())
    if tok in allowed or tok in extra_allowed:
        if tok == "addDeclCore":
            return (
                m.start() > 0
                and _SAFE_ADD_DECL_CORE_CALL_RE.match(text, m.start() - 1) is not None
            )
        return True
    if tok == ".setBool" and norm in DYNAMIC_SET_BOOL_TEST_ALLOWLIST:
        return True
    if (
        norm in SKIP_KERNEL_TC_READONLY_FILES
        and tok == "skipKernelTC"
        and text[: m.start()].endswith("debug.")
        and _READONLY_GET_RE.match(text, m.end()) is not None
    ):
        return True
    if (
        norm in DECL_MAP_EXT_READONLY_FILES
        and tok.endswith("declMapExt")
        and _READONLY_DECL_MAP_RE.match(text, m.end()) is not None
    ):
        return True
    tok_compact = tok.replace(" ", "")
    if norm in LCNF_EXT_TCB_FILES and (
        tok_compact in LCNF_EXT_TCB_TOKENS or _LCNF_BM_MUT_RE.match(tok) is not None
    ):
        return True
    if norm in LCNF_JIT_CEC_AUDIT_FILES and (
        tok_compact in LCNF_JIT_CEC_AUDIT_TOKENS
        or (
            tok_compact == "toEnvExtension.setState"
            and text[: m.start()].rstrip().endswith("auxDeclCacheExt.")
        )
    ):
        return True
    if norm in LCNF_SNAP_RESTORE_FILES and (
        _LCNF_SNAP_SET_RE.match(tok) is not None
        or (
            tok_compact == "toEnvExtension.setState"
            and text[: m.start()].rstrip().endswith("auxDeclCacheExt.")
        )
    ):
        return True
    use_quoted_sa = (
        norm in SORRY_AX_NEGATIVE_TEST_ALLOWLIST
        if allow_quoted_sorry_ax is None
        else allow_quoted_sorry_ax
    )
    if (
        use_quoted_sa
        and tok == "sorryAx"
        and m.start() > 0
        and text[m.start() - 1] == "`"
    ):
        return True
    return False


def is_allowed_banned_line(rel_path: str, line: str) -> bool:
    """True when every banned token on `line` is allowlisted for `rel_path`."""
    norm = rel_path.lstrip("./")
    if (
        norm not in BANNED_TOKEN_ALLOWLIST
        and norm not in DYNAMIC_SET_BOOL_TEST_ALLOWLIST
        and norm not in SORRY_AX_NEGATIVE_TEST_ALLOWLIST
        and norm not in SKIP_KERNEL_TC_READONLY_FILES
        and norm not in DECL_MAP_EXT_READONLY_FILES
        and norm not in LCNF_EXT_TCB_FILES
        and norm not in LCNF_JIT_CEC_AUDIT_FILES
        and norm not in LCNF_SNAP_RESTORE_FILES
    ):
        return False
    if AXIOM_DECL_RE.search(line):
        return False
    matches = list(BANNED_TOKEN_RE.finditer(line))
    if not matches:
        return False
    return all(is_allowed_banned_match(norm, line, m) for m in matches)


def _pop_scope(scopes: list, end_name: str | None) -> None:
    """Pop matching Lean `namespace`/`section`/`mutual` scope(s) from stack."""
    if not scopes:
        return
    if end_name is not None:
        for pos in range(len(scopes) - 1, -1, -1):
            if scopes[pos][1] == end_name:
                del scopes[pos:]
                return
    scopes.pop()


def audit_lean_source(
    rel_path: str,
    text: str,
    *,
    max_loc: int = DEFAULT_MAX_LOC,
    max_col: int = DEFAULT_MAX_COL,
    max_proof_thm_loc: int = DEFAULT_MAX_PROOF_THM_LOC,
    max_decl_loc: int | None = None,
) -> dict[str, object]:
    """Audit a single `.lean` source string for hygiene and P0-5 rules."""
    eff_max_decl_loc = max_proof_thm_loc if max_decl_loc is None else max_decl_loc
    raw_lines = text.splitlines()
    loc = len(raw_lines)
    over_loc = loc >= max_loc
    long_lines: list[dict[str, object]] = []
    expose_on_thm: list[int] = []
    banned_by_line: dict[int, str] = {}
    bad_import_all: list[int] = []
    import_all_lines: list[int] = []
    total_import_all = 0
    conflicts: list[int] = []

    is_proof_shard = is_proof_shard_path(rel_path)
    is_polyfill = rel_path.lstrip("./") in EXTERN_C_INLINE_POLYFILL_ALLOWLIST
    proof_import_all: list[int] = []
    proof_expose_section: list[dict[str, int]] = []
    proof_long_theorems: list[dict[str, object]] = []
    long_decls: list[dict[str, object]] = []

    _, header_imps = parse_imports_text(text)
    header_all_lines: set[int] = set()
    header_plain_import_lines: set[int] = set()
    for imp in header_imps:
        if imp.comment is None:
            header_plain_import_lines.add(imp.line)
        if not imp.is_all:
            continue
        header_all_lines.add(imp.line)
        import_all_lines.append(imp.line)
        total_import_all += 1
        if is_proof_shard:
            proof_import_all.append(imp.line)
        if imp.is_public or imp.module == "LeanQbe" or imp.module.startswith("LeanQbe."):
            bad_import_all.append(imp.line)

    cleaned, doc_opens, unclosed_err = _scan_lean_lines(text)
    if unclosed_err is not None:
        banned_by_line.setdefault(max(1, loc), unclosed_err)
    if ("@[" in cleaned or "attribute" in cleaned) and (
        "extern" in cleaned or "implemented_by" in cleaned or "csimp" in cleaned
    ):
        for m in BANNED_ATTR_RE.finditer(cleaned):
            full = _ATTR_BLOCK_RE.match(cleaned, m.start())
            if full is not None and is_allowed_extern_attr(rel_path, full.group(0)):
                continue
            lineno = cleaned.count("\n", 0, m.start()) + 1
            banned_by_line.setdefault(lineno, m.group(0).replace("\n", " ")[:120])
    if "native" in cleaned or "decide" in cleaned or "DecideConfig" in cleaned:
        for m in _MULTILINE_NATIVE_CFG_RE.finditer(cleaned):
            lineno = cleaned.count("\n", 0, m.start()) + 1
            banned_by_line.setdefault(lineno, m.group(0).replace("\n", " ")[:120])
    if _AUDIT_BANNED_PRE_RE.search(cleaned):
        for m in _MULTILINE_PROG_OVERRIDE_RE.finditer(cleaned):
            if is_allowed_banned_match(rel_path, cleaned, m):
                continue
            lineno = cleaned.count("\n", 0, m.start()) + 1
            banned_by_line.setdefault(lineno, m.group(0).replace("\n", " ")[:120])

    cleaned_lines = cleaned.splitlines()
    while len(cleaned_lines) < loc:
        cleaned_lines.append("")
    while len(doc_opens) < loc:
        doc_opens.append(False)

    has_banned_pre = bool(_AUDIT_BANNED_PRE_RE.search(cleaned))
    has_import_all = "import" in cleaned and "all" in cleaned
    has_expose_text = "expose" in cleaned

    pending_expose = False
    scopes: list[tuple[str, str | None, bool, int]] = []
    flagged_expose_secs: set[int] = set()
    in_decl: tuple[str, str, str, int, int] | None = None
    last_decl_code_ln = 0

    def _flush_decl() -> None:
        nonlocal in_decl
        if in_decl is None:
            return
        decl_kind, decl_name, decl_ns, decl_start, _ = in_decl
        span = last_decl_code_ln - decl_start + 1
        if span > eff_max_decl_loc:
            long_decls.append(
                {
                    "kind": decl_kind,
                    "name": decl_name,
                    "ns": decl_ns,
                    "start_line": decl_start,
                    "end_line": last_decl_code_ln,
                    "lines": span,
                }
            )
        if (
            is_proof_shard
            and decl_kind in ("theorem", "lemma")
            and span > max_proof_thm_loc
        ):
            proof_long_theorems.append(
                {
                    "name": decl_name,
                    "start_line": decl_start,
                    "end_line": last_decl_code_ln,
                    "lines": span,
                }
            )
        in_decl = None

    for idx, raw in enumerate(raw_lines, 1):
        if raw and raw[0] in "<=>" and CONFLICT_RE.match(raw):
            conflicts.append(idx)
        if len(raw) > max_col and not (
            idx in header_plain_import_lines and _SINGLE_IMPORT_LINE_RE.match(raw)
        ):
            long_lines.append({"line": idx, "cols": len(raw)})

        raw_clean = cleaned_lines[idx - 1]
        code = raw_clean.strip()
        if not code:
            if in_decl is not None and doc_opens[idx - 1]:
                indent = 0 if (not raw or not raw[0].isspace()) else len(raw) - len(raw.lstrip())
                if indent <= in_decl[4]:
                    _flush_decl()
            continue

        indent = 0 if not raw[0].isspace() else len(raw) - len(raw.lstrip())
        is_doc_start = doc_opens[idx - 1]
        without_attrs = ANY_ATTR_RE.sub("", code).strip() if "@[" in code else code

        if in_decl is not None:
            decl_indent = in_decl[4]
            if indent <= decl_indent and (
                is_doc_start
                or code.startswith("@[")
                or (without_attrs and TOP_DECL_RE.match(without_attrs))
            ):
                _flush_decl()

        if has_import_all and idx not in header_all_lines and "import" in code and "all" in code:
            if BAD_IMPORT_ALL_RE.match(code):
                bad_import_all.append(idx)
            if ANY_IMPORT_ALL_RE.match(code):
                import_all_lines.append(idx)
                total_import_all += 1
                if is_proof_shard:
                    proof_import_all.append(idx)
        if has_banned_pre and (
            BANNED_TOKEN_RE.search(code)
            or AXIOM_DECL_RE.search(code)
            or (is_polyfill and _POLYFILL_OPAQUE_RE.search(code))
        ):
            banned_by_line.setdefault(idx, code[:120])

        has_expose = has_expose_text and ("expose" in code) and bool(EXPOSE_ATTR_RE.search(code))

        if in_decl is None:
            m_ns = NS_OPEN_RE.match(code) if code.startswith("namespace") else None
            m_sec = SEC_OPEN_RE.match(code) if "section" in code else None
            if m_ns:
                scopes.append(("ns", m_ns.group(1), False, idx))
            elif code.startswith("mutual") and MUTUAL_OPEN_RE.match(code):
                scopes.append(("mutual", None, False, idx))
            elif m_sec:
                sec_expose = has_expose or pending_expose
                scopes.append(("sec", m_sec.group(1), sec_expose, idx))
                pending_expose = False
            elif code.startswith("end"):
                m_end = END_SCOPE_RE.match(code)
                if m_end:
                    _pop_scope(scopes, m_end.group(1))

            m_decl = DECL_RE.match(without_attrs)
            is_thm = bool(m_decl and m_decl.group(1) in ("theorem", "lemma"))
            if is_thm:
                if has_expose or pending_expose:
                    expose_on_thm.append(idx)
                pending_expose = False
                if is_proof_shard:
                    for kind, _sname, sec_exp, sec_ln in scopes:
                        if kind == "sec" and sec_exp and sec_ln not in flagged_expose_secs:
                            flagged_expose_secs.add(sec_ln)
                            proof_expose_section.append(
                                {"section_line": sec_ln, "theorem_line": idx}
                            )
            else:
                if has_expose:
                    pending_expose = (
                        not m_sec
                        and (not without_attrs or bool(MODIFIER_ONLY_RE.match(without_attrs)))
                    )
                elif pending_expose:
                    if not (not without_attrs or MODIFIER_ONLY_RE.match(without_attrs)):
                        pending_expose = False

            if m_decl:
                ns_prefix = ".".join(
                    sname for skind, sname, _, _ in scopes if skind == "ns" and sname
                )
                in_decl = (
                    m_decl.group(1),
                    m_decl.group(2) or "<anon>",
                    ns_prefix,
                    idx,
                    indent,
                )
                last_decl_code_ln = idx
        else:
            if has_expose:
                is_sec = bool(SEC_OPEN_RE.match(code)) if "section" in code else False
                pending_expose = (
                    not is_sec
                    and (not without_attrs or bool(MODIFIER_ONLY_RE.match(without_attrs)))
                )
            elif pending_expose:
                if not (not without_attrs or MODIFIER_ONLY_RE.match(without_attrs)):
                    pending_expose = False
            last_decl_code_ln = idx

    _flush_decl()

    banned_hits = [
        {"line": ln, "text": banned_by_line[ln]} for ln in sorted(banned_by_line)
    ]
    return {
        "file": rel_path,
        "loc": loc,
        "over_loc": over_loc,
        "long_lines": long_lines,
        "expose_on_thm": expose_on_thm,
        "banned_hits": banned_hits,
        "bad_import_all": bad_import_all,
        "import_all_lines": import_all_lines,
        "total_import_all": total_import_all,
        "conflicts": conflicts,
        "proof_import_all": proof_import_all,
        "proof_expose_section": proof_expose_section,
        "proof_long_theorems": proof_long_theorems,
        "long_decls": long_decls,
    }


def collect_hygiene_violations(
    rel_path: str,
    rep: Mapping[str, object],
    *,
    base_loc: int | None = None,
    changed_lines: AbstractSet[int] | None = None,
    base_long_decls: Mapping[tuple[str, str, str], int] | None = None,
    max_loc: int = DEFAULT_MAX_LOC,
    max_col: int = DEFAULT_MAX_COL,
    max_proof_thm_loc: int = DEFAULT_MAX_PROOF_THM_LOC,
    max_decl_loc: int | None = None,
    first_long_line_only: bool = False,
    banned_label: str = "forbidden token",
    ban_all_import_all: bool = False,
    import_all_allowlist: AbstractSet[str] = frozenset(),
) -> list[str]:
    """Format static hygiene violations from an `audit_lean_source` report."""
    eff_max_decl = max_proof_thm_loc if max_decl_loc is None else max_decl_loc
    errs: list[str] = []
    loc = int(rep["loc"])  # type: ignore[arg-type]
    if rep["over_loc"]:
        if base_loc is not None and base_loc >= max_loc:
            if loc > base_loc:
                errs.append(
                    f"{rel_path}: grandfathered file grew {base_loc} -> {loc} LOC (>= {max_loc})"
                )
        else:
            errs.append(f"{rel_path}: {loc} LOC >= {max_loc}")

    long_lines: list[dict[str, object]] = rep["long_lines"]  # type: ignore[assignment]
    if rel_path in LONG_LINE_ALLOWLIST:
        long_lines = []
    if changed_lines is not None and not is_proof_shard_path(rel_path):
        active_long_lines = [
            ln_info for ln_info in long_lines if int(ln_info["line"]) in changed_lines
        ]
    else:
        active_long_lines = long_lines
    for ln_info in (active_long_lines[:1] if first_long_line_only else active_long_lines):
        errs.append(f"{rel_path}:{ln_info['line']}: line width {ln_info['cols']} > {max_col}")

    errs.extend(
        f"{rel_path}:{ln}: merge conflict marker"
        for ln in rep["conflicts"]  # type: ignore[attr-defined]
    )
    bad_all: list[int] = rep["bad_import_all"]  # type: ignore[assignment]
    proof_all: list[int] = rep["proof_import_all"]  # type: ignore[assignment]
    errs.extend(f"{rel_path}:{ln}: forbidden `import all`" for ln in bad_all)
    errs.extend(
        f"{rel_path}:{ln}: forbidden `import all` in Proof/ shard"
        for ln in proof_all if ln not in bad_all
    )
    if ban_all_import_all and rel_path not in import_all_allowlist:
        flagged_all = set(bad_all) | set(proof_all)
        all_lines: list[int] = rep.get("import_all_lines", [])  # type: ignore[assignment]
        errs.extend(
            f"{rel_path}:{ln}: forbidden `import all` (M5 repo-wide ban)"
            for ln in all_lines if ln not in flagged_all
        )
    errs.extend(
        f"{rel_path}:{hit['line']}: {banned_label} in `{hit['text']}`"
        for hit in rep["banned_hits"]  # type: ignore[attr-defined]
        if not is_allowed_banned_line(rel_path, str(hit["text"]))
    )
    errs.extend(
        f"{rel_path}:{ln}: @[expose] on theorem/lemma"
        for ln in rep["expose_on_thm"]  # type: ignore[attr-defined]
    )
    errs.extend(
        f"{rel_path}:{s['theorem_line']}: theorem/lemma inside file-level "
        f"`@[expose] public section` (line {s['section_line']})"
        for s in rep["proof_expose_section"]  # type: ignore[attr-defined]
    )

    raw_long_decls = rep.get("long_decls")
    if raw_long_decls is not None:
        is_proof_shard = is_proof_shard_path(rel_path)
        for d in raw_long_decls:  # type: ignore[attr-defined]
            d_kind = str(d["kind"])
            d_name = str(d["name"])
            d_ns = str(d.get("ns", ""))
            d_start = int(d["start_line"])
            d_end = int(d["end_line"])
            d_lines = int(d["lines"])
            if not is_proof_shard and changed_lines is not None:
                if not any(d_start <= ln <= d_end for ln in changed_lines):
                    continue
                key = (d_ns, d_kind, d_name)
                if (
                    base_long_decls is not None
                    and d_name != "<anon>"
                    and key in base_long_decls
                    and base_long_decls[key] > eff_max_decl
                ):
                    if d_lines > base_long_decls[key]:
                        errs.append(
                            f"{rel_path}:{d_start}: grandfathered {d_kind} `{d_name}` "
                            f"grew {base_long_decls[key]} -> {d_lines} lines "
                            f"(> {eff_max_decl})"
                        )
                    continue
            errs.append(
                f"{rel_path}:{d_start}: {d_kind} `{d_name}` is "
                f"{d_lines} lines > {eff_max_decl} (L{d_start}-L{d_end})"
            )
    else:
        errs.extend(
            f"{rel_path}:{t['start_line']}: theorem `{t['name']}` is "
            f"{t['lines']} lines > {max_proof_thm_loc} (L{t['start_line']}-L{t['end_line']})"
            for t in rep["proof_long_theorems"]  # type: ignore[attr-defined]
        )
    return errs


def _non_proof_code_lines(text: str) -> list[str]:
    """Return non-empty cleaned lines outside `theorem`/`lemma` proof bodies (after `:=`)."""
    raw_lines = text.splitlines()
    cleaned, doc_opens = _strip_lean_lines(text)
    cleaned_lines = cleaned.splitlines()
    while len(cleaned_lines) < len(raw_lines):
        cleaned_lines.append("")
    while len(doc_opens) < len(raw_lines):
        doc_opens.append(False)

    out: list[str] = []
    in_thm: tuple[int, bool] | None = None

    for idx, raw in enumerate(raw_lines):
        code = cleaned_lines[idx].strip()
        indent = len(raw) - len(raw.lstrip())
        is_doc_start = doc_opens[idx]
        without_attrs = ANY_ATTR_RE.sub("", code).strip() if code else ""

        if in_thm is not None:
            decl_indent, _ = in_thm
            if indent <= decl_indent and (
                is_doc_start
                or code.startswith("@[")
                or (without_attrs and TOP_DECL_RE.match(without_attrs))
            ):
                in_thm = None

        if not code:
            continue

        if in_thm is None:
            m_decl = DECL_RE.match(without_attrs)
            if m_decl and m_decl.group(1) in ("theorem", "lemma"):
                if ":=" in code:
                    sig_prefix = code.split(":=", 1)[0].rstrip()
                    out.append(f"{sig_prefix} :=")
                    in_thm = (indent, True)
                else:
                    out.append(code)
                    in_thm = (indent, False)
            else:
                out.append(code)
        else:
            decl_indent, seen_assign = in_thm
            if not seen_assign:
                if ":=" in code:
                    sig_prefix = code.split(":=", 1)[0].rstrip()
                    out.append(f"{sig_prefix} :=")
                    in_thm = (decl_indent, True)
                else:
                    out.append(code)
    return out


def classify_lean_diff_edit_kind(base_text: str, head_text: str) -> str:
    """Conservatively classify a `.lean` edit as `'proof'` or `'olean'`.

    Returns `'proof'` ONLY when both versions are `module` files with identical
    import headers and identical cleaned code outside `theorem`/`lemma` proof
    bodies (comments, docstrings, whitespace, or proof-body-only changes).
    """
    base_mod, base_imps = parse_imports_text(base_text)
    head_mod, head_imps = parse_imports_text(head_text)
    if not (base_mod and head_mod):
        return "olean"
    base_sig = [(i.module, i.is_public, i.is_meta, i.is_all) for i in base_imps]
    head_sig = [(i.module, i.is_public, i.is_meta, i.is_all) for i in head_imps]
    if base_sig != head_sig:
        return "olean"
    if _non_proof_code_lines(base_text) == _non_proof_code_lines(head_text):
        return "proof"
    return "olean"
