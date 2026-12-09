#!/usr/bin/env bash
# Quality and TCB gate for the zero-dependency `native/` package (`leanqbe_native`) and for the
# attestation hook package `attest/` (`leanqbe_attest`), the only code that mints observation
# axioms.
# Usage: native/check.sh [--static-only | --dynamic-only | --full]
set -euo pipefail

NATIVE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$NATIVE_DIR/.." && pwd)"
STATIC_ONLY=0
DYNAMIC_ONLY=0

while [ $# -gt 0 ]; do
  case "$1" in
    --static-only)
      STATIC_ONLY=1
      shift
      ;;
    --dynamic-only|--dynamic)
      DYNAMIC_ONLY=1
      shift
      ;;
    --full)
      STATIC_ONLY=0
      DYNAMIC_ONLY=0
      shift
      ;;
    -h|--help)
      echo "Usage: native/check.sh [--static-only | --dynamic-only | --full]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

if [ "$STATIC_ONLY" -eq 1 ] && [ "$DYNAMIC_ONLY" -eq 1 ]; then
  echo "ERROR: --static-only and --dynamic-only are mutually exclusive" >&2
  exit 2
fi

if [ "$DYNAMIC_ONLY" -eq 0 ]; then
echo "== native/check: 1. static TCB, Init-only, C cap (<=40L), import-all, attest-hook & ExecConfigElab guard =="
timeout 30 python3 -B - "$REPO_ROOT" "$NATIVE_DIR" <<'PY'
import re
import subprocess
import sys
from pathlib import Path

repo_root = Path(sys.argv[1]).resolve()
native_dir = Path(sys.argv[2]).resolve()
native_mod = native_dir / "LeanQbeNative.lean"

errs: list[str] = []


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
_MOD_IDENT_RE_S = rf"{_IDENT_PART_RE_S}(?:\.{_IDENT_PART_RE_S})*"
_HDR_MOD_TOKEN_RE = re.compile(_MOD_IDENT_RE_S)
_IDENT_FIRST_CH_RE = re.compile(rf"^{_IDENT_FIRST_RE_S}$")
_IDENT_REST_CH_RE = re.compile(rf"^{_IDENT_REST_RE_S}$")
_COMMENT_DELIM_RE = re.compile(r"/-|-/")
_GUILLEMET_SANITIZE_RE = re.compile(r'["\'/{}\-\\]')
_DECIDE_CFG_RE_S = (
    r"\bdecide\b(?:\s+[+-](?:«[^»\n]+»|\w+)"
    r"|\s*\(\s*«?(?:kernel|native|zetaReduce|revert|config)»?\s*:=(?:[^()]|\([^()]*\))*\))*"
    r"\s*\(\s*«?config»?\s*:="
)
_NATIVE_CFG_RE_S = (
    r"\+(?:native\b|«native»)|(?:^[ \t]*|(?:[({,;]|with\b)\s*)«?native»?\s*:="
    rf"|{_DECIDE_CFG_RE_S}|«decide»|(?:«DecideConfig»|\bDecideConfig\b)"
)


def _normalize_mod_ident(raw_mod: str) -> str:
    return raw_mod.replace("«", "").replace("»", "") if "«" in raw_mod else raw_mod


def _scan_lean(
    src: str, *, keep_strings: bool = False, track_states: bool = False
) -> tuple[str, list[tuple[int, bool]], str | None]:
    """Lex Lean 4 comments, normal/raw/interpolated strings, guillemets, and char literals."""
    out: list[str] = []
    states: list[tuple[int, bool]] = [(0, False)]
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    in_interp_str = False
    prev_bang_ident = False
    cur_tok = ""
    interp_braces: list[int] = []

    def _emit_span(a: int, b: int, *, emit_text: bool, in_lit: bool) -> None:
        if b <= a:
            return
        chunk = src[a:b]
        nl = chunk.count("\n")
        if emit_text:
            out.append(chunk)
        elif nl:
            out.append("\n" * nl)
        if track_states and nl:
            states.extend([(depth, in_lit)] * nl)

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
                if track_states:
                    states.append((depth, bool(interp_braces)))
            i += 1
            continue

        if in_str:
            if ch == "\\" and i + 1 < n:
                if keep_strings:
                    out.append(src[i : i + 2])
                elif nxt == "\n":
                    out.append("\n")
                if track_states and nxt == "\n":
                    states.append((0, True))
                i += 2
                continue
            if ch == '"':
                if keep_strings:
                    out.append('"')
                in_str = False
                prev_bang_ident = False
                cur_tok = ""
                i += 1
                continue
            if keep_strings:
                out.append(ch)
            elif ch == "\n":
                out.append("\n")
            if track_states and ch == "\n":
                states.append((0, True))
            i += 1
            continue

        if in_interp_str:
            if ch == "\\" and i + 1 < n:
                if keep_strings:
                    out.append(src[i : i + 2])
                elif nxt == "\n":
                    out.append("\n")
                if track_states and nxt == "\n":
                    states.append((0, True))
                i += 2
                continue
            if ch == '"':
                if keep_strings:
                    out.append('"')
                in_interp_str = False
                prev_bang_ident = False
                cur_tok = ""
                i += 1
                continue
            if ch == "{":
                out.append("{" if keep_strings else " {")
                interp_braces.append(1)
                in_interp_str = False
                prev_bang_ident = False
                cur_tok = ""
                i += 1
                continue
            if keep_strings:
                out.append(ch)
            elif ch == "\n":
                out.append("\n")
            if track_states and ch == "\n":
                states.append((0, True))
            i += 1
            continue

        if ch == "-" and nxt == "-":
            cur_tok = ""
            nl_pos = src.find("\n", i + 2)
            if nl_pos == -1:
                break
            i = nl_pos
            continue

        if ch == "/" and nxt == "-":
            cur_tok = ""
            depth = 1
            i += 2
            continue

        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'!?")):
            h = i + 1
            while h < n and src[h] == "#":
                h += 1
            if h < n and src[h] == '"':
                prev_bang_ident = False
                cur_tok = ""
                n_hashes = h - (i + 1)
                close_delim = '"' + ("#" * n_hashes)
                end_pos = src.find(close_delim, h + 1)
                if end_pos == -1:
                    if keep_strings:
                        _emit_span(i, n, emit_text=True, in_lit=True)
                    else:
                        out.append('""')
                        _emit_span(h + 1, n, emit_text=False, in_lit=True)
                    in_str = True
                    break
                end_after = end_pos + 1 + n_hashes
                if keep_strings:
                    _emit_span(i, end_pos, emit_text=True, in_lit=True)
                    out.append(src[end_pos:end_after])
                else:
                    out.append('""')
                    _emit_span(h + 1, end_pos, emit_text=False, in_lit=True)
                i = end_after
                continue

        if ch == '"':
            if prev_bang_ident:
                in_interp_str = True
                out.append('"' if keep_strings else '""')
            else:
                in_str = True
                out.append('"' if keep_strings else '""')
            prev_bang_ident = False
            cur_tok = ""
            i += 1
            continue

        if ch == "«":
            prev_bang_ident = False
            cur_tok = ""
            end_g = src.find("»", i + 1)
            if end_g == -1:
                out.append("«")
                i += 1
                continue
            if keep_strings:
                _emit_span(i, end_g, emit_text=True, in_lit=True)
                out.append("»")
            else:
                inner = src[i + 1 : end_g]
                nl_cnt = inner.count("\n")
                if track_states and nl_cnt:
                    states.extend([(0, True)] * nl_cnt)
                out.append("«" + _GUILLEMET_SANITIZE_RE.sub("_", inner) + "»")
            i = end_g + 1
            continue

        if interp_braces:
            if ch == "{":
                prev_bang_ident = False
                cur_tok = ""
                interp_braces[-1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                prev_bang_ident = False
                cur_tok = ""
                interp_braces[-1] -= 1
                if interp_braces[-1] == 0:
                    interp_braces.pop()
                    out.append("}" if keep_strings else '} ""')
                    in_interp_str = True
                else:
                    out.append("}")
                i += 1
                continue

        if ch == "'":
            if i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'"):
                if i + 3 < n and nxt == "\\" and src[i + 2] != "\n":
                    j = i + 3
                    while j < n and src[j] != "\n" and src[j] != "'" and j - i < 12:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append(src[i : j + 1] if keep_strings else "''")
                        prev_bang_ident = False
                        cur_tok = ""
                        i = j + 1
                        continue
                elif i + 2 < n and nxt not in ("\\", "\n", "'") and src[i + 2] == "'":
                    out.append(src[i : i + 3] if keep_strings else "''")
                    prev_bang_ident = False
                    cur_tok = ""
                    i += 3
                    continue
            if i > 0 and (
                src[i - 1].isalnum()
                or src[i - 1] in "_'!?."
                or (not src[i - 1].isascii() and _IDENT_REST_CH_RE.match(src[i - 1]))
            ):
                cur_tok += "'"
            else:
                cur_tok = ""
            prev_bang_ident = False
            out.append("'")
            i += 1
            continue

        if ch.isspace():
            cur_tok = ""
        elif ch == "!":
            prev_bang_ident = cur_tok in ("s", "m", "f", "println")
            cur_tok += "!"
        elif (
            "a" <= ch <= "z"
            or "A" <= ch <= "Z"
            or "0" <= ch <= "9"
            or ch in "_?."
            or (
                not ch.isascii()
                and (_IDENT_FIRST_CH_RE.match(ch) or _IDENT_REST_CH_RE.match(ch))
            )
        ):
            cur_tok += ch
            prev_bang_ident = False
        else:
            prev_bang_ident = False
            cur_tok = ""
        out.append(ch)
        if track_states and ch == "\n":
            states.append((0, bool(interp_braces)))
        i += 1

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
    return "".join(out), states, unclosed_err


def strip_comments_only(src: str) -> str:
    """Strip Lean line/block comments while preserving strings and line structure."""
    return _scan_lean(src, keep_strings=True)[0]


def strip_comments_and_strings(src: str) -> str:
    """Strip Lean comments and replace string/char literals, preserving newlines."""
    return _scan_lean(src, keep_strings=False)[0]


def strip_comments_and_strings_checked(src: str) -> tuple[str, str | None]:
    """Strip Lean comments/strings/chars and also return any unclosed EOF lexer error."""
    cleaned, _, unclosed_err = _scan_lean(src, keep_strings=False)
    return cleaned, unclosed_err


def line_start_states(src: str) -> list[tuple[int, bool]]:
    """Return `(block_comment_depth, in_literal_or_interp)` at the start of each 0-indexed line."""
    return _scan_lean(src, keep_strings=False, track_states=True)[1]


def parse_header_imports(src: str) -> list[tuple[int, str, bool, bool, bool]]:
    """Parse Lean 4 header imports `(line, module, is_public, is_meta, is_all)` across lines/comments."""
    uses_module_system = False
    seen_module = False
    seen_prelude = False
    seen_import = False
    imports: list[tuple[int, str, bool, bool, bool]] = []
    depth = 0
    state = 0
    imp_line = 0
    imp_vis: str | None = None
    imp_meta = False

    for lineno, raw_line in enumerate(src.splitlines(), start=1):
        pos = 0
        n = len(raw_line)
        stop = False
        while pos < n:
            if depth > 0:
                m_c = _COMMENT_DELIM_RE.search(raw_line, pos)
                if m_c is None:
                    break
                cpos = m_c.start()
                depth += 1 if raw_line[cpos] == "/" else -1
                pos = cpos + 2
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
            m_tok = _HDR_MOD_TOKEN_RE.match(raw_line, pos)
            if m_tok is None:
                if state in (3, 4):
                    raise ValueError(
                        f"line {lineno}: invalid token after `import`: {raw_line[pos:]!r}"
                    )
                stop = True
                break
            raw_tok = m_tok.group(0)
            pos = m_tok.end()
            if state == 0:
                if raw_tok == "module" and not seen_module and not seen_prelude and not seen_import:
                    uses_module_system = True
                    seen_module = True
                elif raw_tok == "prelude" and not seen_prelude and not seen_import:
                    seen_prelude = True
                elif raw_tok in ("public", "private"):
                    imp_line = lineno
                    imp_vis = raw_tok
                    imp_meta = False
                    state = 1
                elif raw_tok == "meta":
                    imp_line = lineno
                    imp_vis = None
                    imp_meta = True
                    state = 2
                elif raw_tok == "import":
                    imp_line = lineno
                    imp_vis = None
                    imp_meta = False
                    state = 3
                else:
                    stop = True
                    break
            elif state == 1:
                if raw_tok == "meta":
                    imp_meta = True
                    state = 2
                elif raw_tok == "import":
                    state = 3
                else:
                    stop = True
                    break
            elif state == 2:
                if raw_tok == "import":
                    state = 3
                else:
                    stop = True
                    break
            elif state == 3:
                if raw_tok == "all":
                    state = 4
                else:
                    if pos < n and not (
                        raw_line[pos].isspace() or raw_line.startswith(("--", "/-"), pos)
                    ):
                        raise ValueError(
                            f"line {lineno}: unexpected character {raw_line[pos]!r} "
                            f"after import module {raw_tok!r}"
                        )
                    is_pub = (imp_vis == "public") if uses_module_system else (imp_vis != "private")
                    imports.append((imp_line, _normalize_mod_ident(raw_tok), is_pub, imp_meta, False))
                    seen_import = True
                    state = 0
            else:
                if pos < n and not (
                    raw_line[pos].isspace() or raw_line.startswith(("--", "/-"), pos)
                ):
                    raise ValueError(
                        f"line {lineno}: unexpected character {raw_line[pos]!r} "
                        f"after import module {raw_tok!r}"
                    )
                is_pub = (imp_vis == "public") if uses_module_system else (imp_vis != "private")
                imports.append((imp_line, _normalize_mod_ident(raw_tok), is_pub, imp_meta, True))
                seen_import = True
                state = 0
        if stop:
            break
    if state in (3, 4):
        raise ValueError(f"line {imp_line}: incomplete `import` statement at end of header")
    return imports


def _safe_parse_imports(rel_path: str, src: str) -> list[tuple[int, str, bool, bool, bool]]:
    try:
        return parse_header_imports(src)
    except ValueError as exc:
        errs.append(f"{rel_path}: header import parse error ({exc})")
        return []


sorry_ax_test_allow = {
    "attest/Test/AttestTest.lean",
    "attest/Test/AttestInterpTest.lean",
    "attest/Test/AttestInterpX64Test.lean",
    "attest/Test/AttestInterpArm64Test.lean",
}
banned_tok = re.compile(
    r"\b(?:sorry|sorryAx|mkSorry|evalNativeDecide|evalDecideCore|elabDecideConfig"
    r"|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat|trustCompiler|elabAxiom|unsafe)\b"
    rf"|{_NATIVE_CFG_RE_S}",
    re.MULTILINE,
)
axiom_re = re.compile(r"(?<!«)\baxiom\b")
imp_by_re = re.compile(r"@\[[^\]]*\bimplemented_by\b")
any_extern_re = re.compile(r"@\[[^\]]*\bextern\b")
eval_re = re.compile(r"\beval(?:Expr|Const|Decl)")
any_import_all_re = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+all\b")


def _has_banned_tok(rel_path: str, text_chunk: str, pat: re.Pattern[str] = banned_tok) -> bool:
    allow_quoted_sa = rel_path in sorry_ax_test_allow
    for m in pat.finditer(text_chunk):
        if (
            allow_quoted_sa
            and m.group(0) == "sorryAx"
            and m.start() > 0
            and text_chunk[m.start() - 1] == "`"
        ):
            continue
        return True
    return False

extern_count = 0
c_lines = 0

if not native_mod.is_file():
    errs.append(f"missing {native_mod}")
else:
    raw = native_mod.read_text(encoding="utf-8")
    no_comments = strip_comments_only(raw)
    code_only, unclosed_native_main = strip_comments_and_strings_checked(raw)
    if unclosed_native_main is not None:
        errs.append(f"native/LeanQbeNative.lean: {unclosed_native_main}")

    # 1a. Extract all `@[extern ...]` strings, check <= 40 C lines, 0 `%:` digraphs, 0 RC ops,
    # and every @[extern] decl must be `private`.
    extern_re = re.compile(r'@\[extern\s+c\s+inline\s+"((?:\\.|[^"\\])*)"\s*\]', re.DOTALL)
    rc_re = re.compile(r"\b(?:lean_dec|lean_dec_ref|lean_inc|lean_inc_ref|lean_copy_sarray|lean_is_exclusive)\b")
    for m in extern_re.finditer(no_comments):
        extern_count += 1
        c_body = m.group(1)
        lines_in_c = [ln for ln in c_body.splitlines() if ln.strip()]
        c_lines += len(lines_in_c)
        if "%:" in c_body:
            errs.append(f"native/LeanQbeNative.lean: forbidden `%:` digraph in extern #{extern_count}")
        rc_hit = rc_re.search(c_body)
        if rc_hit:
            errs.append(
                f"native/LeanQbeNative.lean: forbidden refcount op `{rc_hit.group(0)}` in extern #{extern_count}"
            )
        after = no_comments[m.end():].lstrip()
        first_tok = after.split(None, 1)[0] if after else ""
        if first_tok != "private":
            errs.append(
                f"native/LeanQbeNative.lean: extern #{extern_count} must be `private` (got `{first_tok}`)"
            )

    all_extern_attrs = len(re.findall(r"@\[[^\]]*\bextern\b", code_only))
    if all_extern_attrs != extern_count:
        errs.append(
            f"native/LeanQbeNative.lean: found {all_extern_attrs} @[extern] attrs, "
            f"expected all {extern_count} to be `@[extern c inline \"...\"]`"
        )
    if c_lines > 40:
        errs.append(f"native/LeanQbeNative.lean: {c_lines} C lines exceeds <= 40 limit")

    # 1b. Toolchain parity with root (when inside full repo).
    root_tc = repo_root / "lean-toolchain"
    nat_tc = native_dir / "lean-toolchain"
    if root_tc.is_file() and nat_tc.is_file():
        if root_tc.read_text(encoding="utf-8").strip() != nat_tc.read_text(encoding="utf-8").strip():
            errs.append("native/lean-toolchain does not match root lean-toolchain")

    # 1c. Imports, token, width, and module-root hygiene across ALL native/**/*.lean files.
    for p in sorted(native_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(repo_root).as_posix()
        rel_nat = p.relative_to(native_dir)
        in_test = rel_nat.parts[0] == "Test"
        if rel_nat.parts[0] in ("LeanQbe", "LeanQbe.lean"):
            errs.append(f"{rel}: forbidden top-level `LeanQbe.*` module in native/ (collides with root LeanQbe)")
        txt = p.read_text(encoding="utf-8")
        for lineno, raw_ln in enumerate(txt.splitlines(), 1):
            if len(raw_ln) > 100:
                errs.append(f"{rel}:{lineno}: line width {len(raw_ln)} > 100")
        for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(rel, txt):
            if is_all:
                errs.append(f"{rel}:{imp_ln}: forbidden `import all {mod}`")
            if not in_test:
                if mod != "Init":
                    errs.append(f"{rel}:{imp_ln}: forbidden import `{mod}` (must import Init only)")
            elif mod not in ("Init", "LeanQbeNative") and not mod.startswith("Test."):
                errs.append(
                    f"{rel}:{imp_ln}: forbidden test import `{mod}` "
                    "(tests may only import Init, LeanQbeNative, or Test.*)"
                )
        cleaned, unclosed_nat = strip_comments_and_strings_checked(txt)
        if unclosed_nat is not None:
            errs.append(f"{rel}: {unclosed_nat}")
        for lineno, ln in enumerate(cleaned.splitlines(), 1):
            if _has_banned_tok(rel, ln) or axiom_re.search(ln) or imp_by_re.search(ln):
                errs.append(f"{rel}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
            if p != native_mod and any_extern_re.search(ln):
                errs.append(f"{rel}:{lineno}: @[extern] only allowed in native/LeanQbeNative.lean")
        if _has_banned_tok(rel, cleaned) and not any(
            _has_banned_tok(rel, ln) for ln in cleaned.splitlines()
        ):
            errs.append(f"{rel}:1: forbidden multi-line native/eval token")

# 2. Repo-wide ban on `import all` targeting `LeanQbeNative`, `LeanQbe.Native*`,
# `LeanQbeAttest`, `LeanQbe.Attest*`, or `LeanQbe.T.Native*` (raw primitives, hook
# caches, and TCB guard internals stay `private`).
def _is_protected_native_or_attest_mod(mod: str) -> bool:
    return (
        mod in ("LeanQbeNative", "LeanQbe.Native", "LeanQbeAttest", "LeanQbe.Attest", "LeanQbe.T.Native")
        or mod.startswith(("LeanQbe.Native.", "LeanQbe.Attest.", "LeanQbe.T.Native."))
    )

# 3. Repo-wide allowlists around the attestation hook `attest/LeanQbeAttest.lean`.
# 3a. `runAttestedWith` (explicit pin table) is defined in the hook and referenced under
# `attest/Test/` only.
# 3b. Files that may construct an axiom declaration (`.axiomDecl`). The hook is the only
# in-process mint site; every other entry is listed explicitly.
attest_rel = "attest/LeanQbeAttest.lean"
axiom_decl_allow = {
    attest_rel,
    # Wave-1 `.so`-path conclusion axioms (outside the in-process consolidation).
    "bv_decide_qbe/BvDecideQbe/FFI.lean",
    # Tests (negative tests declare fake axioms).
    "LeanQbeTest/T/Std3GuardTest.lean",
    "attest/Test/AttestTest.lean",
    "attest/Test/AttestInterpTest.lean",
    # Standalone pedagogical 1-file showcase (mirrors attest/LeanQbeAttest.lean inline for
    # exposition; not a production hook).
    "examples/collatz_onefile/CollatzOneFile.lean",
}
axiom_decl_re = re.compile(r"(?<![A-Za-z0-9_'])axiomDecl(?![A-Za-z0-9_'])")
axiom_decl_seen: set[str] = set()
# 3c. Other routes to an axiom that bypass `.axiomDecl` or the kernel (`ConstantInfo.axiomInfo`,
# `AxiomVal`, `addDeclWithoutChecking`): none anywhere, the hook included. The entries below
# only pattern-match on `.axiomInfo` to inspect existing constants.
axiom_bypass_allow = {
    "LeanQbeTest/T/CompilerCoverageFixture.lean",
    "bv_decide_qbe/BvDecideQbeTest/UnitTest.lean",
}
axiom_bypass_re = re.compile(
    r"(?<![A-Za-z0-9_'])(?:axiomInfo|AxiomVal|addDeclWithoutChecking|elabAxiom)(?![A-Za-z0-9_'])"
)
axiom_bypass_seen: set[str] = set()
repo_p03_pre_re = re.compile(
    r"\b(?:axiom|sorryAx|mkSorry|evalNativeDecide|evalDecideCore|elabDecideConfig"
    r"|DecideConfig|elabAxiom|native|config)\b|«decide»"
)
repo_p03_tok_re = re.compile(
    r"(?<!«)\baxiom\b|\b(?:sorryAx|mkSorry|evalNativeDecide|evalDecideCore|elabDecideConfig|elabAxiom)\b"
    rf"|{_NATIVE_CFG_RE_S}",
    re.MULTILINE,
)
# 3d. B-10 / B-01 permanent seal: arbitrary user-callable `.interp` accelerator hooks
# (`setInterpHook`, `interpHookRef`, `tryInterpHook`, `InterpHook{,Fn}`, `ExecMechanism.interpHook`,
# `_interp_hook_obs`) are forbidden across all `.lean` files repo-wide.
interp_hook_ban_re = re.compile(
    r"\b(?:setInterpHook|interpHookRef|tryInterpHook|InterpHook|InterpHookFn|"
    r"interpHook|_interp_hook_obs)\b"
)
res = subprocess.run(
    ["git", "-C", str(repo_root), "ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.lean"],
    capture_output=True,
    check=False,
)
if res.returncode == 0:
    lean_files = [
        repo_root / b.decode("utf-8")
        for b in res.stdout.split(b"\0")
        if b and b.endswith(b".lean")
    ]
else:
    lean_files = list(repo_root.rglob("*.lean"))

for p in sorted(set(lean_files)):
    if not p.is_file() or ".lake" in p.parts or ".git" in p.parts:
        continue
    rel = p.relative_to(repo_root).as_posix()
    txt = p.read_text(encoding="utf-8")
    if "import" in txt:
        for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(rel, txt):
            if is_all and _is_protected_native_or_attest_mod(mod):
                errs.append(f"{rel}:{imp_ln}: forbidden `import all {mod}`")
    if "runAttestedWith" in txt and rel != attest_rel and not rel.startswith("attest/Test/"):
        errs.append(
            f"{rel}: `runAttestedWith` may be referenced under attest/Test/ only "
            "(use `runAttested`)"
        )
    if "axiomDecl" in txt and axiom_decl_re.search(txt):
        axiom_decl_seen.add(rel)
        if rel not in axiom_decl_allow:
            errs.append(
                f"{rel}: `.axiomDecl` outside the allowlist (observation axioms are minted by "
                f"{attest_rel} only)"
            )
    if ("xiom" in txt or "addDeclWithoutChecking" in txt) and axiom_bypass_re.search(txt):
        axiom_bypass_seen.add(rel)
        if rel not in axiom_bypass_allow:
            errs.append(
                f"{rel}: `axiomInfo` / `AxiomVal` / `addDeclWithoutChecking` outside the "
                "allowlist (axioms are declared through `.axiomDecl` sites only)"
            )
    cleaned_repo: str | None = None
    if not rel.startswith("archive/") and repo_p03_pre_re.search(txt):
        cleaned_repo, unclosed_repo = strip_comments_and_strings_checked(txt)
        if unclosed_repo is not None:
            errs.append(f"{rel}: {unclosed_repo}")
        allow_quoted_sa = rel in sorry_ax_test_allow
        for m_p03 in repo_p03_tok_re.finditer(cleaned_repo):
            tok_p03 = m_p03.group(0)
            if (
                allow_quoted_sa
                and tok_p03 == "sorryAx"
                and m_p03.start() > 0
                and cleaned_repo[m_p03.start() - 1] == "`"
            ):
                continue
            ln_p03 = cleaned_repo.count("\n", 0, m_p03.start()) + 1
            errs.append(f"{rel}:{ln_p03}: forbidden token `{tok_p03}`")
            break
    if "terpHook" in txt or "_interp_hook_obs" in txt:
        if cleaned_repo is not None:
            cleaned = cleaned_repo
        else:
            cleaned, unclosed_hook = strip_comments_and_strings_checked(txt)
            if unclosed_hook is not None:
                errs.append(f"{rel}: {unclosed_hook}")
        m_hook = interp_hook_ban_re.search(cleaned)
        if m_hook:
            errs.append(
                f"{rel}: forbidden sealed `.interp` hook identifier `{m_hook.group(0)}` "
                "(B-10/B-01 hook API removed permanently)"
            )

for what, allow, seen in (
    ("`.axiomDecl`", axiom_decl_allow, axiom_decl_seen),
    ("`axiomInfo`", axiom_bypass_allow, axiom_bypass_seen),
):
    for rel in sorted(allow - seen):
        if (repo_root / rel).is_file():
            errs.append(f"{rel}: stale {what} allowlist entry in native/check.sh (no use left)")

# 4. The hook itself: one trusted file, <= 150 code lines, public APIs only.
attest_dir = repo_root / "attest"
attest_mod = repo_root / attest_rel
attest_summary = ""
attest_required = attest_dir.is_dir() or (repo_root / "LeanQbe/T/Native/Portable.lean").is_file()
if attest_required and not attest_mod.is_file():
    errs.append(f"missing {attest_rel}")
elif attest_mod.is_file() and native_mod.is_file():
    attest_max_code_lines = 150
    attest_imports = {
        "Lean",
        "LeanQbeNative",
        "LeanQbe.T.Native.Portable",
        "LeanQbe.T.Native.Image",
        "LeanQbe.T.Native.NatBytes",
        "LeanQbe.T.Native.Std3GuardElab",
        "LeanQbe.T.Native.ExecConfig",
        "LeanQbe.T.Native.InterpCodec",
    }
    attest_tc = attest_dir / "lean-toolchain"
    root_tc = repo_root / "lean-toolchain"
    tc_texts = [
        t.read_text(encoding="utf-8").strip() if t.is_file() else None for t in (root_tc, attest_tc)
    ]
    if root_tc.is_file() and tc_texts[0] != tc_texts[1]:
        errs.append("attest/lean-toolchain does not match root lean-toolchain")
    attest_code_lines = 0
    attest_mints = 0
    for p in sorted(attest_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(repo_root).as_posix()
        is_hook = p == attest_mod
        if not is_hook and p.relative_to(attest_dir).parts[0] != "Test":
            errs.append(f"{rel}: attest/ holds one trusted file ({attest_rel}) plus attest/Test/")
        txt = p.read_text(encoding="utf-8")
        for lineno, raw_ln in enumerate(txt.splitlines(), 1):
            if len(raw_ln) > 100:
                errs.append(f"{rel}:{lineno}: line width {len(raw_ln)} > 100")
        if is_hook:
            attest_code_lines = sum(1 for ln in strip_comments_only(txt).splitlines() if ln.strip())
            for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(rel, txt):
                if is_all:
                    errs.append(f"{rel}:{imp_ln}: forbidden `import all` in the hook")
                if mod not in attest_imports:
                    errs.append(
                        f"{rel}:{imp_ln}: forbidden import `{mod}` "
                        f"(the hook imports only {sorted(attest_imports)})"
                    )
        att_cleaned, unclosed_att = strip_comments_and_strings_checked(txt)
        if unclosed_att is not None:
            errs.append(f"{rel}: {unclosed_att}")
        att_banned_line = False
        for lineno, ln in enumerate(att_cleaned.splitlines(), 1):
            if _has_banned_tok(rel, ln) or axiom_re.search(ln) or imp_by_re.search(ln):
                att_banned_line = True
                errs.append(f"{rel}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
            if any_extern_re.search(ln):
                errs.append(f"{rel}:{lineno}: @[extern] only allowed in native/LeanQbeNative.lean")
            if not is_hook:
                continue
            attest_mints += len(axiom_decl_re.findall(ln))
            if eval_re.search(ln):
                errs.append(f"{rel}:{lineno}: forbidden compiled evaluation in `{ln.strip()[:80]}`")
            if any_import_all_re.match(ln):
                errs.append(f"{rel}:{lineno}: forbidden `import all` in the hook")
        if not att_banned_line and _has_banned_tok(rel, att_cleaned):
            errs.append(f"{rel}: forbidden multi-line native config or token")
    if attest_code_lines > attest_max_code_lines:
        errs.append(
            f"{attest_rel}: {attest_code_lines} code lines exceeds <= {attest_max_code_lines} limit"
        )
    if attest_mints != 1:
        errs.append(
            f"{attest_rel}: expected exactly 1 `.axiomDecl` mint site, found {attest_mints}"
        )
    attest_summary = (
        f"attest static guard: OK (LeanQbeAttest.lean: {attest_code_lines} code lines <= "
        f"{attest_max_code_lines}, 0 @[extern], 0 evalExpr/evalConst, 0 `import all`, "
        f"1 `.axiomDecl` mint site; `runAttestedWith` under attest/Test/ only; "
        f"`.axiomDecl` in {len(axiom_decl_seen)} and `axiomInfo` in {len(axiom_bypass_seen)} "
        "allowlisted file(s) repo-wide, 0 `AxiomVal` / `addDeclWithoutChecking`)"
    )

# 5. Runtime-to-term TCB helpers in LeanQbe/T/Native/ExecConfigElab.lean:
# must sit inside `-- BEGIN TCB_RUNTIME_ENCODE` ... `-- END TCB_RUNTIME_ENCODE`,
# stay within a tight non-blank/non-comment code-line cap, and obey the same TCB
# bans as `attest/LeanQbeAttest.lean` (+ 0 `addDecl`).
exec_elab_rel = "LeanQbe/T/Native/ExecConfigElab.lean"
exec_elab_mod = repo_root / exec_elab_rel
exec_elab_required = (
    (repo_root / "LeanQbe/T/Native/ExecConfig.lean").is_file()
    or (
        attest_mod.is_file()
        and "LeanQbe.T.Native.ExecConfig" in attest_mod.read_text(encoding="utf-8")
    )
)
exec_elab_summary = ""
if exec_elab_required and not exec_elab_mod.is_file():
    errs.append(f"missing {exec_elab_rel}")
elif exec_elab_mod.is_file():
    tcb_helpers = (
        "kWhnf",
        "kNatLit",
        "mkSizedBytesArray",
        "mkInputsExpr",
        "mkObsExpr",
        "abiToExpr",
        "kCheckProbes",
    )
    tcb_max_code_lines = 40
    begin_marker = "-- BEGIN TCB_RUNTIME_ENCODE"
    end_marker = "-- END TCB_RUNTIME_ENCODE"
    exec_raw = exec_elab_mod.read_text(encoding="utf-8")
    exec_lines = exec_raw.splitlines()
    states = line_start_states(exec_raw)

    for lineno, raw_ln in enumerate(exec_lines, 1):
        if len(raw_ln) > 100:
            errs.append(f"{exec_elab_rel}:{lineno}: line width {len(raw_ln)} > 100")

    tcb_add_decl_re = re.compile(
        r"\b(?:addDecl|addDeclWithoutChecking|axiomDecl|axiomInfo|AxiomVal|elabAxiom)\b"
    )
    tcb_multiline_attr_re = re.compile(
        r"@\[[^\]]*\b(?:extern|implemented_by)\b", re.DOTALL
    )
    tcb_multiline_tok_re = re.compile(
        rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE
    )
    exec_code, unclosed_exec = strip_comments_and_strings_checked(exec_raw)
    if unclosed_exec is not None:
        errs.append(f"{exec_elab_rel}: {unclosed_exec}")
    for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(exec_elab_rel, exec_raw):
        if is_all:
            errs.append(f"{exec_elab_rel}:{imp_ln}: forbidden `import all` in `import all {mod}`")

    begin_idxs = [
        i for i, ln in enumerate(exec_lines)
        if ln.strip() == begin_marker and states[i] == (0, False)
    ]
    end_idxs = [
        i for i, ln in enumerate(exec_lines)
        if ln.strip() == end_marker and states[i] == (0, False)
    ]
    raw_begin_hits = [i for i, ln in enumerate(exec_lines) if "BEGIN TCB_RUNTIME_ENCODE" in ln]
    raw_end_hits = [i for i, ln in enumerate(exec_lines) if "END TCB_RUNTIME_ENCODE" in ln]
    markers_ok = (
        len(begin_idxs) == 1
        and len(end_idxs) == 1
        and begin_idxs == raw_begin_hits
        and end_idxs == raw_end_hits
        and begin_idxs[0] < end_idxs[0]
    )

    for lineno, ln in enumerate(exec_code.splitlines(), 1):
        if any_import_all_re.match(ln):
            errs.append(f"{exec_elab_rel}:{lineno}: forbidden `import all` in `{ln.strip()[:80]}`")
        if (
            banned_tok.search(ln)
            or axiom_re.search(ln)
            or imp_by_re.search(ln)
            or any_extern_re.search(ln)
            or eval_re.search(ln)
            or tcb_add_decl_re.search(ln)
        ):
            in_tcb_sec = markers_ok and (begin_idxs[0] + 2 <= lineno <= end_idxs[0])
            where = "TCB_RUNTIME_ENCODE" if in_tcb_sec else "ExecConfigElab"
            errs.append(
                f"{exec_elab_rel}:{lineno}: forbidden token in {where}: `{ln.strip()[:80]}`"
            )
    if tcb_multiline_attr_re.search(exec_code) or tcb_multiline_tok_re.search(exec_code):
        errs.append(
            f"{exec_elab_rel}: forbidden multi-line attr/`decide +native`/`import all` "
            "in ExecConfigElab"
        )

    if not markers_ok:
        errs.append(
            f"{exec_elab_rel}: expected exact top-level `{begin_marker}` ... "
            f"`{end_marker}` section"
        )
    else:
        b_idx, e_idx = begin_idxs[0], end_idxs[0]
        sec_raw = "\n".join(exec_lines[b_idx + 1 : e_idx])
        tcb_code_lines = sum(
            1 for ln in strip_comments_only(sec_raw).splitlines() if ln.strip()
        )
        if tcb_code_lines > tcb_max_code_lines:
            errs.append(
                f"{exec_elab_rel}: TCB_RUNTIME_ENCODE has {tcb_code_lines} code lines, "
                f"exceeds <= {tcb_max_code_lines} limit"
            )

        sec_code = strip_comments_and_strings(sec_raw)
        tcb_scope_re = re.compile(
            r"^\s*(?:namespace|section|end|open|variable|universe|set_option|"
            r"attribute|mutual|run_cmd|#eval|#check|#print|#reduce|#guard|import)\b"
        )
        tcb_decl_re = re.compile(
            r"^\s*(?:(?:@\[[^\]]*\]|public|private|protected|noncomputable|unsafe|"
            r"partial|local|scoped|meta|nonrec)\s+)*"
            r"(theorem|lemma|def|abbrev|instance|example|structure|inductive|class|"
            r"opaque|axiom|macro|macro_rules|elab|elab_rules|syntax|"
            r"declare_syntax_cat|initialize|builtin_initialize)\b"
            r"(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?"
        )

        found_decls: list[tuple[int, str, str | None]] = []
        for off, ln in enumerate(sec_code.splitlines(), b_idx + 2):
            if tcb_scope_re.match(ln):
                errs.append(
                    f"{exec_elab_rel}:{off}: forbidden token in TCB_RUNTIME_ENCODE: "
                    f"`{ln.strip()[:80]}`"
                )
            dm = tcb_decl_re.match(ln)
            if dm:
                found_decls.append((off, dm.group(1), dm.group(2)))

        helper_counts = {h: 0 for h in tcb_helpers}
        for off, kind, name in found_decls:
            if kind not in ("def", "abbrev") or name not in helper_counts:
                errs.append(
                    f"{exec_elab_rel}:{off}: unexpected `{kind} {name or ''}` in "
                    "TCB_RUNTIME_ENCODE"
                )
            else:
                helper_counts[name] += 1
        for h in tcb_helpers:
            if helper_counts[h] != 1:
                errs.append(
                    f"{exec_elab_rel}: expected exactly 1 `{h}` declaration in "
                    f"TCB_RUNTIME_ENCODE, found {helper_counts[h]}"
                )

        outside_raw = "\n".join(exec_lines[:b_idx] + exec_lines[e_idx + 1 :])
        outside_code = strip_comments_and_strings(outside_raw)
        for ln in outside_code.splitlines():
            dm = tcb_decl_re.match(ln)
            if dm and dm.group(2) in helper_counts:
                errs.append(
                    f"{exec_elab_rel}: helper `{dm.group(2)}` must only be declared inside "
                    "TCB_RUNTIME_ENCODE"
                )

        exec_elab_summary = (
            f"exec-config-elab TCB guard: OK ({exec_elab_rel}: full-file TCB scan + "
            f"{len(tcb_helpers)} helpers in TCB_RUNTIME_ENCODE, {tcb_code_lines} code lines <= "
            f"{tcb_max_code_lines}, 0 sorry/admit/unsafe/@[extern]/evalExpr/import all/addDecl/"
            "native_decide/bv_decide/implemented_by)"
        )

# 6. `Std3GuardElab.lean` static TCB guard (gates every `proc`/`real`/`irE`/`hdom`/`hfn`/`prf`
# in `LeanQbeAttest`): `Lean`-only import, <= 480 code lines, line width <= 100, and same TCB bans
# (allowing `.unsafe` enum constructor comparison via `(?<!\.)\bunsafe\b`).
std3_guard_rel = "LeanQbe/T/Native/Std3GuardElab.lean"
std3_guard_mod = repo_root / std3_guard_rel
std3_guard_required = (
    (repo_root / "LeanQbe/T/Native/Std3Guard.lean").is_file()
    or (
        attest_mod.is_file()
        and "LeanQbe.T.Native.Std3GuardElab" in attest_mod.read_text(encoding="utf-8")
    )
)
std3_guard_summary = ""
if std3_guard_required and not std3_guard_mod.is_file():
    errs.append(f"missing {std3_guard_rel}")
elif std3_guard_mod.is_file():
    std3_max_code_lines = 480
    std3_raw = std3_guard_mod.read_text(encoding="utf-8")
    for lineno, raw_ln in enumerate(std3_raw.splitlines(), 1):
        if len(raw_ln) > 100:
            errs.append(f"{std3_guard_rel}:{lineno}: line width {len(raw_ln)} > 100")
    std3_code_lines = sum(1 for ln in strip_comments_only(std3_raw).splitlines() if ln.strip())
    if std3_code_lines > std3_max_code_lines:
        errs.append(
            f"{std3_guard_rel}: {std3_code_lines} code lines exceeds <= {std3_max_code_lines} limit"
        )
    std3_code, unclosed_std3 = strip_comments_and_strings_checked(std3_raw)
    if unclosed_std3 is not None:
        errs.append(f"{std3_guard_rel}: {unclosed_std3}")
    std3_banned_tok = re.compile(
        r"\b(?:sorry|sorryAx|mkSorry|evalNativeDecide|evalDecideCore|elabDecideConfig"
        r"|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat|trustCompiler|elabAxiom)\b"
        rf"|(?<!\.)\bunsafe\b|{_NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
    std3_add_decl_re = re.compile(
        r"\b(?:addDecl|addDeclWithoutChecking|axiomDecl|axiomInfo|AxiomVal|elabAxiom)\b"
    )
    std3_ml_attr_re = re.compile(r"@\[[^\]]*\b(?:extern|implemented_by)\b", re.DOTALL)
    std3_ml_tok_re = re.compile(
        rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE
    )
    std3_entry_counts = {"ensureStd3Closed": 0, "ensureStd3ClosedOfType": 0}
    std3_entry_re = re.compile(
        r"^\s*(?:(?:public|private|meta)\s+)*def\s+(ensureStd3Closed(?:OfType)?)\b"
    )
    for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(std3_guard_rel, std3_raw):
        if is_all:
            errs.append(f"{std3_guard_rel}:{imp_ln}: forbidden token in `import all {mod}`")
        if mod != "Lean":
            errs.append(
                f"{std3_guard_rel}:{imp_ln}: forbidden import `{mod}` (may import `Lean` only)"
            )
    for lineno, ln in enumerate(std3_code.splitlines(), 1):
        if (
            std3_banned_tok.search(ln)
            or axiom_re.search(ln)
            or imp_by_re.search(ln)
            or any_extern_re.search(ln)
            or eval_re.search(ln)
            or any_import_all_re.match(ln)
            or std3_add_decl_re.search(ln)
        ):
            errs.append(f"{std3_guard_rel}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
        em = std3_entry_re.match(ln)
        if em:
            std3_entry_counts[em.group(1)] += 1
    if std3_ml_attr_re.search(std3_code) or std3_ml_tok_re.search(std3_code):
        errs.append(
            f"{std3_guard_rel}: forbidden multi-line attr/`decide +native`/`import all`"
        )
    for nm, cnt in std3_entry_counts.items():
        if cnt != 1:
            errs.append(f"{std3_guard_rel}: expected exactly 1 `def {nm}`, found {cnt}")
    std3_guard_summary = (
        f"std3-guard TCB check: OK ({std3_guard_rel}: Lean-only import, "
        f"{std3_code_lines} code lines <= {std3_max_code_lines}, "
        "0 sorry/admit/unsafe/@[extern]/@[implemented_by]/evalExpr/import all/addDecl)"
    )

# 7. Compiled Native/Interp runtime stack guard (G3): pure Lean modules executed directly by
# `LeanQbeAttest` (`NatBytes`, `Portable`, `Interp*`, `InterpCodec*`, etc.) must have 0
# `@[implemented_by]`, 0 `@[extern]`, 0 `unsafe`, 0 `eval*`, 0 `import all`, and 0 `Lean` meta
# imports so compiled evaluation matches the kernel definitions proved in `Interp.lean`.
native_runtime_files = (
    "LeanQbe/T/Native/Spec.lean",
    "LeanQbe/T/Native/NatBytes.lean",
    "LeanQbe/T/Native/Arena.lean",
    "LeanQbe/T/Native/VerifiedImage.lean",
    "LeanQbe/T/Native/Image.lean",
    "LeanQbe/T/Native/Portable.lean",
    "LeanQbe/T/Native/InterpArenaBytes.lean",
    "LeanQbe/T/Native/InterpArena.lean",
    "LeanQbe/T/Native/InterpVM.lean",
    "LeanQbe/T/Native/Interp.lean",
    "LeanQbe/T/Native/InterpCodecBytes.lean",
    "LeanQbe/T/Native/InterpCodec.lean",
)
native_runtime_required = (
    (repo_root / "LeanQbe/T/Native/InterpCodec.lean").is_file()
    or (
        attest_mod.is_file()
        and "LeanQbe.T.Native.InterpCodec" in attest_mod.read_text(encoding="utf-8")
    )
)
native_runtime_scanned = 0
rt_ml_attr_re = re.compile(r"@\[[^\]]*\b(?:extern|implemented_by)\b", re.DOTALL)
rt_ml_tok_re = re.compile(
    rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE
)
rt_meta_imp_re = re.compile(r"^\s*(?:(?:public|private)\s+)?meta\s+import\b")
for rel in native_runtime_files:
    p = repo_root / rel
    if not p.is_file():
        if native_runtime_required:
            errs.append(f"missing {rel}")
        continue
    native_runtime_scanned += 1
    rt_raw = p.read_text(encoding="utf-8")
    for imp_ln, mod, _is_pub, is_meta, is_all in _safe_parse_imports(rel, rt_raw):
        if is_all:
            errs.append(f"{rel}:{imp_ln}: forbidden token in compiled runtime `import all {mod}`")
        if is_meta:
            errs.append(f"{rel}:{imp_ln}: forbidden `meta import` in pure runtime `meta import {mod}`")
        if mod == "Lean" or mod.startswith("Lean."):
            errs.append(f"{rel}:{imp_ln}: forbidden `Lean` import `{mod}` in pure runtime")
    rt_code, unclosed_rt = strip_comments_and_strings_checked(rt_raw)
    if unclosed_rt is not None:
        errs.append(f"{rel}: {unclosed_rt}")
    for lineno, ln in enumerate(rt_code.splitlines(), 1):
        if (
            banned_tok.search(ln)
            or axiom_re.search(ln)
            or imp_by_re.search(ln)
            or any_extern_re.search(ln)
            or eval_re.search(ln)
            or any_import_all_re.match(ln)
        ):
            errs.append(f"{rel}:{lineno}: forbidden token in compiled runtime `{ln.strip()[:80]}`")
        if rt_meta_imp_re.match(ln):
            errs.append(f"{rel}:{lineno}: forbidden `meta import` in pure runtime `{ln.strip()[:80]}`")
    if rt_ml_attr_re.search(rt_code) or rt_ml_tok_re.search(rt_code):
        errs.append(f"{rel}: forbidden multi-line @[extern]/@[implemented_by]/`import all`")
from collections import deque

forbidden_le_mod = "LeanQbe.T.FastInterp.ByteArrayLE"
imp_cache: dict[Path, list[str]] = {}


def _read_imports(p: Path) -> list[str]:
    cached = imp_cache.get(p)
    if cached is not None:
        return cached
    rel_p = p.relative_to(repo_root).as_posix() if p.is_relative_to(repo_root) else p.as_posix()
    mods = [mod for _ln, mod, _pub, _meta, _all in _safe_parse_imports(rel_p, p.read_text(encoding="utf-8"))]
    imp_cache[p] = mods
    return mods


closure_seeds: list[tuple[str, Path]] = []
for seed_rel, seed_path in (
    (attest_rel, attest_mod),
    (exec_elab_rel, exec_elab_mod),
    (std3_guard_rel, std3_guard_mod),
    ("LeanQbe/T/Native/ExecConfig.lean", repo_root / "LeanQbe/T/Native/ExecConfig.lean"),
    ("LeanQbe/T/Native/Std3Guard.lean", repo_root / "LeanQbe/T/Native/Std3Guard.lean"),
    *((r, repo_root / r) for r in native_runtime_files),
):
    if seed_path.is_file():
        closure_seeds.append((seed_rel, seed_path))

for seed_rel, seed_path in closure_seeds:
    q: deque[tuple[str, list[str]]] = deque()
    seen_mods: set[str] = set()
    for mod in _read_imports(seed_path):
        if mod not in seen_mods:
            seen_mods.add(mod)
            q.append((mod, [seed_rel, mod]))
    while q:
        mod, chain = q.popleft()
        if mod == forbidden_le_mod:
            errs.append(
                f"{seed_rel}: transitive import reaches forbidden `{forbidden_le_mod}` "
                f"via `{' -> '.join(chain)}`"
            )
            break
        mod_path = repo_root / (mod.replace(".", "/") + ".lean")
        if not mod_path.is_file():
            continue
        for nxt in _read_imports(mod_path):
            if nxt not in seen_mods:
                seen_mods.add(nxt)
                q.append((nxt, [*chain, nxt]))

native_runtime_summary = (
    f"native-runtime purity guard: OK ({native_runtime_scanned} files: "
    "0 @[implemented_by], 0 @[extern], 0 unsafe, 0 `import all`, 0 `Lean` meta imports, "
    "0 ByteArrayLE)"
    if native_runtime_scanned
    else ""
)

# 8. Static VerifiedKernelTest hex self-consistency & parity-hook check: when
# `native/Test/VerifiedKernelTest.lean` embeds `lratX64Hex` / `lratArm64Hex`, verify the
# embedded hex decodes cleanly, matches its declared `size`/`fnv1a64`/`entry < size` constants,
# and is cross-checked by `LeanQbeTest/T/AsmV2NativeBridge{X64,Arm64}Test.lean`.
vk_test_path = native_dir / "Test" / "VerifiedKernelTest.lean"
vk_parity_summary = ""
if vk_test_path.is_file():
    vk_src = vk_test_path.read_text(encoding="utf-8")
    if "lratX64Hex" in vk_src or "lratArm64Hex" in vk_src:
        def _fnv1a64(bs: bytes) -> int:
            h = 0xCBF29CE484222325
            for b in bs:
                h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
            return h

        def _extract_vk_hex(var_name: str) -> bytes | None:
            m_blk = re.search(
                rf"private\s+def\s+{re.escape(var_name)}\s*:\s*String\s*:=\s*String\.join\s*\[(.*?)\n\s*\]",
                vk_src,
                re.DOTALL,
            )
            if not m_blk:
                errs.append(f"native/Test/VerifiedKernelTest.lean: missing `{var_name}` String.join block")
                return None
            hex_str = "".join(re.findall(r'"([0-9a-fA-F]*)"', m_blk.group(1)))
            if len(hex_str) % 2 != 0 or not hex_str:
                errs.append(f"native/Test/VerifiedKernelTest.lean: malformed hex length in `{var_name}`")
                return None
            return bytes.fromhex(hex_str)

        vk_specs = (
            ("x64", "x86_64", "lratX64Hex"),
            ("arm64", "aarch64", "lratArm64Hex"),
        )
        vk_sizes: list[str] = []
        for label, arch_ctor, var_name in vk_specs:
            raw_bs = _extract_vk_hex(var_name)
            m_ent = re.search(
                rf"\|\s*\.{arch_ctor}\s*=>\s*do\s+return\s*\(←\s*hexDecodeIO\s+\"{var_name}\"\s+{var_name},\s*(\d+)\)",
                vk_src,
            )
            m_sz = re.search(rf'"{label} lrat text\.size == (\d+)"', vk_src)
            m_fnv = re.search(rf'"{label} lrat fnv1a64 parity"\s*\(fnv1a64\s+\w+\s*==\s*(0x[0-9a-fA-F]+)\)', vk_src)
            if not m_ent:
                errs.append(f"native/Test/VerifiedKernelTest.lean: missing .{arch_ctor} entry offset")
            if not m_sz:
                errs.append(f"native/Test/VerifiedKernelTest.lean: missing `{label} lrat text.size` check")
            if not m_fnv:
                errs.append(f"native/Test/VerifiedKernelTest.lean: missing `{label} lrat fnv1a64 parity` check")
            if raw_bs is not None and m_ent and m_sz and m_fnv:
                ent = int(m_ent.group(1))
                decl_sz = int(m_sz.group(1))
                decl_fnv = int(m_fnv.group(1), 16)
                actual_fnv = _fnv1a64(raw_bs)
                if len(raw_bs) != decl_sz:
                    errs.append(
                        f"native/Test/VerifiedKernelTest.lean: `{var_name}` byte length "
                        f"{len(raw_bs)} != declared {decl_sz}"
                    )
                if ent >= len(raw_bs):
                    errs.append(
                        f"native/Test/VerifiedKernelTest.lean: `{var_name}` entry {ent} >= {len(raw_bs)}"
                    )
                if actual_fnv != decl_fnv:
                    errs.append(
                        f"native/Test/VerifiedKernelTest.lean: `{var_name}` FNV-1a-64 "
                        f"{actual_fnv:#018x} != declared {decl_fnv:#018x}"
                    )
                vk_sizes.append(f"{label}={len(raw_bs)}B@{ent}")

        for test_rel in (
            "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean",
            "LeanQbeTest/T/AsmV2NativeBridgeArm64Test.lean",
        ):
            tp = repo_root / test_rel
            if (repo_root / "LeanQbeTest").is_dir():
                if not tp.is_file() or "native/Test/VerifiedKernelTest.lean" not in tp.read_text(encoding="utf-8"):
                    errs.append(
                        f"{test_rel}: missing live VerifiedKernelTest.lean hex parity guard"
                    )
        if vk_sizes:
            vk_parity_summary = f"verified-kernel hex static guard: OK ({', '.join(vk_sizes)})"

if errs:
    for e in errs[:40]:
        print(f"FAIL: {e}", file=sys.stderr)
    sys.exit(1)

print(
    f"native static guard: OK (LeanQbeNative.lean: Init-only, {extern_count} private externs, "
    f"{c_lines} C lines <= 40, 0 %:, 0 RC ops, 0 `import all LeanQbeNative` repo-wide)"
)
if attest_summary:
    print(attest_summary)
if exec_elab_summary:
    print(exec_elab_summary)
if std3_guard_summary:
    print(std3_guard_summary)
if native_runtime_summary:
    print(native_runtime_summary)
if vk_parity_summary:
    print(vk_parity_summary)
PY
fi

if [ "$STATIC_ONLY" -eq 1 ]; then
  exit 0
fi

cd "$NATIVE_DIR"

if [ "${CHECK_NO_SCOPE:-0}" != "1" ] && command -v systemd-run >/dev/null 2>&1 \
    && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  RUN_SCOPE=(
    systemd-run --user --scope --quiet
    --slice=leanqbe-builds.slice
    -p MemoryMax=14G -p MemorySwapMax=0 -p OOMPolicy=kill
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2
  )
else
  RUN_SCOPE=(
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2
  )
fi

echo "== native/check: 2. lake build --wfail LeanQbeNative Test native_test =="
timeout 300 "${RUN_SCOPE[@]}" lake build --wfail LeanQbeNative Test native_test

echo "== native/check: 3. TEXTREL == 0 & GNU_STACK == RW on precompiled .so =="
SO_FILE=".lake/build/lib/libleanqbe__native_LeanQbeNative.so"
test -f "$SO_FILE"
if readelf -d "$SO_FILE" | grep -q TEXTREL; then
  echo "FAIL: TEXTREL found in $SO_FILE" >&2
  exit 1
fi
if readelf -lW "$SO_FILE" | grep 'GNU_STACK' | grep -q 'RWE'; then
  echo "FAIL: executable GNU_STACK in $SO_FILE" >&2
  exit 1
fi
echo "TEXTREL=0 & GNU_STACK=RW: $SO_FILE"

echo "== native/check: 4. lake lean Test/NativeEvalTest.lean (#eval) =="
timeout 180 "${RUN_SCOPE[@]}" lake lean Test/NativeEvalTest.lean

echo "== native/check: 5. lake exe native_test (compiled exe + overhead bench) =="
timeout 180 "${RUN_SCOPE[@]}" lake exe native_test

echo "== native/check: 6. W^X-denied host check (MemoryDenyWriteExecute=yes) =="
timeout 120 systemd-run --user --wait --pipe --quiet \
  --slice=leanqbe-builds.slice \
  -p MemoryMax=14G -p MemorySwapMax=0 -p OOMPolicy=kill \
  -p MemoryDenyWriteExecute=yes \
  "$NATIVE_DIR/.lake/build/bin/native_test" --wx-deny-check

if [ -f "$REPO_ROOT/lakefile.toml" ]; then
  echo "== native/check: 7. downstream dual-require (LeanQbe + leanqbe_native) build =="
  DOWNSTREAM_TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-native-downstream.XXXXXX")"
  trap 'rm -rf "$DOWNSTREAM_TMP"' EXIT
  cp "$NATIVE_DIR/lean-toolchain" "$DOWNSTREAM_TMP/lean-toolchain"
  cat >"$DOWNSTREAM_TMP/lakefile.toml" <<EOF
name = "downstream_native_check"
version = "0.1.0"
defaultTargets = ["DownstreamNativeCheck"]
requiresModuleSystem = true

[[require]]
name = "LeanQbe"
path = "$REPO_ROOT"

[[require]]
name = "leanqbe_native"
path = "$NATIVE_DIR"

[[lean_lib]]
name = "DownstreamNativeCheck"
EOF
  cat >"$DOWNSTREAM_TMP/DownstreamNativeCheck.lean" <<'EOF'
module

public import LeanQbeNative
public import LeanQbe.T.Native.Spec
meta import LeanQbeNative
meta import LeanQbe.T.Native.Spec

set_option autoImplicit false

public section

def checkArchBridge : LeanQbe.Native.Arch → LeanQbe.T.Native.NativeArch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

def checkArgBridge : LeanQbe.Native.Arg → LeanQbe.T.Native.NativeArg
  | .imm v => .imm v
  | .ptr i => .ptr i
  | .len i => .len i

end

#eval do
  let _ := checkArchBridge .x86_64
  let _ := checkArgBridge (.imm 42)
  if !System.Platform.isOSX && !System.Platform.isWindows then
    if let some arch := LeanQbe.Native.hostArch? then
      let bytes := match arch with
        | .x86_64 => ByteArray.mk #[0x48, 0x89, 0xf8, 0xc3]
        | .aarch64 => ByteArray.mk #[0xc0, 0x03, 0x5f, 0xd6]
      let code ← LeanQbe.Native.Code.load arch bytes
      let res ← code.run 0 #[] #[.imm 42]
      unless res.rc == 42 do
        throw (IO.userError s!"unexpected downstream rc: {res.rc}")
EOF
  (
    cd "$DOWNSTREAM_TMP"
    timeout 180 "${RUN_SCOPE[@]}" lake build --wfail
  )
  echo "downstream dual-require (LeanQbe + leanqbe_native): PASS"
fi

if [ -f "$REPO_ROOT/attest/lakefile.toml" ]; then
  echo "== native/check: 8. attest hook: lake build --wfail LeanQbeAttest AttestTest + live run =="
  (
    cd "$REPO_ROOT/attest"
    timeout 600 "${RUN_SCOPE[@]}" lake build --wfail LeanQbeAttest AttestTest
    # Elaborate the tests again so that every native call and rejection happens in THIS run.
    for t in AttestTest AttestPinX64Test AttestPinArm64Test \
        AttestInterpTest AttestInterpX64Test AttestInterpArm64Test; do
      timeout 300 "${RUN_SCOPE[@]}" lake lean "Test/$t.lean"
    done
    WX_TEST=""
    case "$(uname -m)" in
      x86_64|amd64) WX_TEST="Test/AttestInterpX64Test.lean" ;;
      arm64|aarch64) WX_TEST="Test/AttestInterpArm64Test.lean" ;;
    esac
    if [ -n "$WX_TEST" ]; then
      echo "== native/check: 8b. live W^X-denied .auto -> .interp fallback =="
      timeout 300 systemd-run --user --wait --pipe --quiet \
        --slice=leanqbe-builds.slice \
        -p MemoryMax=14G -p MemorySwapMax=0 -p OOMPolicy=kill \
        -p MemoryDenyWriteExecute=yes \
        -p "WorkingDirectory=$REPO_ROOT/attest" \
        env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
        LEAN_NUM_THREADS=2 LEANQBE_EXPECT_WX_FALLBACK=1 \
        lake lean "$WX_TEST"
    fi
  )
  echo "attest hook (positive, tactic/async, negative zero-execution, interp/kernel/W^X): PASS"
fi

echo "== native/check.sh: ALL PASSED =="
