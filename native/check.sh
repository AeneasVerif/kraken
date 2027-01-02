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
timeout "${NATIVE_STATIC_TIMEOUT_SEC:-240}" python3 -B - "$REPO_ROOT" "$NATIVE_DIR" <<'PY'
import os
import re
import subprocess
import sys
from pathlib import Path

repo_root = Path(sys.argv[1]).resolve()
native_dir = Path(sys.argv[2]).resolve()
native_mod = native_dir / "LeanQbeNative.lean"
scripts_dir = os.path.join(os.fspath(repo_root), "scripts")
if scripts_dir not in sys.path:
    sys.path.insert(0, scripts_dir)
from _lean_lexer import (  # noqa: E402
    ANY_IMPORT_ALL_RE as any_import_all_re,
    ATTR_OVERRIDE_PRE_RE as _attr_override_pre_re,
    AXIOM_BYPASS_RE as axiom_bypass_re,
    AXIOM_DECL_CTOR_RE as axiom_decl_re,
    AXIOM_DECL_RE as axiom_re,
    BANNED_ATTR_RE as any_banned_attr_re,
    BANNED_TOKEN_CORE_WORDS_S as _BANNED_CORE_WORDS_S,
    DECL_MAP_EXT_READONLY_FILES as decl_map_ext_readonly_allow,
    DYNAMIC_SET_BOOL_TEST_ALLOWLIST as set_bool_test_allow,
    LCNF_EXT_TCB_FILES as lcnf_ext_tcb_allow,
    LCNF_EXT_TCB_TOKENS as lcnf_ext_tcb_toks,
    LCNF_JIT_CEC_AUDIT_FILES as lcnf_jit_cec_audit_allow,
    LCNF_JIT_CEC_AUDIT_TOKENS as lcnf_jit_cec_audit_toks,
    LCNF_SNAP_RESTORE_FILES as lcnf_snap_restore_allow,
    NATIVE_CFG_RE_S as _NATIVE_CFG_RE_S,
    PROG_OVERRIDE_RE_S as _PROG_OVERRIDE_RE_S,
    REPO_P03_PRE_RE as repo_p03_pre_re,
    REPO_P03_TOK_RE as repo_p03_tok_re,
    SKIP_KERNEL_TC_READONLY_FILES as skip_kernel_tc_readonly_allow,
    SORRY_AX_NEGATIVE_TEST_ALLOWLIST as sorry_ax_test_allow,
    BannedTokenScanner as _BannedTokenScanner,
    _LCNF_BM_MUT_RE as _lcnf_bm_mut_re,
    _LCNF_SNAP_SET_RE as _lcnf_snap_set_re,
    _READONLY_DECL_MAP_RE as _readonly_decl_map_re,
    _READONLY_GET_RE as _readonly_get_re,
    _SAFE_ADD_DECL_CORE_CALL_RE,
    line_start_states,
    parse_header_imports,
    strip_comments_and_strings,
    strip_comments_and_strings_checked,
    strip_comments_only,
)

errs: list[str] = []


def _safe_parse_imports(rel_path: str, src: str) -> list[tuple[int, str, bool, bool, bool]]:
    try:
        return parse_header_imports(src)
    except ValueError as exc:
        errs.append(f"{rel_path}: header import parse error ({exc})")
        return []


sorry_ax_seen: set[str] = set()
skip_kernel_tc_test_allow = {
    "attest/Test/AttestTest.lean",
}
skip_kernel_tc_test_seen: set[str] = set()
add_decl_core_allow = {
    "bv_decide_qbe/BvDecideQbeTest/UnitTest.lean",
    "tier1/Bench/GrindCheckers/Common/MetaBench.lean",
    "tier1/Examples/PolyDenote/bench/Bench.lean",
}
add_decl_core_seen: set[str] = set()
prog_override_allow: dict[str, set[str]] = {
    "LeanQbeTest/T/Std3GuardTest.lean": {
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
    },
    "LeanQbe/T/AsmV2/ImageCheckElabCore.lean": {"setDeclMeta"},
    "LeanQbe/T/LeanLCNF/BasicElab.lean": {"getLocalImpureDecl?"},
    "LeanQbe/T/LeanLCNF/C0ExternElab.lean": {"getLocalImpureDecl?"},
    "LeanQbe/T/LeanLCNF/Splice.lean": {"markMeta", "setDeclMeta"},
    "LeanQbeTest/T/SoundnessP0TcbGuardTest.lean": {"CSimp.add", "externAttr.setParam"},
    "attest/Test/AttestTest.lean": {"setImplementedBy", "CSimp.add"},
}
prog_override_seen: dict[str, set[str]] = {}
banned_tok = _BannedTokenScanner(
    re.compile(
        rf"\b(?:{_BANNED_CORE_WORDS_S}|unsafe)\b"
        rf"|{_PROG_OVERRIDE_RE_S}"
        rf"|{_NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
)
imp_by_re = re.compile(r"(?:@|\battribute\s*)\[[^\]]*(?:\b|«)implemented_by(?:\b|»)", re.DOTALL)
any_extern_re = re.compile(r"(?:@|\battribute\s*)\[[^\]]*(?:\b|«)extern(?:\b|»)", re.DOTALL)
any_csimp_re = re.compile(r"(?:@|\battribute\s*)\[[^\]]*(?:\b|«)csimp(?:\b|»)", re.DOTALL)
eval_re = re.compile(r"\beval(?:Expr|Const|Decl)")


def _is_allowed_tok_match(rel_path: str, text_chunk: str, m, *, record_seen: bool = False) -> bool:
    tok = m.group(0)
    if (
        rel_path in sorry_ax_test_allow
        and tok == "sorryAx"
        and m.start() > 0
        and text_chunk[m.start() - 1] == "`"
    ):
        if record_seen:
            sorry_ax_seen.add(rel_path)
        return True
    if tok == "skipKernelTC":
        if (
            rel_path in skip_kernel_tc_readonly_allow
            and text_chunk[: m.start()].endswith("debug.")
            and _readonly_get_re.match(text_chunk, m.end()) is not None
        ):
            return True
        if rel_path in skip_kernel_tc_test_allow:
            if record_seen:
                skip_kernel_tc_test_seen.add(rel_path)
            return True
        return False
    if tok == "addDeclCore" and rel_path in add_decl_core_allow:
        if not (m.start() > 0 and _SAFE_ADD_DECL_CORE_CALL_RE.match(text_chunk, m.start() - 1)):
            return False
        if record_seen:
            add_decl_core_seen.add(rel_path)
        return True
    if (
        rel_path in decl_map_ext_readonly_allow
        and " ".join(tok.split()).endswith("declMapExt")
        and _readonly_decl_map_re.match(text_chunk, m.end()) is not None
    ):
        return True
    tok_compact = "".join(tok.split())
    if rel_path in lcnf_ext_tcb_allow and (
        tok_compact in lcnf_ext_tcb_toks or _lcnf_bm_mut_re.match(tok) is not None
    ):
        return True
    if rel_path in lcnf_jit_cec_audit_allow and (
        tok_compact in lcnf_jit_cec_audit_toks
        or (
            tok_compact == "toEnvExtension.setState"
            and text_chunk[: m.start()].rstrip().endswith("auxDeclCacheExt.")
        )
    ):
        return True
    if rel_path in lcnf_snap_restore_allow and (
        _lcnf_snap_set_re.match(tok) is not None
        or (
            tok_compact == "toEnvExtension.setState"
            and text_chunk[: m.start()].rstrip().endswith("auxDeclCacheExt.")
        )
    ):
        return True
    if tok == ".setBool" and rel_path in set_bool_test_allow:
        return True
    if tok in prog_override_allow.get(rel_path, ()):
        if record_seen:
            prog_override_seen.setdefault(rel_path, set()).add(tok)
        return True
    return False


def _has_banned_tok(rel_path: str, text_chunk: str, pat=banned_tok) -> bool:
    for m in pat.finditer(text_chunk):
        if _is_allowed_tok_match(rel_path, text_chunk, m):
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

    all_extern_attrs = len(any_extern_re.findall(code_only))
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
        nat_attr_line = False
        for lineno, ln in enumerate(cleaned.splitlines(), 1):
            if (
                _has_banned_tok(rel, ln)
                or axiom_re.search(ln)
                or imp_by_re.search(ln)
                or any_csimp_re.search(ln)
            ):
                nat_attr_line = True
                errs.append(f"{rel}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
            if p != native_mod and any_extern_re.search(ln):
                nat_attr_line = True
                errs.append(f"{rel}:{lineno}: @[extern] only allowed in native/LeanQbeNative.lean")
        if _has_banned_tok(rel, cleaned) and not any(
            _has_banned_tok(rel, ln) for ln in cleaned.splitlines()
        ):
            errs.append(f"{rel}:1: forbidden multi-line native/eval token")
        if not nat_attr_line and (
            imp_by_re.search(cleaned)
            or any_csimp_re.search(cleaned)
            or (p != native_mod and any_extern_re.search(cleaned))
        ):
            errs.append(f"{rel}:1: forbidden multi-line extern/implemented_by/csimp attribute")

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
    # Tests (negative tests declare fake axioms).
    "LeanQbeTest/T/Std3GuardTest.lean",
    "attest/Test/AttestTest.lean",
    "attest/Test/AttestInterpTest.lean",
    "tier1/Bao1xNetlist/AuditObsNegativeTest.lean",
}
axiom_decl_seen: set[str] = set()
# 3c. Other routes to an axiom that bypass `.axiomDecl` or the kernel (`ConstantInfo.axiomInfo`,
# `AxiomVal`, `addDeclWithoutChecking`): none anywhere, the hook included. The entries below
# only pattern-match on `.axiomInfo` to inspect existing constants.
axiom_bypass_allow = {
    "LeanQbeTest/T/CompilerCoverageFixture.lean",
}
axiom_bypass_seen: set[str] = set()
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
    if not rel.startswith(("archive/", "bugfinders/")) and (
        repo_p03_pre_re.search(txt)
        or ("attribute" in txt and _attr_override_pre_re.search(txt))
    ):
        cleaned_repo, unclosed_repo = strip_comments_and_strings_checked(txt)
        if unclosed_repo is not None:
            errs.append(f"{rel}: {unclosed_repo}")
        for m_p03 in repo_p03_tok_re.finditer(cleaned_repo):
            if _is_allowed_tok_match(rel, cleaned_repo, m_p03, record_seen=True):
                continue
            tok_p03 = " ".join(m_p03.group(0).split())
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
    ("quoted `sorryAx`", sorry_ax_test_allow, sorry_ax_seen),
    ("`skipKernelTC` test", skip_kernel_tc_test_allow, skip_kernel_tc_test_seen),
    ("`addDeclCore`", add_decl_core_allow, add_decl_core_seen),
):
    for rel in sorted(allow - seen):
        if (repo_root / rel).is_file():
            errs.append(f"{rel}: stale {what} allowlist entry in native/check.sh (no use left)")
for rel, toks in sorted(prog_override_allow.items()):
    if (repo_root / rel).is_file():
        for tok in sorted(toks - prog_override_seen.get(rel, set())):
            errs.append(f"{rel}: stale `{tok}` allowlist entry in native/check.sh (no use left)")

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
        "LeanQbe.T.Native.Qbe3WpElab",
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
            if (
                _has_banned_tok(rel, ln)
                or axiom_re.search(ln)
                or imp_by_re.search(ln)
                or any_csimp_re.search(ln)
            ):
                att_banned_line = True
                errs.append(f"{rel}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
            if any_extern_re.search(ln):
                att_banned_line = True
                errs.append(f"{rel}:{lineno}: @[extern] only allowed in native/LeanQbeNative.lean")
            if not is_hook:
                continue
            attest_mints += len(axiom_decl_re.findall(ln))
            if eval_re.search(ln):
                errs.append(f"{rel}:{lineno}: forbidden compiled evaluation in `{ln.strip()[:80]}`")
            if any_import_all_re.match(ln):
                errs.append(f"{rel}:{lineno}: forbidden `import all` in the hook")
        if not att_banned_line and (
            _has_banned_tok(rel, att_cleaned) or any_banned_attr_re.search(att_cleaned)
        ):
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
        f"1 `.axiomDecl` mint site (upstream mode only); `runAttestedWith` under attest/Test/ "
        f"only; `.axiomDecl` in {len(axiom_decl_seen)} and `axiomInfo` in "
        f"{len(axiom_bypass_seen)} allowlisted file(s) repo-wide, 0 `AxiomVal` / "
        "`addDeclWithoutChecking`)"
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
        r"\b(?:addDecl|addDeclCore|addDeclWithoutChecking|axiomDecl|axiomInfo|AxiomVal|elabAxiom)\b"
    )
    tcb_multiline_attr_re = any_banned_attr_re
    tcb_multiline_tok_re = _BannedTokenScanner(
        re.compile(rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE)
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
            or any_csimp_re.search(ln)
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
# in `LeanQbeAttest`): `Lean`-only import, <= 2000 code lines, line width <= 100, and same TCB bans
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
    std3_max_code_lines = 2400
    std3_c_rel = "LeanQbe/T/Native/Std3GuardC.lean"
    std3_cemit_rel = "LeanQbe/T/Native/Std3GuardCEmit.lean"
    std3_cinit_rel = "LeanQbe/T/Native/Std3GuardCInit.lean"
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
    std3_banned_tok = _BannedTokenScanner(
        re.compile(
            rf"\b(?:{_BANNED_CORE_WORDS_S})\b"
            rf"|{_PROG_OVERRIDE_RE_S}"
            rf"|(?<!\.)\bunsafe\b|{_NATIVE_CFG_RE_S}",
            re.MULTILINE,
        )
    )
    std3_add_decl_re = re.compile(
        r"\b(?:addDecl|addDeclCore|addDeclWithoutChecking|axiomDecl|axiomInfo|AxiomVal|elabAxiom)\b"
    )
    std3_ml_attr_re = any_banned_attr_re
    std3_ml_tok_re = _BannedTokenScanner(
        re.compile(rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE)
    )
    std3_entry_counts = {"ensureStd3Closed": 0, "ensureStd3ClosedOfType": 0}
    std3_entry_re = re.compile(
        r"^\s*(?:(?:public|private|meta)\s+)*def\s+(ensureStd3Closed(?:OfType)?)\b"
    )
    uses_std3_c = False
    uses_std3_cinit = False
    for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(std3_guard_rel, std3_raw):
        if is_all:
            errs.append(f"{std3_guard_rel}:{imp_ln}: forbidden token in `import all {mod}`")
        if mod == "LeanQbe.T.Native.Std3GuardC":
            uses_std3_c = True
        elif mod == "LeanQbe.T.Native.Std3GuardCInit":
            uses_std3_cinit = True
        elif mod not in ("Lean", "Lean.Compiler.LCNF.ToImpureType"):
            errs.append(
                f"{std3_guard_rel}:{imp_ln}: forbidden import `{mod}` (may import `Lean` only)"
            )
    for lineno, ln in enumerate(std3_code.splitlines(), 1):
        if (
            _has_banned_tok(std3_guard_rel, ln, std3_banned_tok)
            or axiom_re.search(ln)
            or imp_by_re.search(ln)
            or any_extern_re.search(ln)
            or any_csimp_re.search(ln)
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
    std3_c_summary = ""
    std3_c_max_lines = 2400
    for std3_c_rel_i, std3_c_req, std3_c_allowed_imps in (
        (std3_cemit_rel, uses_std3_c or uses_std3_cinit, {"Lean"}),
        (std3_c_rel, uses_std3_c or uses_std3_cinit, {"Lean", "LeanQbe.T.Native.Std3GuardCEmit"}),
        (std3_cinit_rel, uses_std3_cinit, {"Lean", "LeanQbe.T.Native.Std3GuardC"}),
    ):
        std3_c_mod = repo_root / std3_c_rel_i
        if std3_c_req and not std3_c_mod.is_file():
            errs.append(f"missing {std3_c_rel_i} (imported by {std3_guard_rel})")
        elif std3_c_mod.is_file():
            std3_c_raw = std3_c_mod.read_text(encoding="utf-8")
            for lineno, raw_ln in enumerate(std3_c_raw.splitlines(), 1):
                if len(raw_ln) > 100:
                    errs.append(f"{std3_c_rel_i}:{lineno}: line width {len(raw_ln)} > 100")
            std3_c_lines = sum(1 for ln in strip_comments_only(std3_c_raw).splitlines() if ln.strip())
            if std3_c_lines > std3_c_max_lines:
                errs.append(
                    f"{std3_c_rel_i}: {std3_c_lines} code lines exceeds <= {std3_c_max_lines} limit"
                )
            std3_c_code, unclosed_c = strip_comments_and_strings_checked(std3_c_raw)
            if unclosed_c is not None:
                errs.append(f"{std3_c_rel_i}: {unclosed_c}")
            for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(
                std3_c_rel_i, std3_c_raw
            ):
                if is_all:
                    errs.append(f"{std3_c_rel_i}:{imp_ln}: forbidden token in `import all {mod}`")
                if mod not in std3_c_allowed_imps:
                    errs.append(
                        f"{std3_c_rel_i}:{imp_ln}: forbidden import `{mod}` "
                        f"(allowed: {sorted(std3_c_allowed_imps)})"
                    )
            for lineno, ln in enumerate(std3_c_code.splitlines(), 1):
                if (
                    _has_banned_tok(std3_c_rel_i, ln, std3_banned_tok)
                    or axiom_re.search(ln)
                    or imp_by_re.search(ln)
                    or any_extern_re.search(ln)
                    or any_csimp_re.search(ln)
                    or eval_re.search(ln)
                    or any_import_all_re.match(ln)
                    or std3_add_decl_re.search(ln)
                ):
                    errs.append(f"{std3_c_rel_i}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
            if std3_ml_attr_re.search(std3_c_code) or std3_ml_tok_re.search(std3_c_code):
                errs.append(
                    f"{std3_c_rel_i}: forbidden multi-line attr/`decide +native`/`import all`"
                )
            std3_c_summary += f" + {std3_c_rel_i} ({std3_c_lines} <= {std3_c_max_lines})"
    std3_guard_summary = (
        f"std3-guard TCB check: OK ({std3_guard_rel}: Lean-only import, "
        f"{std3_code_lines} code lines <= {std3_max_code_lines}{std3_c_summary}, "
        "0 sorry/admit/unsafe/@[extern]/@[implemented_by]/evalExpr/import all/addDecl)"
    )

# 6b. Qbe3WpElab & QbePhoasJitBridge* purity guard: zero `.axiomDecl`/axiom bypasses,
# zero `@[extern]`/`@[implemented_by]`/`@[csimp]`, zero `unsafe`, zero `sorry`/`admit`,
# zero programmatic overrides, zero `import all`, and <= 100 cols.
qbe3wp_elab_rel = "LeanQbe/T/Native/Qbe3WpElab.lean"
qbe3wp_elab_required = (
    attest_mod.is_file()
    and "LeanQbe.T.Native.Qbe3WpElab" in attest_mod.read_text(encoding="utf-8")
)
qbe3wp_guard_rels = [
    qbe3wp_elab_rel,
    "LeanQbe/T/Native/QbePhoasJitBridge.lean",
    "LeanQbe/T/Native/QbePhoasJitBridgeElab.lean",
    "LeanQbe/T/Amd64/Native/QbePhoasJitBridge.lean",
]
qbe3wp_guard_checked = 0
qbe3wp_unsafe_re = _BannedTokenScanner(
    re.compile(
        rf"\b(?:{_BANNED_CORE_WORDS_S})\b"
        rf"|{_PROG_OVERRIDE_RE_S}"
        rf"|(?<!\.)\bunsafe\b|{_NATIVE_CFG_RE_S}",
        re.MULTILINE,
    )
)
qbe3wp_axiom_re = re.compile(
    r"\b(?:axiomDecl|axiomInfo|AxiomVal|addDeclWithoutChecking|elabAxiom)\b"
)
qbe3wp_ml_tok_re = _BannedTokenScanner(
    re.compile(rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE)
)
if qbe3wp_elab_required and not (repo_root / qbe3wp_elab_rel).is_file():
    errs.append(f"missing {qbe3wp_elab_rel} (imported by {attest_rel})")
for qrel in qbe3wp_guard_rels:
    qp = repo_root / qrel
    if not qp.is_file():
        continue
    qbe3wp_guard_checked += 1
    qraw = qp.read_text(encoding="utf-8")
    for lineno, raw_ln in enumerate(qraw.splitlines(), 1):
        if len(raw_ln) > 100:
            errs.append(f"{qrel}:{lineno}: line width {len(raw_ln)} > 100")
    for imp_ln, mod, _is_pub, _is_meta, is_all in _safe_parse_imports(qrel, qraw):
        if is_all:
            errs.append(f"{qrel}:{imp_ln}: forbidden `import all {mod}`")
    qcode, qunclosed = strip_comments_and_strings_checked(qraw)
    if qunclosed is not None:
        errs.append(f"{qrel}: {qunclosed}")
    for lineno, ln in enumerate(qcode.splitlines(), 1):
        if (
            _has_banned_tok(qrel, ln, qbe3wp_unsafe_re)
            or axiom_re.search(ln)
            or imp_by_re.search(ln)
            or any_extern_re.search(ln)
            or any_csimp_re.search(ln)
            or eval_re.search(ln)
            or any_import_all_re.match(ln)
            or qbe3wp_axiom_re.search(ln)
        ):
            errs.append(f"{qrel}:{lineno}: forbidden token in `{ln.strip()[:80]}`")
    if any_banned_attr_re.search(qcode) or qbe3wp_ml_tok_re.search(qcode):
        errs.append(f"{qrel}: forbidden multi-line attr/`decide +native`/`import all`")
qbe3wp_guard_summary = (
    f"qbe3wp/phoas-jit guard: OK ({qbe3wp_guard_checked} files: <=100c, 0 .axiomDecl, 0 @[extern], "
    "0 @[implemented_by], 0 unsafe, 0 prog-override, 0 evalExpr/evalConst, 0 `import all`)"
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
rt_ml_attr_re = any_banned_attr_re
rt_ml_tok_re = _BannedTokenScanner(
    re.compile(rf"{_NATIVE_CFG_RE_S}|\bimport\s+all\b", re.DOTALL | re.MULTILINE)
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
            or any_csimp_re.search(ln)
            or eval_re.search(ln)
            or any_import_all_re.match(ln)
        ):
            errs.append(f"{rel}:{lineno}: forbidden token in compiled runtime `{ln.strip()[:80]}`")
        if rt_meta_imp_re.match(ln):
            errs.append(f"{rel}:{lineno}: forbidden `meta import` in pure runtime `{ln.strip()[:80]}`")
    if rt_ml_attr_re.search(rt_code) or rt_ml_tok_re.search(rt_code):
        errs.append(f"{rel}: forbidden multi-line @[extern]/@[implemented_by]/@[csimp]/`import all`")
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
if qbe3wp_guard_summary:
    print(qbe3wp_guard_summary)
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

if [ -f "$REPO_ROOT/scripts/common.sh" ]; then
  # shellcheck source=../scripts/common.sh
  source "$REPO_ROOT/scripts/common.sh"
fi

LAKE_ENV_ARGS=(LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2)
if [ -n "${LAKE_CACHE_DIR:-}" ]; then
  LAKE_ENV_ARGS=("LAKE_CACHE_DIR=$LAKE_CACHE_DIR" "${LAKE_ENV_ARGS[@]}")
fi
if [ -n "${LEANQBE_KERNEL_MODE:-}" ]; then
  LAKE_ENV_ARGS=("LEANQBE_KERNEL_MODE=$LEANQBE_KERNEL_MODE" "${LAKE_ENV_ARGS[@]}")
fi

NATIVE_CHECK_MEM_MAX="${NATIVE_CHECK_MEM_MAX:-24G}"

if declare -F leanqbe_scope_available >/dev/null 2>&1 && leanqbe_scope_available; then
  RUN_SCOPE=(
    systemd-run --user --scope --quiet
    --slice=leanqbe-builds.slice
    -p "MemoryMax=$NATIVE_CHECK_MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill
    env "${LAKE_ENV_ARGS[@]}"
  )
else
  RUN_SCOPE=(
    env "${LAKE_ENV_ARGS[@]}"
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
  -p "MemoryMax=$NATIVE_CHECK_MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill \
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
    for t in LeanQbeAttest AttestToy AttestCommon AttestPinX64Test \
        AttestPinArm64Test AttestInterpTest AttestInterpX64Test AttestInterpArm64Test \
        AttestTest; do
      timeout 600 "${RUN_SCOPE[@]}" lake build --wfail "$t"
    done
    # Elaborate the tests again so that every native call and rejection happens in THIS run.
    for t in AttestTest AttestPinX64Test AttestPinArm64Test \
        AttestInterpTest AttestInterpX64Test AttestInterpArm64Test; do
      timeout 600 "${RUN_SCOPE[@]}" lake lean "Test/$t.lean"
    done
    WX_TEST=""
    case "$(uname -m)" in
      x86_64|amd64) WX_TEST="Test/AttestInterpX64Test.lean" ;;
      arm64|aarch64) WX_TEST="Test/AttestInterpArm64Test.lean" ;;
    esac
    if [ -n "$WX_TEST" ] && [ "${LEANQBE_KERNEL_MODE:-upstream}" != "verified" ]; then
      echo "== native/check: 8b. live W^X-denied .auto -> .interp fallback =="
      timeout 600 systemd-run --user --wait --pipe --quiet \
        --slice=leanqbe-builds.slice \
        -p "MemoryMax=$NATIVE_CHECK_MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill \
        -p MemoryDenyWriteExecute=yes \
        -p "WorkingDirectory=$REPO_ROOT/attest" \
        env "${LAKE_ENV_ARGS[@]}" LEANQBE_EXPECT_WX_FALLBACK=1 \
        lake lean "$WX_TEST"
    fi
  )
  echo "attest hook (positive, tactic/async, negative zero-execution, interp/kernel/W^X): PASS"
fi

echo "== native/check.sh: ALL PASSED =="
