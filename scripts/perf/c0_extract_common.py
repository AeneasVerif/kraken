#!/usr/bin/env python3
"""Shared pure-Python C0/C0++ source extraction & C99 flag utilities for LeanQbe.

Pure Python 3 stdlib only. Used by:
  - `scripts/perf/c0_8suite_profile.py`
  - `scripts/perf/stage_sundance_static.py`
  - `scripts/perf/kissat_lockstep_diff.py`
  - `bench/fastinterp/extract_c0_prog.py`
  - `bench/grind_checkers/extract_cutsat_c0.py`
  - `bench/kissat/extract_c0_direct.py`
  - `tools/roundtrip_audit/audit.py`
"""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys
from typing import Callable, Iterable, Sequence

C0_DIAG_IGNORED_PRAGMAS = (
    "#if defined(__clang__) || defined(__GNUC__)\n"
    '#pragma GCC diagnostic ignored "-Wunused-parameter"\n'
    '#pragma GCC diagnostic ignored "-Wunused-variable"\n'
    '#pragma GCC diagnostic ignored "-Wint-to-pointer-cast"\n'
    '#pragma GCC diagnostic ignored "-Wpointer-to-int-cast"\n'
    "#endif"
)

C0_C99_BASE_FLAGS: tuple[str, ...] = ("-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing")

BITBLAST_CORE_LEAN_FILES: list[str] = [
    f"LeanQbe/T/Examples/Bitblast/Src/{m}.lean"
    for m in ("Validate", "Aig", "Tseitin", "OpsCore", "OpsShiftMul", "OpsDivCpop", "Driver")
]
_CHECKER_SUB_BASE_FILES: list[str] = [
    "LeanQbe/T/Examples/GrindCheckers/CC/Program.lean",
    "LeanQbe/T/Examples/GrindCheckers/Linarith/LfkProgram.lean",
    "LeanQbe/T/Examples/GrindCheckers/Linarith/OrderProgram.lean",
    "LeanQbe/T/Examples/GrindCheckers/BvPoly/Program.lean",
]

C0_HEADER_RE = re.compile(r'c0_header!\s+"([^"]+)"\s+"((?:\\.|[^"\\])*)"', re.S)
CPP0_HEADER_RE = re.compile(r'(?:c0_header!|cpp0_header!)\s+"([^"]+)"\s+"((?:\\.|[^"\\])*)"', re.S)


def c0_c99_flags(
    root: pathlib.Path, *extra_inc: pathlib.Path, unused_fn: bool = False,
    werror: bool = True, unwind: bool = True,
) -> list[str]:
    """Return canonical C99 compiler flags for extracted C0 translation units."""
    flags = [*C0_C99_BASE_FLAGS]
    if werror:
        flags += ["-Wall", "-Wextra", "-Werror"]
    if not unwind:
        flags += ["-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fno-ident"]
    flags += ["-Wno-unused-variable", "-Wno-unused-but-set-variable", "-Wno-unused-parameter"]
    if unused_fn:
        flags.append("-Wno-unused-function")
    flags.append("-Wno-unused-command-line-argument")
    flags.append(f"-I{root / 'LeanQbe/T/Frontend/C0'}")
    flags.extend(f"-I{inc}" for inc in extra_inc)
    return flags


def run_c0_prog_extract(root: pathlib.Path, out_dir: pathlib.Path, target: str = "all") -> None:
    """Run `bench/fastinterp/extract_c0_prog.py` for `target` into `out_dir`."""
    subprocess.run(
        [sys.executable, "-B", str(root / "bench/fastinterp/extract_c0_prog.py"),
         "--root", str(root), "--out-dir", str(out_dir), "--target", target],
        check=True, stdout=subprocess.DEVNULL,
    )


def run_c0_direct_split(root: pathlib.Path, split_dir: pathlib.Path, target: str = "fidelity") -> None:
    """Run `bench/kissat/extract_c0_direct.py` `--split-dir` extraction."""
    subprocess.run(
        [sys.executable, "-B", str(root / "bench/kissat/extract_c0_direct.py"),
         "--target", target, "--split-dir", str(split_dir)],
        check=True, stdout=subprocess.DEVNULL,
    )


def unescape_lean_c0_str(raw: str, *, newlines: bool = True) -> str:
    """Decode Lean string escape sequences (`\\\"`, `\\n`, `\\t`, `\\\\`) into C source text."""
    s = raw.replace('\\"', '"')
    if newlines:
        s = s.replace("\\n", "\n").replace("\\t", "\t")
    return s.replace("\\\\", "\\")


def strip_c_comments(src: str) -> str:
    """Strip C `/* ... */` and `// ...` comments."""
    return re.sub(r"//[^\n]*", "", re.sub(r"/\*.*?\*/", "", src, flags=re.S))


def write_if_changed(path: pathlib.Path, text: str) -> bool:
    """Write UTF-8 text only when content changes so build timestamps stay intact."""
    if path.is_file() and path.read_text(encoding="utf-8") == text:
        return False
    path.write_text(text, encoding="utf-8")
    return True


def make_c0_block_re(
    macro_names: Sequence[str], *, allow_parens: bool = True, allow_elab_project: bool = False,
) -> re.Pattern[str]:
    """Build a compiled regex matching Lean C0/C0++ macro blocks `(name, body)`."""
    joined = "|".join(re.escape(m) for m in macro_names)
    opt_parens = r"(?:\s*\([^)]*\))?" if allow_parens else ""
    macro_arm = rf"(?:{joined}){opt_parens}\s+(?P<name>[A-Za-z0-9_]+)"
    head = rf"(?:{macro_arm}|(?:run_cmd\s+)?elabProjectC0{opt_parens}\s+`(?P<elab_name>[A-Za-z0-9_]+))" if allow_elab_project else macro_arm
    return re.compile(rf'{head}\s+"(?P<body>(?:\\.|[^"\\])*)"', re.S)


DEFAULT_C0_BLOCK_RE = make_c0_block_re(
    ("sundance_c0!", "grind_c0!", "rt_r1_c0!", "bitblast_c0!"), allow_parens=True, allow_elab_project=True,
)


def iter_c0_blocks(txt: str, pat: re.Pattern[str] = DEFAULT_C0_BLOCK_RE) -> list[tuple[int, str, str]]:
    """Return `[(start_offset, block_name, unescaped_body), ...]` matched in source order."""
    return [
        (m.start(), m.groupdict().get("name") or m.groupdict().get("elab_name") or "", unescape_lean_c0_str(m.group("body")))
        for m in pat.finditer(txt)
    ]


_CRP_RPN_ELAB_RE = re.compile(r"^\s*elab_crp_(bv64|int)_core!\s*$", re.M)


def _render_crp_rpn_c0(root: pathlib.Path, profile: str) -> tuple[str, str]:
    """Render `(block_name, c0_src)` from `CommRing/RpnProgCommon.lean` (`mkCommRingRpnProg`)."""
    common_txt = (
        root / "LeanQbe/T/Examples/GrindCheckers/CommRing/RpnProgCommon.lean"
    ).read_text(encoding="utf-8")
    str_lit_re = re.compile(r'"((?:\\.|[^"\\])*)"', re.S)

    def _lean_def_str(def_name: str) -> str:
        m = re.search(rf'def\s+{re.escape(def_name)}\s*:\s*String\s*:=\s*"((?:\\.|[^"\\])*)"', common_txt, re.S)
        if not m:
            raise RuntimeError(f"Missing `{def_name}` in CommRing/RpnProgCommon.lean")
        return unescape_lean_c0_str(m.group(1))

    tmpl = _lean_def_str("commRingRpnArithTemplate") + _lean_def_str("commRingRpnEvalTemplate")
    bn_src = _lean_def_str("crpIntBnSrc")
    cfg_name = "bv64RpnProgCfg" if profile == "bv64" else "intRpnProgCfg"
    cm = re.search(rf"def\s+{cfg_name}\s*:\s*CommRingRpnProgCfg\s+where\n(.*?)(?:\n\n|\n/--|\nend\b)", common_txt, re.S)
    if not cm:
        raise RuntimeError(f"Missing `{cfg_name}` in CommRing/RpnProgCommon.lean")
    fields: dict[str, str | bool] = {"prefixSrc": "", "extraInitHdr": "", "extraInitPool": ""}
    for fm in re.finditer(r"^  ([A-Za-z0-9_]+)\s*:=\s*(.*?)(?=\n  [A-Za-z0-9_]+\s*:=|\Z)", cm.group(1), re.M | re.S):
        key, rhs = fm.group(1), fm.group(2).strip()
        if rhs in ("true", "false"):
            fields[key] = rhs == "true"
        elif rhs == "crpIntBnSrc":
            fields[key] = bn_src
        else:
            fields[key] = "".join(unescape_lean_c0_str(sm.group(1)) for sm in str_lit_re.finditer(rhs))
    tag = str(fields["tag"])
    fallible = bool(fields["fallibleCombine"])
    mk_comb = lambda le: (
        f"  u64 kp1 = crp_{tag}_combine(work, unit, ttop, {le});\n  if (kp1 == 0ULL) {{ return 0ULL; }}\n  u64 k = kp1 - 1ULL;"
        if fallible else f"  u64 k = crp_{tag}_combine(work, unit, ttop, {le});"
    )
    repls = (
        ("@PREFIX_SRC@", str(fields["prefixSrc"])),
        ("@TAG@", tag),
        ("@POOL_UNITS@", str(fields["poolUnits"])),
        ("@COEF_ZERO@", str(fields["coefZero"])),
        ("@COEF_ONE@", str(fields["coefOne"])),
        ("@ADD_SUM_BODY@", str(fields["addSumBody"])),
        ("@COMB_EMPTY@", "1ULL" if fallible else "0ULL"),
        ("@COMB_SCAN_CHK@", "\n    if (j == 0ULL) { return 0ULL; }" if fallible else ""),
        ("@COMB_RET@", "k + 1ULL" if fallible else "k"),
        ("@OP_NEG_BODY@", str(fields["opNegBody"])),
        ("@ADDSUB_NEG_BODY@", str(fields["addsubNegBody"])),
        ("@COMB_CALL_AB@", mk_comb("alen + blen")),
        ("@MUL_PROD_BODY@", str(fields["mulProdBody"])),
        ("@COMB_CALL_CNT@", mk_comb("cnt")),
        ("@OP1_DECODE_STMT@", str(fields["op1DecodeStmt"])),
        ("@OP1_ZERO_COND@", str(fields["op1ZeroCond"])),
        ("@OP1_COEF_EXPR@", str(fields["op1CoefExpr"])),
        ("@MIN_WWORDS@", str(fields["minWwords"])),
        ("@UNIT_SHIFT@", str(fields["unitShift"])),
        ("@EXTRA_INIT_HDR@", str(fields["extraInitHdr"])),
        ("@EXTRA_INIT_POOL@", str(fields["extraInitPool"])),
    )
    src = tmpl
    for k, v in repls:
        src = src.replace(k, v)
    return ("crpBv64Core" if profile == "bv64" else "crpIntCore"), src


def iter_crp_rpn_blocks(root: pathlib.Path, txt: str) -> list[tuple[int, str, str]]:
    """Extract `elab_crp_{bv64,int}_core!` blocks rendered from `CommRing/RpnProgCommon.lean`."""
    out: list[tuple[int, str, str]] = []
    for m in _CRP_RPN_ELAB_RE.finditer(txt):
        bname, bsrc = _render_crp_rpn_c0(root, m.group(1))
        out.append((m.start(), bname, bsrc))
    return out


def strip_local_includes(src: str, hdr_names: set[str]) -> str:
    """Remove `#include "<hdr>"` directives naming already-inlined bundle headers."""
    return "\n".join(
        ln for ln in src.splitlines()
        if not ((m := re.match(r'^\s*#include\s+"([^"]+)"\s*$', ln)) and m.group(1) in hdr_names)
    )


def expand_local_includes(src: str, headers: dict[str, str]) -> str:
    """Replace `#include "<hdr>"` lines inline using extracted header contents."""
    if not headers:
        return src
    return "\n".join(
        headers[m.group(1)] if ((m := re.match(r'^\s*#include\s+"([^"]+)"\s*$', ln)) and m.group(1) in headers) else ln
        for ln in src.splitlines()
    )


def collect_c0_headers(
    root: pathlib.Path, rel_files: Sequence[str], *, include_cpp0: bool = False, strip_cpp0_alloc_decls: bool = False,
) -> dict[str, str]:
    """Collect `{header_filename: body}` from `c0_header!` (and optionally `cpp0_header!`) macros."""
    hdr_re = CPP0_HEADER_RE if include_cpp0 else C0_HEADER_RE
    headers: dict[str, str] = {}
    for rel in rel_files:
        txt = (root / rel).read_text(encoding="utf-8")
        for m in hdr_re.finditer(txt):
            hname, hbody = m.group(1), unescape_lean_c0_str(m.group(2))
            if strip_cpp0_alloc_decls and hname.endswith(".hpp"):
                # `cpp0.h` already declares `c0_calloc(void *, ...)` / `c0_free(void *, ...)`.
                hbody = re.sub(r"^\s*(?:u64\s+c0_calloc|void\s+c0_free)\s*\(C0Heap\s*\*[^;]+;\s*$", "", hbody, flags=re.M)
            headers[hname] = hbody
    return headers


def extract_c0_headers(
    root: pathlib.Path, rel_files: Sequence[str], inc_dir: pathlib.Path, *,
    include_cpp0: bool = False, strip_cpp0_alloc_decls: bool = False,
) -> pathlib.Path:
    """Write `#pragma once`-guarded extracted C0/C0++ headers into `inc_dir`."""
    inc_dir.mkdir(parents=True, exist_ok=True)
    for hname, hbody in collect_c0_headers(root, rel_files, include_cpp0=include_cpp0, strip_cpp0_alloc_decls=strip_cpp0_alloc_decls).items():
        (inc_dir / hname).write_text(f"#pragma once\n{hbody}\n", encoding="utf-8")
    return inc_dir


def find_matching_brace_end(src: str, open_brace_pos: int) -> int:
    """Return index immediately after the matching `}` for the `{` at `open_brace_pos`."""
    depth, pos = 0, open_brace_pos
    while pos < len(src):
        ch = src[pos]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    return pos


def extract_named_c_fns(
    src: str, names: Sequence[str] | set[str], *, ret_types: str = "u64|i64|u32|i32|void|bool",
    preserve_source_order: bool = False, fn_prefix: str = "", source_desc: str = "C0 source",
) -> list[str]:
    """Extract top-level C function definitions by exact name via brace matching."""
    if preserve_source_order:
        wanted, kept, seen = set(names), [], set()
        fn_re = re.compile(rf"^(?:{ret_types})\s+({re.escape(fn_prefix)}[A-Za-z0-9_]+)\s*\([^)]*\)\s*\{{", re.M)
        for fm in fn_re.finditer(src):
            if fm.group(1) in wanted:
                seen.add(fm.group(1))
                kept.append(src[fm.start() : find_matching_brace_end(src, fm.end() - 1)])
        if wanted - seen:
            raise RuntimeError(f"Missing functions in {source_desc}: {sorted(wanted - seen)}")
        return kept
    out: list[str] = []
    for name in names:
        m = re.search(rf"^(?:{ret_types})\s+{re.escape(name)}\s*\([^{{]*\{{", src, re.M)
        if not m:
            raise RuntimeError(f"function {name} not found in {source_desc}")
        out.append(src[m.start() : find_matching_brace_end(src, m.end() - 1)])
    return out


def strip_named_c_fns(src: str, drop_fns: Iterable[str], *, ret_types: str = "u64|i64|u32|i32|u8|i8|void|bool") -> str:
    """Remove named top-level C function definitions from `src`."""
    body = src
    for dfn in drop_fns:
        dm = re.search(rf"^(?:{ret_types})\s+{re.escape(dfn)}\s*\([^;{{}}]*\)\s*\{{", body, re.M)
        if dm:
            body = body[: dm.start()] + body[find_matching_brace_end(body, dm.end() - 1) :]
    return body


def extract_bn_c0(
    root: pathlib.Path, wanted_bn: Sequence[str] | set[str], dest: pathlib.Path | None = None, *,
    block_re: re.Pattern[str] = DEFAULT_C0_BLOCK_RE, preserve_source_order: bool = True,
) -> pathlib.Path | list[str]:
    """Extract requested `bn_*` BigNum helpers from `LcnfC0BigNum.lean`."""
    if dest is not None and dest.is_file():
        return dest
    blocks = iter_c0_blocks((root / "LeanQbe/T/LeanLCNF/LcnfC0BigNum.lean").read_text(encoding="utf-8"), block_re)
    if not blocks:
        raise RuntimeError("Failed to locate rt_r1_c0! block in LcnfC0BigNum.lean")
    r1_body = blocks[0][2] if preserve_source_order else "\n".join(body for _, _, body in blocks)
    fns = extract_named_c_fns(
        r1_body, wanted_bn, ret_types="u64|i64|u32|i32|void|bool" if preserve_source_order else "u64|i64|void",
        preserve_source_order=preserve_source_order, fn_prefix="bn_" if preserve_source_order else "", source_desc="LcnfC0BigNum.lean",
    )
    if dest is None:
        return fns
    dest.write_text("\n\n".join(['#include "c0.h"\n', *fns]) + "\n", encoding="utf-8")
    return dest


def dump_c0_tu(
    root: pathlib.Path, rel_files: Sequence[str], dest: pathlib.Path, *,
    block_re: re.Pattern[str] = DEFAULT_C0_BLOCK_RE, is_cpp: bool = False,
    only_blocks: dict[str, set[str]] | set[str] | None = None, drop_fns: set[str] | None = None,
    weak_fn_prefix: str | None = None, weak_rel_filter: Sequence[str] | set[str] | None = BITBLAST_CORE_LEAN_FILES,
    require_match: bool = True, inline_headers: bool = False,
    extra_blocks_fn: Callable[[str], list[tuple[int, str, str]]] | None = None,
) -> pathlib.Path:
    """Dump or bundle extracted C0/C0++ blocks across `rel_files` into one C/C++ TU."""
    if not inline_headers and dest.is_file():
        return dest
    fn_def_re = re.compile(r"^(?:u64|i64|u32|i32|u8|i8|void|bool)\s+([A-Za-z0-9_]+)\s*\([^;{}]*\)\s*\{", re.M)
    headers = collect_c0_headers(root, rel_files, include_cpp0=False) if inline_headers else {}
    hdr_set = set(headers)
    weak_set = set(weak_rel_filter) if weak_rel_filter is not None else set()
    parts: list[str] = ['#include "cpp0.h"\n' if is_cpp else '#include "c0.h"\n']
    parts.extend(f"/* === {hn} === */\n{hb}\n" for hn, hb in headers.items())
    matched_total = 0
    for rel in rel_files:
        txt = (root / rel).read_text(encoding="utf-8")
        allowed = only_blocks.get(rel) if isinstance(only_blocks, dict) else only_blocks
        f_blocks = [*iter_c0_blocks(txt, block_re), *iter_crp_rpn_blocks(root, txt)]
        if extra_blocks_fn is not None:
            f_blocks.extend(extra_blocks_fn(txt))
        f_blocks.sort(key=lambda x: x[0])
        matched = 0
        for _, bname, body in f_blocks:
            if allowed is not None and bname not in allowed:
                continue
            matched += 1
            matched_total += 1
            if drop_fns:
                body = strip_named_c_fns(body, drop_fns)
            if weak_fn_prefix and (not weak_set or rel in weak_set):
                pragmas = [f"#pragma weak {fm.group(1)}" for fm in fn_def_re.finditer(body) if fm.group(1).startswith(weak_fn_prefix)]
                if pragmas:
                    body = "\n".join(pragmas) + "\n" + body
            if inline_headers:
                parts.append(f"/* === block {bname} === */\n{strip_local_includes(body, hdr_set)}\n")
            else:
                parts.append(f"/* {rel}:{bname} */\n{body}\n")
        if not inline_headers and require_match and matched == 0:
            raise RuntimeError(f"Failed to extract C0 block(s) from {rel} (allowed={allowed})")
    if inline_headers and matched_total == 0:
        raise RuntimeError(f"no C0 blocks extracted for {dest}")
    dest.write_text("\n".join(parts), encoding="utf-8")
    return dest


def extract_c0_bundle(
    root: pathlib.Path, rel_files: Sequence[str], out_file: pathlib.Path, *,
    block_re: re.Pattern[str], extra_blocks_fn: Callable[[str], list[tuple[int, str, str]]] | None = None,
    only_blocks: set[str] | None = None,
) -> pathlib.Path:
    """Bundle `c0_header!` definitions and C0 blocks inline into a standalone `.c` TU."""
    return dump_c0_tu(
        root, rel_files, out_file, block_re=block_re, only_blocks=only_blocks,
        inline_headers=True, extra_blocks_fn=extra_blocks_fn,
    )


def _extract_checker_suite_c0(
    root: pathlib.Path, out_dir: pathlib.Path, prefix: str, hdr_files: Sequence[str],
    bn_fns: set[str], sub_files: Sequence[str], core_files: Sequence[str], *,
    drop_fns: set[str] | None = None, weak_fn_prefix: str | None = None,
    only_blocks: dict[str, set[str]] | None = None,
) -> tuple[pathlib.Path, list[pathlib.Path]]:
    inc_dir = extract_c0_headers(root, hdr_files, out_dir / f"{prefix}_inc")
    bn_c = extract_bn_c0(root, bn_fns, out_dir / f"{prefix}_bn.c")
    assert isinstance(bn_c, pathlib.Path)
    sub_c = dump_c0_tu(root, sub_files, out_dir / f"{prefix}_sub.c", drop_fns=drop_fns, weak_fn_prefix=weak_fn_prefix)
    chk_c = dump_c0_tu(root, core_files, out_dir / f"{prefix}_core.c", only_blocks=only_blocks)
    return inc_dir, [root / "bench/fastinterp/lrat_bytes_c.c", bn_c, sub_c, chk_c]


def extract_sundance_check_c0(root: pathlib.Path, out_dir: pathlib.Path) -> tuple[pathlib.Path, list[pathlib.Path]]:
    """Extract pure C99 C0 TUs for `sundanceCheckModule` (145 verified functions)."""
    return _extract_checker_suite_c0(
        root, out_dir, "sundance_chk", ["LeanQbe/T/Examples/Sundance/Check/Header.lean"],
        {"bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp", "bn_add", "bn_mul"},
        _CHECKER_SUB_BASE_FILES,
        [f"LeanQbe/T/Examples/Sundance/Check/{m}.lean" for m in ("Validate", "Rules", "SubCcLfk", "SubBvpLrat", "Full")],
    )


def extract_checkcore_ext_c0(root: pathlib.Path, out_dir: pathlib.Path) -> tuple[pathlib.Path, list[pathlib.Path]]:
    """Extract pure C99 C0 TUs for unified `checkCoreExtMod` (`cpc_check_sundance_core_bytes`)."""
    # Guard against duplicate `cpc_dispatch_rule`: skip DispatchFail/CtrlEntry in Replay.lean (`SubAcCrpLia.lean` defines it).
    return _extract_checker_suite_c0(
        root, out_dir, "checkcore_ext",
        ["LeanQbe/T/Examples/Cpc/CheckCore/Src/Header.lean", "LeanQbe/T/Examples/Cpc/CheckCore/Src/RulesHeader.lean",
         "LeanQbe/T/Examples/Bitblast/Src/Header.lean"],
        {"bn_trim", "bn_copy", "bn_zero", "bn_cmp_fixed", "bn_cmp", "bn_add", "bn_add_one", "bn_sub", "bn_mul", "bn_divmod"},
        [*_CHECKER_SUB_BASE_FILES,
         "LeanQbe/T/Examples/GrindCheckers/AC/Program.lean",
         "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramFast.lean",
         "LeanQbe/T/Examples/GrindCheckers/Cutsat/ProgramBn.lean",
         "LeanQbe/T/Examples/GrindCheckers/CommRing/MonProg.lean",
         "LeanQbe/T/Examples/GrindCheckers/CommRing/Bv64Prog.lean",
         "LeanQbe/T/Examples/GrindCheckers/CommRing/IntProg.lean",
         *BITBLAST_CORE_LEAN_FILES],
        [f"LeanQbe/T/Examples/Cpc/CheckCore/Src/{m}.lean" for m in (
            "Validate", "ValidateExt", "Rules", "SubCcLfk", "RulesArray", "SubBvpLrat", "SubArt", "Replay", "SubAcCrpLia"
        )],
        drop_fns={"bv_solve_bytes"}, weak_fn_prefix="bv_",
        only_blocks={"LeanQbe/T/Examples/Cpc/CheckCore/Src/Replay.lean": {"cpc_replay"}},
    )
