#!/usr/bin/env python3
"""Guard Pack64VMStep / Pack64VM against LLVM SimplifyCFG switch cliffs and out-of-line VM calls.

Checks two levels:
1. Lean source (`LeanQbe/T/FastInterp/Pack64VMStep.lean`, falling back to `Pack64VM.lean`
   if unsplit):
   - `stepPacked` primary opcode `match` has at most `--max-primary-arms` (default 42)
     integer literal arms plus at most one `_` wildcard fallback, and its literals are
     disjoint from `stepPackSecondary`.
2. Built C object(s) (`.lake/build/ir/LeanQbe/T/FastInterp/Pack64VMStep.c.o.export` / `.c.o`
   and `Pack64VM.c.o.export` / `.c.o`, or `--obj`, or `--compile-c`):
   - `stepPacked` / `stepPacked___redArg` compiles primary dispatch to a full 256-entry
     jump table (`.rodata` >= `0x400` bytes when per-function rodata sections exist), uses
     indirect `jmp *` (x86-64) or `br` (aarch64), and has no range-split `cmp`+`ja`/`jbe`
     guard before its primary indirect jump.
   - `runPackedLoop___redArg` executes via indirect jump-table branches (`>= --min-indirect-jmps`,
     default 2, e.g. raised for Track B tail-duplication checks).
   - Hot VM functions (`stepPacked*`, `stepPackSecondary*`, `stepSuper*`, `runPackedLoop*`,
     `stepPackCold*`, excluding `___boxed` and `___splitter`) contain 0 out-of-line calls to
     `Mem`, `Frame`, `ByteArrayLE`, `uget`/`uset`, `ld*`/`st*`/`pg*`/`pb*`/`ps*`/`pimm`/`decC`,
     or unexpected non-allowlisted functions.

When no built `.o` exists (and neither `--require-built` nor `--compile-c` is set), the
object-level check gracefully skips and exits 0 so static preflight checks remain fast.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Sequence


DEFAULT_WARM_IR_DIR = (
    Path.home()
    / ".cache"
    / "lean-qbe"
    / "warm-main-wt"
    / ".lake"
    / "build"
    / "ir"
    / "LeanQbe"
    / "T"
    / "FastInterp"
)


HOT_FUNC_PREFIXES = (
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepPackSecondary",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepSuperPair",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepSuperTriple",
    "lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold",
)

ALLOWED_VM_CALL_SUBSTRS = (
    "VM_execCall",
    "VM_execRet",
    "CallBank_execCall",
    "CallBank_execRet",
    "VM_vmMulHi64",
    "stepPackCold",
    "stepPackLimb",
    "stepPackNatDiv",
)

ALLOWED_COLD_ONLY_SUBSTRS = (
    "VM_stepCold",
)

FORBIDDEN_CALL_RE = re.compile(
    r"(?:Mem|Frame|ByteArray|uget|uset|_ld[0-9]|_st[0-9]|_pg[0-9]|_pb[0-9]|_ps[0-9]|"
    r"_pimm|_decC|decodeWord)",
    re.IGNORECASE,
)

ALLOWED_LEAN_RUNTIME_RE = re.compile(
    r"^(?:lean_(?:alloc|copy|dec|inc|free|mark|mk|box|unbox|nat|uint|int|array|"
    r"byte_array|sarray|panic|internal_panic)|memcpy|memmove|memset|__memcpy|__memset)(?:$|_|@)"
)

SYM_HEADER_RE = re.compile(r"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$")
X86_INDIRECT_JMP_RE = re.compile(r"\bjmpq?\s+\*(?:%|\()")
ARM64_INDIRECT_BR_RE = re.compile(r"\bbr\s+x[0-9]+")
X86_RELOC_RE = re.compile(r"\bR_X86_64_(?:PLT32|PC32|GOTPCREL|GOTPCRELX|REX_GOTPCRELX)\s+(\S+)")
X86_DIRECT_CALL_JMP_RE = re.compile(r"\b(?:callq?|jmpq?)\s+[0-9a-fA-F]+\s+<([^>+]+)")
ARM64_CALL_RE = re.compile(r"\bR_AARCH64_(?:CALL26|JUMP26)\s+(\S+)")
ARM64_DIRECT_BL_RE = re.compile(r"\bbl\s+[0-9a-fA-F]+\s+<([^>+]+)")
X86_CMP_RE = re.compile(r"\bcmp[blwq]?\b")
X86_RANGE_JCC_RE = re.compile(r"\bj(?:a|ae|b|be|l|le|g|ge)\b")


@dataclass
class SourceCheckResult:
    primary_literals: list[int]
    primary_wildcards: int
    secondary_literals: list[int]
    errors: list[str] = field(default_factory=list)


@dataclass
class ObjCheckResult:
    checked_funcs: list[str]
    step_packed_syms: list[str]
    run_loop_syms: list[str]
    indirect_jmp_counts: dict[str, int]
    rodata_sizes: dict[str, int]
    errors: list[str] = field(default_factory=list)


@dataclass(frozen=True)
class _GitFreshnessIndex:
    is_git_repo: bool
    repo_root: Path | None
    dirty_paths: frozenset[str]
    commit_times: dict[str, int]


@dataclass(frozen=True)
class ArtifactFreshness:
    artifact: Path
    source: Path
    origin: str
    stale: bool
    artifact_mtime: float
    source_mtime: float | None
    reason: str = ""


def strip_lean_comments_keep_layout(text: str) -> str:
    """Replace Lean `--` and nested `/- ... -/` comments with spaces, keeping layout."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _extract_decl_lines(clean_lines: list[str], name: str) -> list[str]:
    decl_pat = re.compile(rf"^@?.*?\bdef\s+{re.escape(name)}\b")
    stop_pat = re.compile(
        r"^(?:@\[|(?:public|private|protected)\s+(?:def|theorem|lemma|structure|inductive)\b|"
        r"(?:def|theorem|lemma|structure|inductive|section|namespace|end)\b)"
    )
    start = None
    for idx, line in enumerate(clean_lines):
        if decl_pat.search(line) and not line.startswith(" "):
            start = idx
            break
    if start is None:
        return []
    end = len(clean_lines)
    for idx in range(start + 1, len(clean_lines)):
        line = clean_lines[idx]
        if stop_pat.match(line):
            end = idx
            break
    return clean_lines[start:end]


def _extract_pb0_match_arms(decl_lines: list[str]) -> tuple[list[int], int]:
    """Return `(literal_arms, wildcard_count)` for the top-level `pb0` match in `decl_lines`."""
    match_pat = re.compile(r"^(\s*)match\b.*\bpb0\b.*\bwith\s*$")
    match_idx = None
    indent = ""
    for idx, line in enumerate(decl_lines):
        m = match_pat.match(line)
        if m:
            match_idx = idx
            indent = m.group(1)
            break
    if match_idx is None:
        return [], 0

    literals: list[int] = []
    wildcards = 0
    arm_prefix = indent + "| "
    arm_bare = indent + "|"
    for line in decl_lines[match_idx + 1 :]:
        if not line.strip():
            continue
        leading = len(line) - len(line.lstrip(" "))
        if leading < len(indent):
            break
        if leading == len(indent) and not (
            line.startswith(arm_prefix) or line.startswith(arm_bare)
        ):
            break
        if leading == len(indent) and line.lstrip(" ").startswith("|") and "=>" in line:
            lhs = line.lstrip(" ")[1:].split("=>", 1)[0]
            for pat in lhs.split("|"):
                tok = pat.strip()
                if tok == "_":
                    wildcards += 1
                elif re.fullmatch(r"(?:0x[0-9a-fA-F]+|[0-9]+)", tok):
                    literals.append(int(tok, 0))
    return literals, wildcards


def analyze_pack64_source(
    text: str,
    max_primary_arms: int = 42,
    source_name: str = "Pack64VMStep.lean",
) -> SourceCheckResult:
    """Validate Lean source primary dispatch size and disjointness for `Pack64VMStep.lean`."""
    clean = strip_lean_comments_keep_layout(text)
    lines = clean.splitlines()
    errors: list[str] = []

    step_lines = _extract_decl_lines(lines, "stepPacked")
    if not step_lines:
        errors.append(f"{source_name}: could not find `def stepPacked`")
        return SourceCheckResult([], 0, [], errors)

    prim_lits, prim_wild = _extract_pb0_match_arms(step_lines)
    if not prim_lits:
        errors.append(
            f"{source_name}: could not find `match ... pb0 ... with` literal arms in stepPacked"
        )
    if len(prim_lits) > max_primary_arms:
        errors.append(
            f"{source_name}: stepPacked has {len(prim_lits)} literal arms > max {max_primary_arms} "
            "(primary 256-entry switch cliff risk)"
        )
    if len(prim_lits) != len(set(prim_lits)):
        errors.append(f"{source_name}: duplicate opcode literal in stepPacked")
    if prim_wild > 1:
        errors.append(
            f"{source_name}: stepPacked has {prim_wild} wildcard `_` arms (expected <= 1)"
        )

    sec_lines = _extract_decl_lines(lines, "stepPackSecondary")
    sec_lits, _ = _extract_pb0_match_arms(sec_lines)
    if sec_lines and not sec_lits:
        errors.append(f"{source_name}: could not find literal arms in stepPackSecondary")
    overlap = sorted(set(prim_lits) & set(sec_lits))
    if overlap:
        errors.append(
            f"{source_name}: primary stepPacked and stepPackSecondary share opcodes {overlap}"
        )
    if len(sec_lits) != len(set(sec_lits)):
        errors.append(f"{source_name}: duplicate opcode literal in stepPackSecondary")
    all_lits = set(prim_lits) | set(sec_lits)
    bad_range = sorted(op for op in all_lits if op < 0 or op > 255)
    if bad_range:
        errors.append(
            f"{source_name}: opcode(s) {bad_range} violate 256-way uint8 table domain (0..255)"
        )

    return SourceCheckResult(prim_lits, prim_wild, sec_lits, errors)


def parse_section_rodata_sizes(objdump_h: str) -> dict[str, int]:
    """Parse `.rodata.<sym>` and `.data.rel.ro.<sym>._p64_jt` jump-table section sizes."""
    sizes: dict[str, int] = {}
    pat = re.compile(r"^\s*\d+\s+\.(?:rodata|data\.rel\.ro)\.(\S+)\s+([0-9a-fA-F]+)\b")
    for line in objdump_h.splitlines():
        m = pat.match(line)
        if m:
            sym = re.sub(r"\._p64_jt$", "", m.group(1))
            sz = int(m.group(2), 16)
            sizes[sym] = max(sizes.get(sym, 0), sz)
    return sizes


def parse_disassembly_funcs(objdump_dr: str) -> dict[str, list[str]]:
    """Group `objdump -dr` lines by function symbol `<name>:`."""
    funcs: dict[str, list[str]] = {}
    cur: str | None = None
    for line in objdump_dr.splitlines():
        if line.startswith("Disassembly of section ") or ":\tfile format " in line or ":     file format " in line:
            cur = None
            continue
        m = SYM_HEADER_RE.match(line)
        if m:
            cur = m.group(1)
            funcs[cur] = []
        elif cur is not None:
            funcs[cur].append(line)
    return funcs


def _normalize_sym(raw: str) -> str:
    sym = raw.split("@", 1)[0]
    sym = re.sub(r"[+-]0x[0-9a-fA-F]+$", "", sym)
    return sym


def _is_hot_vm_symbol(sym: str) -> bool:
    if "___boxed" in sym or "_match__" in sym or "_splitter" in sym or "___lam__" in sym:
        return False
    return any(sym.startswith(prefix) for prefix in HOT_FUNC_PREFIXES)


def _is_tail_thunk_wrapper(lines: list[str], base_sym: str) -> bool:
    """Return True for non-redArg thunks that only marshal args and jmp to `<base>___redArg`."""
    nonempty = [ln for ln in lines if ln.strip() and not ln.strip().startswith("Disassembly")]
    if len(nonempty) > 25:
        return False
    red_sym = f"{base_sym}___redArg"
    return any(red_sym in ln for ln in nonempty)


def _detect_arch(objdump_dr: str, funcs: dict[str, list[str]]) -> str:
    if "file format elf64-littleaarch64" in objdump_dr or "elf64-aarch64" in objdump_dr:
        return "aarch64"
    for lines in funcs.values():
        for ln in lines[:40]:
            if ARM64_CALL_RE.search(ln) or ARM64_INDIRECT_BR_RE.search(ln):
                return "aarch64"
    return "x86_64"


def _extract_called_symbols(sym: str, lines: list[str], arch: str) -> list[str]:
    targets: list[str] = []
    for ln in lines:
        m = X86_RELOC_RE.search(ln) if arch == "x86_64" else ARM64_CALL_RE.search(ln)
        if m:
            tgt = _normalize_sym(m.group(1))
            if (
                tgt.startswith(".rodata")
                or tgt.startswith(".text")
                or tgt.startswith(".data.rel.ro")
                or tgt == sym
            ):
                continue
            targets.append(tgt)
            continue
        dm = (
            X86_DIRECT_CALL_JMP_RE.search(ln)
            if arch == "x86_64"
            else ARM64_DIRECT_BL_RE.search(ln)
        )
        if dm:
            tgt = _normalize_sym(dm.group(1))
            if tgt != sym and not tgt.startswith("."):
                targets.append(tgt)
    return targets


def _check_allowed_call(caller: str, target: str) -> str | None:
    if FORBIDDEN_CALL_RE.search(target):
        return f"forbidden out-of-line call `{target}` inside `{caller}`"
    if ALLOWED_LEAN_RUNTIME_RE.match(target):
        return None
    if any(sub in target for sub in ALLOWED_VM_CALL_SUBSTRS):
        return None
    if "stepPackCold" in caller and any(sub in target for sub in ALLOWED_COLD_ONLY_SUBSTRS):
        return None
    if target.startswith(caller + "___"):
        return None
    return f"unexpected out-of-line call `{target}` inside `{caller}`"


def _has_range_split_before_first_indirect_jmp(lines: list[str]) -> bool:
    """Detect SimplifyCFG range-splitting `cmp` + `ja`/`jbe` guard before the first `jmp *`."""
    saw_cmp = False
    for ln in lines:
        if X86_INDIRECT_JMP_RE.search(ln):
            return False
        if X86_CMP_RE.search(ln):
            saw_cmp = True
        elif saw_cmp and X86_RANGE_JCC_RE.search(ln):
            return True
    return False


def analyze_pack64_objdump(
    objdump_h: str,
    objdump_dr: str,
    min_loop_indirect_jmps: int = 2,
    min_step_indirect_jmps: int = 1,
    require_step_packed: bool = True,
    require_run_loop: bool = True,
) -> ObjCheckResult:
    """Inspect `objdump -h` and `objdump -dr` outputs for Pack64VMStep / Pack64VM binary invariants."""
    rodata_sizes = parse_section_rodata_sizes(objdump_h)
    funcs = parse_disassembly_funcs(objdump_dr)
    arch = _detect_arch(objdump_dr, funcs)
    errors: list[str] = []

    hot_syms = sorted(sym for sym in funcs if _is_hot_vm_symbol(sym))
    if not hot_syms:
        return ObjCheckResult(
            [], [], [], {}, rodata_sizes, ["no Pack64VMStep/Pack64VM hot symbols found in object"]
        )

    jmp_re = X86_INDIRECT_JMP_RE if arch == "x86_64" else ARM64_INDIRECT_BR_RE
    indirect_counts: dict[str, int] = {}

    for sym in hot_syms:
        lines = funcs[sym]
        indirect_counts[sym] = sum(1 for ln in lines if jmp_re.search(ln))
        seen_err_targets: set[str] = set()
        for tgt in _extract_called_symbols(sym, lines, arch):
            err = _check_allowed_call(sym, tgt)
            if err and tgt not in seen_err_targets:
                seen_err_targets.add(tgt)
                errors.append(err)

    step_syms = [
        sym for sym in hot_syms
        if sym.endswith("stepPacked___redArg") or sym.endswith("stepPacked")
        if not _is_tail_thunk_wrapper(funcs[sym], sym)
    ]
    if require_step_packed and not step_syms:
        errors.append("missing primary `stepPacked` symbol in Pack64VMStep/Pack64VM object")
    for sym in step_syms:
        cnt = indirect_counts.get(sym, 0)
        if cnt < min_step_indirect_jmps:
            errors.append(
                f"{sym}: has {cnt} indirect jump(s) < required {min_step_indirect_jmps} "
                "(jump table collapsed or unvectorized)"
            )
        if sym in rodata_sizes and rodata_sizes[sym] < 0x400:
            errors.append(
                f"{sym}: .rodata jump table size 0x{rodata_sizes[sym]:x} < 0x400 "
                "(256-entry primary switch table was split or shrunk)"
            )
        if arch == "x86_64" and _has_range_split_before_first_indirect_jmp(funcs[sym]):
            errors.append(
                f"{sym}: range-check cmp+jcc precedes primary `jmp *` "
                "(LLVM SimplifyCFG switch cliff detected)"
            )

    loop_syms = [
        sym for sym in hot_syms
        if sym.endswith("runPackedLoop___redArg") or sym.endswith("runPackedLoop")
        if not _is_tail_thunk_wrapper(funcs[sym], sym)
    ]
    if require_run_loop and not loop_syms:
        errors.append("missing `runPackedLoop` symbol in Pack64VM object")
    for sym in loop_syms:
        cnt = indirect_counts.get(sym, 0)
        if cnt < min_loop_indirect_jmps:
            errors.append(
                f"{sym}: has {cnt} indirect jump(s) < required {min_loop_indirect_jmps}"
            )
        if sym in rodata_sizes and rodata_sizes[sym] < 0x200:
            errors.append(
                f"{sym}: .rodata jump table size 0x{rodata_sizes[sym]:x} < 0x200 "
                "(128-entry unified dispatch table missing in loop)"
            )
        if arch == "x86_64" and _has_range_split_before_first_indirect_jmp(funcs[sym]):
            errors.append(
                f"{sym}: range-check cmp+jcc precedes primary `jmp *` "
                "(LLVM SimplifyCFG switch cliff detected)"
            )

    return ObjCheckResult(hot_syms, step_syms, loop_syms, indirect_counts, rodata_sizes, errors)


def find_lean_src(root: Path, explicit_src: str | None) -> Path:
    if explicit_src:
        return Path(explicit_src)
    step_src = root / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
    if step_src.is_file():
        return step_src
    vm_src = root / "LeanQbe/T/FastInterp/Pack64VM.lean"
    if vm_src.is_file():
        return vm_src
    return step_src


def _find_first_file(root: Path, rels: tuple[str, ...]) -> Path | None:
    for rel in rels:
        cand = root / rel
        if cand.is_file():
            return cand
    return None


def resolve_warm_ir_dir(warm_dir: Path | None = None) -> Path | None:
    """Resolve `warm-main-wt` FastInterp IR dir from either a worktree root or IR dir."""
    cand = warm_dir if warm_dir is not None else DEFAULT_WARM_IR_DIR
    nested = cand / ".lake/build/ir/LeanQbe/T/FastInterp"
    if nested.is_dir():
        return nested
    if cand.is_dir():
        return cand
    return None


def _artifact_mtime(art_path: Path) -> float:
    """Return effective build timestamp, honoring Lake `.trace` / `.hash` restore times."""
    art_mtime = art_path.stat().st_mtime
    for suffix in (".trace", ".hash"):
        sidecar = art_path.with_name(art_path.name + suffix)
        if sidecar.is_file():
            try:
                art_mtime = max(art_mtime, sidecar.stat().st_mtime)
            except OSError:
                pass
    return art_mtime


def _pick_newer_artifact(
    local_cand: Path | None, warm_cand: Path | None
) -> tuple[Path, str] | None:
    if local_cand is not None and warm_cand is not None:
        try:
            if _artifact_mtime(warm_cand) > _artifact_mtime(local_cand):
                return (warm_cand, "warm")
        except OSError:
            pass
        return (local_cand, "local")
    if local_cand is not None:
        return (local_cand, "local")
    if warm_cand is not None:
        return (warm_cand, "warm")
    return None


def select_built_objs_with_origin(
    root: Path,
    explicit_objs: list[str] | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path | None = None,
) -> list[tuple[Path, str]]:
    """Select `(obj_path, origin)` per FastInterp module, preferring newer local vs warm."""
    if explicit_objs:
        return [(Path(p), "explicit") for p in explicit_objs]
    local_ir = root / ".lake/build/ir/LeanQbe/T/FastInterp"
    warm_ir = resolve_warm_ir_dir(warm_dir) if allow_warm_fallback else None
    if warm_ir is not None:
        try:
            if warm_ir.resolve() == local_ir.resolve():
                warm_ir = None
        except OSError:
            pass
    selected: list[tuple[Path, str]] = []
    for target in ("Pack64VMStep", "Pack64VM"):
        rels = (f"{target}.c.o.export", f"{target}.c.o")
        local_cand = _find_first_file(local_ir, rels) if local_ir.is_dir() else None
        warm_cand = _find_first_file(warm_ir, rels) if warm_ir is not None else None
        picked = _pick_newer_artifact(local_cand, warm_cand)
        if picked is not None:
            selected.append(picked)
    return selected


def find_built_objs(
    root: Path,
    explicit_objs: list[str] | None = None,
    *,
    allow_warm_fallback: bool = False,
    warm_dir: Path | None = None,
) -> list[Path]:
    return [
        p
        for p, _ in select_built_objs_with_origin(
            root,
            explicit_objs,
            allow_warm_fallback=allow_warm_fallback,
            warm_dir=warm_dir,
        )
    ]


def find_built_obj(root: Path, explicit_obj: str | None) -> Path | None:
    if explicit_obj:
        return Path(explicit_obj)
    objs = find_built_objs(root, None)
    return objs[0] if objs else None


def select_default_c_files_with_origin(
    root: Path,
    explicit_c_files: list[str] | None = None,
    *,
    allow_warm_fallback: bool = True,
    warm_dir: Path | None = None,
) -> list[tuple[Path, str]]:
    """Select `(c_path, origin)` for `--compile-c`, preferring newer local vs warm."""
    if explicit_c_files:
        return [(Path(p), "explicit") for p in explicit_c_files]
    local_ir = root / ".lake/build/ir/LeanQbe/T/FastInterp"
    warm_ir = resolve_warm_ir_dir(warm_dir) if allow_warm_fallback else None
    if warm_ir is not None:
        try:
            if warm_ir.resolve() == local_ir.resolve():
                warm_ir = None
        except OSError:
            pass
    selected: list[tuple[Path, str]] = []
    for target in ("Pack64VMStep", "Pack64VM"):
        fname = f"{target}.c"
        local_cand = (local_ir / fname) if (local_ir / fname).is_file() else None
        warm_cand = (
            (warm_ir / fname) if warm_ir is not None and (warm_ir / fname).is_file() else None
        )
        picked = _pick_newer_artifact(local_cand, warm_cand)
        if picked is not None:
            selected.append(picked)
    return selected


def _load_git_freshness_index(root: Path, src_paths: Iterable[Path]) -> _GitFreshnessIndex:
    """Collect dirty flags and `git log -1 %ct` timestamps for tracked Pack64VM sources."""
    inside = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--is-inside-work-tree"],
        capture_output=True,
        text=True,
        check=False,
    )
    if inside.returncode != 0 or inside.stdout.strip() != "true":
        return _GitFreshnessIndex(False, None, frozenset(), {})
    top = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--show-toplevel"],
        capture_output=True,
        text=True,
        check=False,
    )
    if top.returncode != 0 or not top.stdout.strip():
        return _GitFreshnessIndex(False, None, frozenset(), {})
    repo_root = Path(top.stdout.strip()).resolve()

    rels: list[str] = []
    seen: set[str] = set()
    for sp in src_paths:
        try:
            rel = sp.resolve().relative_to(repo_root).as_posix()
        except ValueError:
            continue
        if rel not in seen:
            seen.add(rel)
            rels.append(rel)
    if not rels:
        return _GitFreshnessIndex(True, repo_root, frozenset(), {})

    dirty: set[str] = set()
    st_res = subprocess.run(
        [
            "git",
            "-C",
            str(repo_root),
            "-c",
            "core.quotepath=false",
            "status",
            "--porcelain=v1",
            "-z",
            "-uall",
            "--",
            *rels,
        ],
        capture_output=True,
        check=False,
    )
    if st_res.returncode == 0:
        tokens = st_res.stdout.split(b"\0")
        idx = 0
        while idx < len(tokens):
            tok = tokens[idx]
            idx += 1
            if len(tok) < 4:
                continue
            code = tok[:2].decode("utf-8", errors="replace")
            rel_s = tok[3:].decode("utf-8", errors="replace")
            dirty.add(rel_s)
            if (code[0] in ("R", "C") or code[1] in ("R", "C")) and idx < len(tokens):
                if tokens[idx]:
                    dirty.add(tokens[idx].decode("utf-8", errors="replace"))
                idx += 1

    commit_times: dict[str, int] = {}
    for rel in rels:
        if rel in dirty:
            continue
        for cmd in (
            [
                "git",
                "-C",
                str(repo_root),
                "-c",
                "core.quotepath=false",
                "log",
                "--first-parent",
                "--diff-merges=first-parent",
                "-s",
                "-1",
                "--format=%ct",
                "--",
                rel,
            ],
            [
                "git",
                "-C",
                str(repo_root),
                "-c",
                "core.quotepath=false",
                "log",
                "-s",
                "-1",
                "--format=%ct",
                "--",
                rel,
            ],
        ):
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if proc.returncode == 0:
                ts_str = proc.stdout.strip()
                if ts_str.isdigit():
                    commit_times[rel] = int(ts_str)
                break

    return _GitFreshnessIndex(True, repo_root, frozenset(dirty), commit_times)


def _expected_source_for_artifact(
    art_path: Path, root: Path, lean_src: Path, explicit_src: str | None = None
) -> Path:
    name = art_path.name
    if "Pack64VMStep" in name:
        if explicit_src:
            return lean_src
        step_src = root / "LeanQbe/T/FastInterp/Pack64VMStep.lean"
        return step_src if step_src.is_file() else lean_src
    if (
        name.startswith("Pack64VM.")
        or name.startswith("Pack64VM_")
        or "_Pack64VM." in name
        or art_path.stem == "Pack64VM"
    ):
        vm_src = root / "LeanQbe/T/FastInterp/Pack64VM.lean"
        return vm_src if vm_src.is_file() else lean_src
    return lean_src


def _source_freshness_mtime(
    src_path: Path, git_idx: _GitFreshnessIndex
) -> tuple[bool, float | None]:
    if not src_path.is_file():
        return (False, None)
    if git_idx.is_git_repo and git_idx.repo_root is not None:
        try:
            rel = src_path.resolve().relative_to(git_idx.repo_root).as_posix()
        except ValueError:
            rel = None
        if (
            rel is not None
            and rel not in git_idx.dirty_paths
            and rel in git_idx.commit_times
        ):
            return (True, float(git_idx.commit_times[rel]))
    try:
        return (True, src_path.stat().st_mtime)
    except OSError:
        return (False, None)


def check_artifacts_freshness(
    root: Path,
    artifacts: Sequence[tuple[Path, str]],
    lean_src: Path,
    explicit_src: str | None = None,
) -> list[ArtifactFreshness]:
    """Compare each `.c.o*` / `.c` artifact timestamp against its `.lean` source timestamp."""
    if not artifacts:
        return []
    sources = [
        _expected_source_for_artifact(art, root, lean_src, explicit_src)
        for art, _ in artifacts
    ]
    git_idx = _load_git_freshness_index(root, sources)
    results: list[ArtifactFreshness] = []
    for (art, origin), src in zip(artifacts, sources):
        art_mtime = _artifact_mtime(art)
        src_exists, src_mtime = _source_freshness_mtime(src, git_idx)
        if not src_exists:
            results.append(
                ArtifactFreshness(art, src, origin, True, art_mtime, None, "missing-source")
            )
        elif src_mtime is not None and art_mtime < src_mtime:
            results.append(
                ArtifactFreshness(
                    art,
                    src,
                    origin,
                    True,
                    art_mtime,
                    src_mtime,
                    f"art={int(art_mtime)}<src={int(src_mtime)}",
                )
            )
        else:
            results.append(
                ArtifactFreshness(art, src, origin, False, art_mtime, src_mtime, "")
            )
    return results


def compile_pack64_c_to_obj(c_path: Path, out_obj: Path, root: Path) -> None:
    """Compile `Pack64VMStep.c` / `Pack64VM.c` using toolchain clang (applying `opt_pack64_c`)."""
    scripts_dir = str(Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import _common  # noqa: E402

    src_path = c_path
    extra_flags: list[str] = ["-O3", "-DNDEBUG"]
    if c_path.name == "Pack64VM.c" or c_path.stem.endswith("Pack64VM"):
        import opt_pack64_c as opc  # noqa: E402

        raw = c_path.read_text(encoding="utf-8")
        opt_src, _ = opc.transform_pack64_c(raw, allow_already_transformed=True)
        opt_c = out_obj.with_suffix(".opt.c")
        opt_c.write_text(opt_src, encoding="utf-8")
        src_path = opt_c
        extra_flags = opc.load_pack64_leanc_args(root)

    try:
        tc: Path | None = _common.find_lean_toolchain_dir(root)
    except RuntimeError:
        tc = None
    inc_dir = tc / "include" if tc else None
    clang = (tc / "bin" / "clang") if tc and (tc / "bin" / "clang").is_file() else None
    if clang and inc_dir and inc_dir.is_dir():
        env = dict(os.environ)
        env.pop("C_INCLUDE_PATH", None)
        cmd = [
            str(clang), "-c", "-o", str(out_obj), str(src_path),
            "-I", str(inc_dir), "-fdata-sections", "-ffunction-sections", "-fPIC",
            "--sysroot", str(tc), "-nostdinc", "-isystem", str(tc / "include" / "clang"),
            *extra_flags, "-DLEAN_EXPORTING",
        ]
        subprocess.run(cmd, check=True, env=env)
        return
    cc = shutil.which("gcc") or shutil.which("clang")
    if not cc or not inc_dir or not inc_dir.is_dir():
        raise RuntimeError("no suitable C compiler or Lean include dir found for --compile-c")
    subprocess.run(
        [cc, "-c", "-o", str(out_obj), str(src_path), "-I", str(inc_dir),
         "-fdata-sections", "-ffunction-sections", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING"],
        check=True,
    )


def _find_default_c_files(root: Path) -> list[Path]:
    return [p for p, _ in select_default_c_files_with_origin(root, allow_warm_fallback=False)]


def run_check(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", default=None, help="Repo root (defaults to parent of scripts/)")
    ap.add_argument(
        "--lean-src", default=None, help="Override path to Pack64VMStep.lean / Pack64VM.lean"
    )
    ap.add_argument(
        "--obj",
        action="append",
        default=None,
        help="Override path(s) to Pack64VMStep.c.o[.export] / Pack64VM.c.o[.export]",
    )
    ap.add_argument(
        "--c-file",
        action="append",
        default=None,
        help="Optional Pack64VMStep.c / Pack64VM.c path(s) for --compile-c",
    )
    ap.add_argument(
        "--compile-c", action="store_true", help="Compile Pack64VMStep.c / Pack64VM.c to inspect"
    )
    ap.add_argument(
        "--warm-dir",
        default=None,
        help="Warm cache IR dir (or warm worktree root) for fresher `.c.o*` / `.c` selection",
    )
    ap.add_argument(
        "--no-warm-fallback",
        action="store_true",
        help="Disable automatic selection of fresher artifacts from `--warm-dir`",
    )
    ap.add_argument(
        "--require-built",
        action="store_true",
        help="Fail if required Pack64VMStep / Pack64VM object(s) are missing or stale (unless --allow-stale)",
    )
    ap.add_argument(
        "--require-fresh",
        action="store_true",
        help="Fail if any inspected `.c.o*` or `.c` artifact is stale relative to its `.lean` source",
    )
    ap.add_argument(
        "--allow-stale",
        action="store_true",
        help="Allow stale objects under `--require-built` (overridden by `--require-fresh`)",
    )
    ap.add_argument(
        "--require-threaded",
        action="store_true",
        help="Require built objects with unified 128-way threaded dispatch (>= 150 indirect jmps)",
    )
    ap.add_argument("--max-primary-arms", type=int, default=42)
    ap.add_argument(
        "--min-indirect-jmps",
        type=int,
        default=None,
        help="Min indirect jumps in runPackedLoop (default: 150 if threaded/opt.c/--compile-c, else 2)",
    )
    ap.add_argument("--min-step-indirect-jmps", type=int, default=1)
    ap.add_argument("--objdump", default="objdump", help="objdump executable")
    args = ap.parse_args(argv)
    if args.require_threaded:
        args.require_built = True
    fail_on_stale = args.require_fresh or (args.require_built and not args.allow_stale)

    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parent.parent
    warm_dir = Path(args.warm_dir) if args.warm_dir else None
    allow_warm = (not args.no_warm_fallback) and (not args.c_file)
    lean_src = find_lean_src(root, args.lean_src)
    has_split_src = (root / "LeanQbe/T/FastInterp/Pack64VMStep.lean").is_file()
    has_vm_src = (root / "LeanQbe/T/FastInterp/Pack64VM.lean").is_file()

    if lean_src.is_file():
        src_res = analyze_pack64_source(
            lean_src.read_text(encoding="utf-8"),
            max_primary_arms=args.max_primary_arms,
            source_name=lean_src.name,
        )
        if src_res.errors:
            for e in src_res.errors:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        print(
            f"check_pack64_vm: source OK ({lean_src.name}; "
            f"primary_arms={len(src_res.primary_literals)}<={args.max_primary_arms}, "
            f"wildcards={src_res.primary_wildcards}, "
            f"secondary_arms={len(src_res.secondary_literals)})"
        )
    elif args.lean_src or args.require_built:
        print(f"ERROR: missing Lean source `{lean_src}`", file=sys.stderr)
        return 1
    else:
        print(f"check_pack64_vm: SKIP source (missing `{lean_src}`)")

    with tempfile.TemporaryDirectory() as td:
        selected_objs = select_built_objs_with_origin(
            root,
            args.obj,
            allow_warm_fallback=allow_warm,
            warm_dir=warm_dir,
        )
        freshness_inputs: list[tuple[Path, str]] = []
        selected_origins: list[str] = []
        vm_ir_dir = root / ".lake/build/ir/LeanQbe/T/FastInterp"

        if args.compile_c or (not selected_objs and args.c_file):
            c_selected = select_default_c_files_with_origin(
                root,
                args.c_file,
                allow_warm_fallback=allow_warm,
                warm_dir=warm_dir,
            )
            if not c_selected:
                print(
                    "ERROR: missing Pack64VMStep.c / Pack64VM.c for --compile-c",
                    file=sys.stderr,
                )
                return 1
            compiled: list[Path] = []
            for idx, (c_path, origin) in enumerate(c_selected):
                if not c_path.is_file():
                    print(f"ERROR: missing C file `{c_path}` for --compile-c", file=sys.stderr)
                    return 1
                out_obj = Path(td) / f"{idx}_{c_path.stem}.c.o"
                compile_pack64_c_to_obj(c_path, out_obj, root)
                compiled.append(out_obj)
                freshness_inputs.append((c_path, origin))
                selected_origins.append(origin)
            obj_paths = compiled
        else:
            obj_paths = [p for p, _ in selected_objs]
            selected_origins = [origin for _, origin in selected_objs]
            freshness_inputs = list(selected_objs)
            if not args.obj:
                seen_fresh_paths = {p for p, _ in freshness_inputs}
                for obj_p, origin in selected_objs:
                    sib_c: Path | None = None
                    if obj_p.name.startswith("Pack64VMStep"):
                        sib_c = obj_p.parent / "Pack64VMStep.c"
                    elif obj_p.name.startswith("Pack64VM."):
                        sib_c = obj_p.parent / "Pack64VM.c"
                        vm_ir_dir = obj_p.parent
                    if sib_c is not None and sib_c.is_file() and sib_c not in seen_fresh_paths:
                        seen_fresh_paths.add(sib_c)
                        freshness_inputs.append((sib_c, origin))

        missing_explicit = [p for p in obj_paths if not p.is_file()]
        if missing_explicit:
            for p in missing_explicit:
                print(f"ERROR: built object not found: `{p}`", file=sys.stderr)
            return 1

        if not obj_paths:
            if args.require_built or args.obj:
                print("ERROR: built Pack64VMStep / Pack64VM object not found", file=sys.stderr)
                return 1
            print(
                "check_pack64_vm: SKIP object "
                "(Pack64VMStep/Pack64VM .c.o not built; pass --require-built to enforce)"
            )
            return 0

        names = {p.name for p in obj_paths}
        has_step_obj = any("Pack64VMStep" in n for n in names)
        has_vm_obj = any("Pack64VM." in n or n.endswith("Pack64VM") for n in names)
        if args.require_built and not args.obj and not args.c_file and has_split_src:
            if not has_step_obj:
                print("ERROR: built Pack64VMStep object not found", file=sys.stderr)
                return 1
            if has_vm_src and not has_vm_obj:
                print("ERROR: built Pack64VM object not found", file=sys.stderr)
                return 1

        if args.obj or args.c_file:
            if len(obj_paths) == 1 and "Pack64VMStep" in next(iter(names)):
                require_step, require_loop = True, False
            elif (
                len(obj_paths) == 1
                and has_split_src
                and any(n.startswith("Pack64VM.") or "_Pack64VM." in n for n in names)
            ):
                require_step, require_loop = False, True
            else:
                require_step, require_loop = True, True
        elif has_split_src:
            require_step = has_step_obj
            require_loop = has_vm_obj
        else:
            require_step = True
            require_loop = True

        opt_c_path = vm_ir_dir / "Pack64VM.opt.c"
        raw_vm_c = vm_ir_dir / "Pack64VM.c"
        is_threaded_build = args.compile_c or args.require_threaded or (
            not args.obj and opt_c_path.is_file()
        )
        min_loop_jmps = (
            args.min_indirect_jmps
            if args.min_indirect_jmps is not None
            else (150 if is_threaded_build else 2)
        )
        if not args.obj and not args.c_file and raw_vm_c.is_file():
            sys.path.insert(0, str(Path(__file__).resolve().parent))
            import opt_pack64_c as opc  # noqa: E402

            try:
                opc.transform_pack64_c(
                    raw_vm_c.read_text(encoding="utf-8"), allow_already_transformed=True
                )
            except ValueError as exc:
                print(
                    f"ERROR: opt_pack64_c dry-run failed on `{raw_vm_c}`: {exc}",
                    file=sys.stderr,
                )
                return 1

        objdump_h_parts = [
            subprocess.check_output([args.objdump, "-h", str(p)], text=True) for p in obj_paths
        ]
        objdump_dr_parts = [
            subprocess.check_output([args.objdump, "-dr", str(p)], text=True) for p in obj_paths
        ]
        bin_res = analyze_pack64_objdump(
            "\n".join(objdump_h_parts),
            "\n".join(objdump_dr_parts),
            min_loop_indirect_jmps=min_loop_jmps,
            min_step_indirect_jmps=args.min_step_indirect_jmps,
            require_step_packed=require_step,
            require_run_loop=require_loop,
        )
        freshness_res = check_artifacts_freshness(root, freshness_inputs, lean_src, args.lean_src)
        stale_items = [f for f in freshness_res if f.stale]
        origin_desc = "+".join(dict.fromkeys(selected_origins)) if selected_origins else "local"
        stale_desc = ", ".join(
            f"{f.artifact.name}[{f.origin}:{f.reason}]" for f in stale_items
        )

        if bin_res.errors:
            for e in bin_res.errors:
                print(f"ERROR: {e}", file=sys.stderr)
            if stale_items:
                print(f"ERROR: [STALE] stale Pack64VM artifact(s): {stale_desc}", file=sys.stderr)
            return 1
        if stale_items and fail_on_stale:
            hint = "" if args.require_fresh else " (rebuild or pass --allow-stale)"
            print(
                f"ERROR: [STALE] stale Pack64VM artifact(s): {stale_desc}{hint}",
                file=sys.stderr,
            )
            return 1

        step_desc = ", ".join(
            f"{s.rsplit('_', 1)[-1] or s}:{bin_res.indirect_jmp_counts.get(s, 0)}"
            for s in bin_res.step_packed_syms
        )
        loop_desc = ", ".join(
            f"loop:{bin_res.indirect_jmp_counts.get(s, 0)}" for s in bin_res.run_loop_syms
        )
        ro_hex = {
            s.split("FastInterp_")[-1]: f"0x{bin_res.rodata_sizes[s]:x}"
            for s in bin_res.step_packed_syms + bin_res.run_loop_syms
            if s in bin_res.rodata_sizes
        }
        obj_names = " + ".join(p.name for p in obj_paths)
        if stale_items:
            print(
                f"check_pack64_vm: object [STALE] ({obj_names}; source={origin_desc}, "
                f"stale=[{stale_desc}], hot_funcs={len(bin_res.checked_funcs)}, "
                f"jmp*=[{step_desc}, {loop_desc}], rodata={ro_hex})"
            )
        else:
            print(
                f"check_pack64_vm: object OK ({obj_names}; source={origin_desc}, "
                f"hot_funcs={len(bin_res.checked_funcs)}, jmp*=[{step_desc}, {loop_desc}], "
                f"rodata={ro_hex})"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_check())
