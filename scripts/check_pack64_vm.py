#!/usr/bin/env python3
"""Guard flat-dispatch Pack64Op / Pack64SuperChain / Pack64VMStep / Pack64VM against regressions.

Checks two levels:
1. Lean sources (`Pack64VMStep.lean`, `Pack64Op.lean`, `Pack64SuperChain.lean`, `Pack64Dec.lean`,
   `Pack64VM.lean`, `CallBank.lean`, `Mem.lean` / `Pack64Mem.lean`, `VMTypes.lean`):
   - Flat 256-constructor `PackOp` single-match dispatch in `stepPacked` / `stepPackedOp`
     (no obsolete `stepPackSecondary` two-tier dispatch), unique `.op<N>` arms in `0..255`,
     at most one `_` wildcard, `<= 6` runtime C arguments on `stepPacked`, and zero
     `@[extern]` / `@[implemented_by]` / `unsafe` across the pure-Lean Pack64 VM & SuperChain
     modules.
2. Built C object(s) (`.lake/build/ir/LeanQbe/T/FastInterp/Pack64VMStep.c.o.export` / `.c.o`,
   `Pack64VM.c.o.export` / `.c.o`, and `Pack64SuperChain.c.o.export` / `.c.o`, or `--obj`,
   `--compile-c`, or linked `--elf`):
   - `stepPacked` / `stepPacked___redArg` and `runPackedLoop` / `runPackedLoop___redArg`
     compile opcode dispatch to `1` single opcode `jmp *` jump table (`0%` depth-2 indirect
     jumps, `.rodata` >= `0x200` / `0x400`).
   - 64B loop-header straddle check on `runPackedLoop`: dispatch header block start through
     last byte of the opcode `jmp *` must not straddle a 64-byte cache-line boundary
     (`STRADDLE_64B=NO`), reporting `header_mod64`.
   - Hot VM functions (`stepPacked*`, `stepSuper*`, `execSup*`, `cset*`, `runPackedLoop*`,
     `stepPackCold*`, excluding `___boxed` and `___splitter`) contain 0 out-of-line calls to
     `Mem`, `Frame`, `ByteArrayLE`, `uget`/`uset`, `ld*`/`st*`/`pg*`/`pb*`/`ps*`/`pimm`/`decC`,
     or unexpected non-allowlisted functions (`0` `ofByte` calls in `stepPacked` and linked ELFs).

When no built `.o` exists (and neither `--require-built`, `--compile-c`, nor `--elf` is set),
the object-level check gracefully skips and exits 0 so static preflight checks remain fast.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Sequence

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _common import (  # noqa: E402
    artifact_mtime,
    find_lean_toolchain_dir,
    load_git_freshness_index,
    resolve_warm_main_wt,
    source_freshness_mtime,
    strip_lean_comments_and_strings,
)
from lean_imports import (  # noqa: E402
    EXTERN_C_INLINE_POLYFILL_ALLOWLIST,
    is_allowed_extern_attr,
    mod_to_rel_path,
    parse_imports,
    strip_lean_code,
)

COMPILE_C_TIMEOUT_SEC: float = 120.0
OBJDUMP_TIMEOUT_SEC: float = 60.0


def _default_warm_ir_dir() -> Path:
    return (
        resolve_warm_main_wt()
        / ".lake"
        / "build"
        / "ir"
        / "LeanQbe"
        / "T"
        / "FastInterp"
    )


_INITIAL_DEFAULT_WARM_IR_DIR = _default_warm_ir_dir()
DEFAULT_WARM_IR_DIR = _INITIAL_DEFAULT_WARM_IR_DIR


PACK64_ARTIFACT_TARGETS: tuple[str, ...] = (
    "Pack64VMStep",
    "Pack64VM",
    "Pack64SuperChain",
)

HOT_FUNC_PREFIXES = (
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepSuperPair",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepSuperTriple",
    "lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop",
    "lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold",
    "lp_LeanQbe_LeanQbe_T_FastInterp_execSup",
    "lp_LeanQbe_LeanQbe_T_FastInterp_cset",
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
    "stepPackStd",
    "execLimbKernel",
    "natDivModBankStep",
)

ALLOWED_NONLTO_LOOP_DECODE_SUBSTRS = (
    "packOpOfByte",
    "PackOp_ofByte",
)

ALLOWED_NONLTO_SUPERCHAIN_CALLS = (
    "lean_apply_3",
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
X86_INSN_LINE_RE = re.compile(r"^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s+)+)\s*(\S+)\s*(.*)$")
X86_INDIRECT_JMP_RE = re.compile(r"\bjmpq?\s+\*(?:%|\(|0x)")
ARM64_INDIRECT_BR_RE = re.compile(r"\bbr\s+x[0-9]+")
X86_RELOC_RE = re.compile(r"\bR_X86_64_(?:PLT32|PC32|GOTPCREL|GOTPCRELX|REX_GOTPCRELX)\s+(\S+)")
X86_DIRECT_CALL_JMP_RE = re.compile(r"\b(?:callq?|jmpq?)\s+[0-9a-fA-F]+\s+<([^>+]+)")
ARM64_CALL_RE = re.compile(r"\bR_AARCH64_(?:CALL26|JUMP26)\s+(\S+)")
ARM64_DIRECT_BL_RE = re.compile(r"\bbl\s+[0-9a-fA-F]+\s+<([^>+]+)")
X86_CMP_IMM_RE = re.compile(r"^\$(0x[0-9a-fA-F]+),%e?(?:ax|bx|cx|dx|si|di|bp|r\d+d?)$")
X86_CMP_RE = re.compile(r"\bcmp[blwq]?\b")
X86_RANGE_JCC_RE = re.compile(r"\bj(?:a|ae|b|be|l|le|g|ge)\b")


@dataclass
class SourceCheckResult:
    primary_literals: list[int]
    primary_wildcards: int
    secondary_literals: list[int]
    errors: list[str] = field(default_factory=list)
    dispatch_mode: str = "flat"
    runtime_args: int = 0
    flat_arms: list[int] = field(default_factory=list)


@dataclass
class LoopLayoutInfo:
    header_addr: int | None = None
    header_mod64: int | None = None
    header_end_byte: int | None = None
    header_end_mod64: int | None = None
    header_bytes: int | None = None
    straddles_64b: bool | None = None
    opcode_jmp_tables: int = 0
    total_indirect_jmps: int = 0
    ofbyte_calls: int = 0


@dataclass
class ObjCheckResult:
    checked_funcs: list[str]
    step_packed_syms: list[str]
    run_loop_syms: list[str]
    indirect_jmp_counts: dict[str, int]
    rodata_sizes: dict[str, int]
    errors: list[str] = field(default_factory=list)
    loop_layouts: dict[str, LoopLayoutInfo] = field(default_factory=dict)
    opcode_jmp_table_counts: dict[str, int] = field(default_factory=dict)
    superchain_syms: list[str] = field(default_factory=list)


@dataclass(frozen=True)
class ArtifactFreshness:
    artifact: Path
    source: Path
    origin: str
    stale: bool
    artifact_mtime: float
    source_mtime: float | None
    reason: str = ""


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
    def_idx = start
    while start > 0 and clean_lines[start - 1].lstrip().startswith("@["):
        start -= 1
    end = len(clean_lines)
    for idx in range(def_idx + 1, len(clean_lines)):
        line = clean_lines[idx]
        if stop_pat.match(line):
            end = idx
            break
    return clean_lines[start:end]


def _extract_packop_match_arms(decl_lines: list[str]) -> tuple[list[int], int]:
    """Return `(op_arms, wildcard_count)` for a flat `PackOp` match in `decl_lines`."""
    match_pat = re.compile(
        r"^(\s*)match\b.*(?:PackOp\.ofByte|packOpOfByte|\bop\b).*\bwith\s*$"
    )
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

    ops: list[int] = []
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
                # Handle both `| .op12 =>` and `| .op12, hOp =>` or `| _, _ =>`
                first = pat.split(",", 1)[0].strip()
                if first == "_":
                    wildcards += 1
                else:
                    m_op = re.fullmatch(r"(?:PackOp)?\.op([0-9]+)", first)
                    if m_op:
                        ops.append(int(m_op.group(1)))
    return ops, wildcards


def _count_runtime_args(decl_lines: list[str]) -> int:
    """Count non-proof runtime value parameters in a Lean `def` signature."""
    sig_parts: list[str] = []
    for ln in decl_lines:
        if ":=" in ln:
            sig_parts.append(ln.split(":=", 1)[0])
            break
        sig_parts.append(ln)
    sig = " ".join(sig_parts)
    # Trim leading `... def <name>` and trailing `: <retType>`
    m = re.search(r"\bdef\s+\S+\s*(.*)", sig)
    if not m:
        return 0
    rest = m.group(1)
    # Extract balanced `(...)` binders (runtime args are explicit `(...)` binders; `{...}` are implicit/erased)
    runtime_count = 0
    i = 0
    n = len(rest)
    while i < n:
        ch = rest[i]
        if ch == "(":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if rest[j] == "(":
                    depth += 1
                elif rest[j] == ")":
                    depth -= 1
                j += 1
            binder = rest[i + 1 : j - 1].strip()
            if ":" in binder:
                names_part, ty_part = binder.split(":", 1)
                ty = ty_part.strip()
                is_proof = (
                    ty.startswith(("PackLoopInv", "PackHalts", "VM.InstrSafe", "CallBankOk", "Prop"))
                    or any(tok in ty for tok in (" = ", " ≤ ", " < ", "∃", "∀", "→"))
                )
                if not is_proof:
                    names = [tok for tok in names_part.split() if tok and not tok.startswith("@")]
                    runtime_count += len(names)
            i = j
        elif ch == "{":
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if rest[j] == "{":
                    depth += 1
                elif rest[j] == "}":
                    depth -= 1
                j += 1
            i = j
        elif ch == ":" and (i + 1 >= n or rest[i + 1] != "="):
            break
        else:
            i += 1
    return runtime_count


_EXTERN_ATTR_RE = re.compile(r"@\[[^\]]*\bextern\b")
_ATTRIBUTE_EXTERN_RE = re.compile(r"\battribute\s*\[[^\]]*\bextern\b")
_IMPLEMENTED_BY_ATTR_RE = re.compile(r"@\[[^\]]*\bimplemented_by\b")
_IMPLEMENTED_BY_WORD_RE = re.compile(r"\bimplemented_by\b")


def _scan_forbidden_lean_constructs(
    text: str,
    label: str,
    *,
    line_start_unsafe: bool = False,
) -> list[tuple[str, str]]:
    """Return `(kind, formatted_error)` for `@[extern]`, `@[implemented_by]`, `unsafe`."""
    errs: list[tuple[str, str]] = []
    if _EXTERN_ATTR_RE.search(text):
        errs.append(("extern", f"{label}: forbidden `@[extern]`"))
    elif _ATTRIBUTE_EXTERN_RE.search(text):
        errs.append(("extern", f"{label}: forbidden `attribute [extern]`"))
    if _IMPLEMENTED_BY_ATTR_RE.search(text):
        errs.append(("implemented_by", f"{label}: forbidden `@[implemented_by]`"))
    elif _IMPLEMENTED_BY_WORD_RE.search(text):
        errs.append(("implemented_by", f"{label}: forbidden `implemented_by`"))
    unsafe_pat = (
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|local|scoped|meta|partial)\s+)*unsafe\b"
        if line_start_unsafe
        else r"\bunsafe\b"
    )
    if re.search(unsafe_pat, text):
        errs.append(("unsafe", f"{label}: forbidden `unsafe`"))
    return errs


def analyze_pack64_support_source(
    text: str,
    source_name: str,
    *,
    rel_path: str = "",
) -> list[str]:
    """Validate pure-Lean Pack64VM/SuperChain support module has no extern/implemented_by/unsafe."""
    if "extern" not in text and "implemented_by" not in text and "unsafe" not in text:
        return []
    rel_norm = rel_path.lstrip("./")
    if rel_norm in EXTERN_C_INLINE_POLYFILL_ALLOWLIST:
        cleaned = strip_lean_code(text)
        # Strip only allowlisted `@[expose, extern c inline "..."]` attrs before scanning.
        clean = re.sub(
            r"@\[[^\]]*\]",
            lambda m: "" if is_allowed_extern_attr(rel_norm, m.group(0)) else m.group(0),
            cleaned,
        )
    else:
        clean = strip_lean_comments_and_strings(text)
    return [
        msg
        for _, msg in _scan_forbidden_lean_constructs(
            clean, source_name, line_start_unsafe=True
        )
    ]


def _collect_fastinterp_imports(
    root: Path,
    seeds: Sequence[Path],
    scan_dir: Path,
    *,
    prefer_scan_dir: bool = False,
) -> list[Path]:
    """Transitively collect `LeanQbe.T.FastInterp.*` `.lean` files reachable from `seeds`."""
    visited: dict[Path, Path] = {}
    queue: deque[Path] = deque()
    for seed in seeds:
        if not seed.is_file():
            continue
        res = seed.resolve()
        if res not in visited:
            visited[res] = seed
            queue.append(seed)

    prefix = "LeanQbe.T.FastInterp."
    while queue:
        cur = queue.popleft()
        try:
            _, imps = parse_imports(cur)
        except OSError:
            continue
        for imp in imps:
            mod = imp.module
            if not mod.startswith(prefix):
                continue
            rel_mod = mod_to_rel_path(mod)
            sub_rel = Path(*mod[len(prefix) :].split(".")).with_suffix(".lean")
            cands = (
                (scan_dir / sub_rel, root / rel_mod)
                if prefer_scan_dir
                else (root / rel_mod, scan_dir / sub_rel)
            )
            for cand in cands:
                if cand.is_file():
                    res = cand.resolve()
                    if res not in visited:
                        visited[res] = cand
                        queue.append(cand)
                    break

    return sorted(visited.values(), key=lambda p: p.as_posix())


def collect_pack64_support_sources(root: Path, lean_src: Path) -> list[Path]:
    """Transitively collect `LeanQbe.T.FastInterp.*` runtime modules imported by Pack64 VM."""
    fi_dir = root / "LeanQbe" / "T" / "FastInterp"
    scan_dir = lean_src.parent if lean_src.is_file() else fi_dir
    seed_paths: list[Path] = []
    for cand in (
        fi_dir / "Pack64VM.lean",
        scan_dir / "Pack64VM.lean",
        fi_dir / "Pack64VMStep.lean",
        scan_dir / "Pack64VMStep.lean",
        lean_src,
    ):
        if cand.is_file():
            seed_paths.append(cand)

    excluded: set[Path] = set()
    if lean_src.is_file():
        excluded.add(lean_src.resolve())
    for base_dir in (fi_dir, scan_dir):
        op_src = base_dir / "Pack64Op.lean"
        if op_src.is_file():
            excluded.add(op_src.resolve())

    return [
        path
        for path in _collect_fastinterp_imports(root, seed_paths, scan_dir)
        if path.resolve() not in excluded
    ]


def extract_super_table_opcodes(spec_text: str) -> list[int]:
    """Extract superinstruction opcodes from `def superTable` in `SuperOpSpec.lean`."""
    clean = strip_lean_comments_and_strings(spec_text)
    m = re.search(r"\bdef\s+superTable\b[^=]*:=\s*#\[(.*?)\]", clean, re.S)
    if not m:
        return []
    return [int(s) for s in re.findall(r"⟨\s*([0-9]+)\s*,", m.group(1))]


def analyze_pack64_op_source(
    text: str,
    source_name: str = "Pack64Op.lean",
) -> list[str]:
    """Validate pure-Lean 256-ctor `PackOp` + `@[expose, noinline] PackOp.ofByte` module."""
    clean = strip_lean_comments_and_strings(text)
    errors = [
        msg
        for _, msg in _scan_forbidden_lean_constructs(
            clean, f"{source_name} (pure-Lean Pack64Op)", line_start_unsafe=True
        )
    ]
    ctors = set(int(m) for m in re.findall(r"\bop([0-9]+)\b", clean))
    missing = [i for i in range(256) if i not in ctors]
    if missing:
        errors.append(
            f"{source_name}: PackOp missing {len(missing)} constructor(s) (first: {missing[:5]})"
        )
    if not re.search(r"@\[[^\]]*\bnoinline\b[^\]]*\]\s*public\s+def\s+PackOp\.ofByte\b", clean):
        errors.append(f"{source_name}: missing `@[expose, noinline] public def PackOp.ofByte`")
    if not re.search(r"\btheorem\s+PackOp\.ctorIdx_ofByte\b", clean):
        errors.append(f"{source_name}: missing kernel-proved `PackOp.ctorIdx_ofByte`")
    return errors


def analyze_pack64_source(
    text: str,
    max_primary_arms: int = 42,
    source_name: str = "Pack64VMStep.lean",
    max_runtime_args: int = 6,
    min_flat_arms: int = 100,
) -> SourceCheckResult:
    """Validate flat 256-way `PackOp` single-match dispatch and `<= 6` runtime args."""
    del max_primary_arms  # Retained in signature for CLI/caller compatibility.
    clean = strip_lean_comments_and_strings(text)
    lines = clean.splitlines()
    errors: list[str] = []

    step_lines = _extract_decl_lines(lines, "stepPacked")
    if not step_lines:
        errors.append(f"{source_name}: could not find `def stepPacked`")
        return SourceCheckResult([], 0, [], errors, dispatch_mode="flat", runtime_args=0)

    runtime_args = _count_runtime_args(step_lines)
    if runtime_args == 0 or runtime_args > max_runtime_args:
        errors.append(
            f"{source_name}: stepPacked has {runtime_args} runtime args (expected 1..{max_runtime_args})"
        )

    sec_lines = _extract_decl_lines(lines, "stepPackSecondary")
    if sec_lines:
        errors.append(
            f"{source_name}: obsolete `stepPackSecondary` found; flat single-switch PackOp dispatch required"
        )

    # Check zero @[extern] / @[implemented_by] / unsafe on decode, stepPacked*, or helpers
    seen_kinds: set[str] = set()
    for decl_name in ("packOpOfByte", "PackOp.ofByte", "stepPackedOp", "stepPacked"):
        dtext = "\n".join(_extract_decl_lines(lines, decl_name))
        for kind, msg in _scan_forbidden_lean_constructs(dtext, f"{source_name} (`{decl_name}`)"):
            seen_kinds.add(kind)
            errors.append(msg)
    for kind, msg in _scan_forbidden_lean_constructs(clean, source_name, line_start_unsafe=True):
        if kind not in seen_kinds:
            errors.append(msg)

    flat_ops, wildcards = _extract_packop_match_arms(step_lines)
    if not flat_ops:
        step_op_lines = _extract_decl_lines(lines, "stepPackedOp")
        if step_op_lines and any("stepPackedOp" in ln for ln in step_lines):
            flat_ops, wildcards = _extract_packop_match_arms(step_op_lines)
            if not any(
                "packOpOfByte" in ln or "PackOp.ofByte" in ln for ln in step_lines
            ):
                errors.append(
                    f"{source_name}: stepPacked must decode opcode via `PackOp.ofByte` / `packOpOfByte`"
                )

    if not flat_ops:
        errors.append(
            f"{source_name}: could not find flat `PackOp` `.op<N>` match arms in stepPacked/stepPackedOp"
        )
    elif len(flat_ops) < min_flat_arms:
        errors.append(
            f"{source_name}: flat dispatch has only {len(flat_ops)} `.op<N>` arms (< {min_flat_arms})"
        )
    if len(flat_ops) != len(set(flat_ops)):
        errors.append(f"{source_name}: duplicate `.op<N>` arm in flat PackOp dispatch")
    if wildcards > 1:
        errors.append(
            f"{source_name}: flat PackOp match has {wildcards} wildcard `_` arms (expected <= 1)"
        )
    bad_range = sorted(op for op in set(flat_ops) if op < 0 or op > 255)
    if bad_range:
        errors.append(
            f"{source_name}: opcode(s) {bad_range} violate 256-way PackOp domain (0..255)"
        )

    return SourceCheckResult(
        primary_literals=flat_ops,
        primary_wildcards=wildcards,
        secondary_literals=[],
        errors=errors,
        dispatch_mode="flat",
        runtime_args=runtime_args,
        flat_arms=flat_ops,
    )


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


ALLOWED_LINKED_ELF_INLINED_SUBSTRS = (
    "__free",
    "fi_alloc_small_refill",
    "Frame_initRegs",
    "Frame_copySliceU",
    "Frame_readSliceAux",
    "zeroBytes",
    "decodeLimbsLE",
    "encodeLimbsLEAux",
)


def _check_allowed_call(caller: str, target: str, *, linked_elf: bool = False) -> str | None:
    if linked_elf and any(sub in target for sub in ALLOWED_LINKED_ELF_INLINED_SUBSTRS):
        return None
    if FORBIDDEN_CALL_RE.search(target):
        return f"forbidden out-of-line call `{target}` inside `{caller}`"
    if ALLOWED_LEAN_RUNTIME_RE.match(target):
        return None
    if any(sub in target for sub in ALLOWED_VM_CALL_SUBSTRS):
        return None
    if (
        not linked_elf
        and "runPackedLoop" in caller
        and any(sub in target for sub in ALLOWED_NONLTO_LOOP_DECODE_SUBSTRS)
    ):
        return None
    if (
        not linked_elf
        and "execSup" in caller
        and target in ALLOWED_NONLTO_SUPERCHAIN_CALLS
    ):
        return None
    if "stepPackCold" in caller and any(sub in target for sub in ALLOWED_COLD_ONLY_SUBSTRS):
        return None
    if target.startswith(caller + "___"):
        return None
    return f"unexpected out-of-line call `{target}` inside `{caller}`"


def _parse_x86_insns(lines: list[str]) -> list[tuple[int, int, str, str]]:
    """Parse `(addr, nbytes, mnemonic, operands)` tuples from x86-64 objdump output."""
    insns: list[tuple[int, int, str, str]] = []
    for ln in lines:
        m = X86_INSN_LINE_RE.match(ln)
        if m:
            addr = int(m.group(1), 16)
            nbytes = len(m.group(2).split())
            mn = m.group(3)
            ops = m.group(4).strip()
            insns.append((addr, nbytes, mn, ops))
    return insns


def _is_small_internal_switch(insns: list[tuple[int, int, str, str]], jmp_idx: int) -> bool:
    """Return True if an indirect `jmp *` is preceded by a small `cmp $N` (N <= 16) internal switch."""
    for j in range(max(0, jmp_idx - 6), jmp_idx):
        mn, ops = insns[j][2], insns[j][3]
        if mn.startswith("cmp"):
            m = X86_CMP_IMM_RE.match(ops)
            if m and int(m.group(1), 16) <= 16:
                return True
    return False


def _audit_x86_layout(lines: list[str], sym: str, called_targets: list[str]) -> LoopLayoutInfo:
    """Compute opcode `jmp *` table count and 64B loop-header straddle status on x86-64."""
    insns = _parse_x86_insns(lines)
    ofbyte_calls = sum(
        1 for t in called_targets if any(sub in t for sub in ALLOWED_NONLTO_LOOP_DECODE_SUBSTRS)
    )
    if not insns:
        return LoopLayoutInfo(ofbyte_calls=ofbyte_calls)

    start = insns[0][0]
    end = insns[-1][0] + insns[-1][1]
    addrs = [a for a, _, _, _ in insns]
    idx_map = {a: i for i, a in enumerate(addrs)}

    ind_indices = [
        i
        for i, (_, _, mn, ops) in enumerate(insns)
        if mn.startswith("jmp") and ops.startswith("*")
    ]
    opcode_indices = [i for i in ind_indices if not _is_small_internal_switch(insns, i)]
    opcode_tables = len(opcode_indices)

    tgt_all: set[int] = set()
    for _, _, mn, ops in insns:
        if mn.startswith("j") and not ops.startswith("*"):
            m = re.match(r"^([0-9a-fA-F]+)", ops)
            if m:
                t = int(m.group(1), 16)
                if start <= t < end:
                    tgt_all.add(t)

    hdr = None
    hdr_end_byte = None
    hdr_bytes = None
    straddles_64b = None
    if opcode_indices:
        first_i = opcode_indices[0]
        first_addr, first_nb, _, _ = insns[first_i]
        for j in range(first_i, max(first_i - 20, -1), -1):
            if addrs[j] in tgt_all:
                hdr = addrs[j]
                break
        if hdr is None:
            hdr = addrs[max(0, first_i - 6)]
        hdr_end_byte = first_addr + first_nb - 1
        hdr_bytes = (first_addr + first_nb) - hdr
        straddles_64b = (hdr // 64) != (hdr_end_byte // 64)

    return LoopLayoutInfo(
        header_addr=hdr,
        header_mod64=(hdr % 64) if hdr is not None else None,
        header_end_byte=hdr_end_byte,
        header_end_mod64=(hdr_end_byte % 64) if hdr_end_byte is not None else None,
        header_bytes=hdr_bytes,
        straddles_64b=straddles_64b,
        opcode_jmp_tables=opcode_tables,
        total_indirect_jmps=len(ind_indices),
        ofbyte_calls=ofbyte_calls,
    )


def analyze_pack64_objdump(
    objdump_h: str,
    objdump_dr: str,
    min_loop_indirect_jmps: int = 1,
    min_step_indirect_jmps: int = 1,
    require_step_packed: bool = True,
    require_run_loop: bool = True,
    *,
    linked_elf: bool = False,
    check_straddle: bool = True,
    require_superchain: bool = False,
) -> ObjCheckResult:
    """Inspect `objdump -h` and `objdump -dr`/`-d` outputs for flat-dispatch Pack64VM invariants."""
    rodata_sizes = parse_section_rodata_sizes(objdump_h)
    funcs = parse_disassembly_funcs(objdump_dr)
    arch = _detect_arch(objdump_dr, funcs)
    errors: list[str] = []

    hot_syms = sorted(sym for sym in funcs if _is_hot_vm_symbol(sym))
    if not hot_syms:
        return ObjCheckResult(
            [], [], [], {}, rodata_sizes,
            ["no Pack64VMStep/Pack64VM/Pack64SuperChain hot symbols found in object"],
        )

    jmp_re = X86_INDIRECT_JMP_RE if arch == "x86_64" else ARM64_INDIRECT_BR_RE
    indirect_counts: dict[str, int] = {}
    called_by_sym: dict[str, list[str]] = {}

    for sym in hot_syms:
        lines = funcs[sym]
        indirect_counts[sym] = sum(1 for ln in lines if jmp_re.search(ln))
        targets = _extract_called_symbols(sym, lines, arch)
        called_by_sym[sym] = targets
        seen_err_targets: set[str] = set()
        for tgt in targets:
            err = _check_allowed_call(sym, tgt, linked_elf=linked_elf)
            if err and tgt not in seen_err_targets:
                seen_err_targets.add(tgt)
                errors.append(err)

    superchain_syms = [
        sym for sym in hot_syms
        if sym.startswith("lp_LeanQbe_LeanQbe_T_FastInterp_execSup")
        or sym.startswith("lp_LeanQbe_LeanQbe_T_FastInterp_cset")
    ]
    if require_superchain and not superchain_syms:
        errors.append(
            "missing `execSup*`/`cset*` symbols in Pack64SuperChain object"
        )

    step_syms = [
        sym for sym in hot_syms
        if sym.endswith("stepPacked___redArg") or sym.endswith("stepPacked")
        if not _is_tail_thunk_wrapper(funcs[sym], sym)
    ]
    if require_step_packed and not step_syms:
        errors.append("missing primary `stepPacked` symbol in Pack64VMStep/Pack64VM object")

    opcode_table_counts: dict[str, int] = {}
    for sym in step_syms:
        cnt = indirect_counts.get(sym, 0)
        if cnt < min_step_indirect_jmps:
            errors.append(
                f"{sym}: has {cnt} indirect jump(s) < required {min_step_indirect_jmps} "
                "(jump table collapsed or unvectorized)"
            )
        if sym in rodata_sizes and rodata_sizes[sym] < 0x200:
            errors.append(
                f"{sym}: .rodata jump table size 0x{rodata_sizes[sym]:x} < 0x200 "
                "(flat opcode jump table shrunk or missing)"
            )
        if arch == "x86_64":
            layout = _audit_x86_layout(funcs[sym], sym, called_by_sym.get(sym, []))
            opcode_table_counts[sym] = layout.opcode_jmp_tables
            if layout.opcode_jmp_tables != 1:
                errors.append(
                    f"{sym}: expected exactly 1 opcode `jmp *` jump table, found {layout.opcode_jmp_tables}"
                )

    loop_syms = [
        sym for sym in hot_syms
        if sym.endswith("runPackedLoop___redArg") or sym.endswith("runPackedLoop")
        if not _is_tail_thunk_wrapper(funcs[sym], sym)
    ]
    if require_run_loop and not loop_syms:
        errors.append("missing `runPackedLoop` symbol in Pack64VM object")

    loop_layouts: dict[str, LoopLayoutInfo] = {}
    for sym in loop_syms:
        cnt = indirect_counts.get(sym, 0)
        if cnt < min_loop_indirect_jmps:
            errors.append(
                f"{sym}: has {cnt} indirect jump(s) < required {min_loop_indirect_jmps}"
            )
        if sym in rodata_sizes and rodata_sizes[sym] < 0x200:
            errors.append(
                f"{sym}: .rodata jump table size 0x{rodata_sizes[sym]:x} < 0x200 "
                "(flat 256-entry dispatch table missing in loop)"
            )
        if arch == "x86_64":
            layout = _audit_x86_layout(funcs[sym], sym, called_by_sym.get(sym, []))
            loop_layouts[sym] = layout
            opcode_table_counts[sym] = layout.opcode_jmp_tables
            if layout.opcode_jmp_tables != 1:
                errors.append(
                    f"{sym}: expected exactly 1 opcode `jmp *` jump table (0% depth-2), "
                    f"found {layout.opcode_jmp_tables}"
                )
            if check_straddle and layout.straddles_64b:
                errors.append(
                    f"{sym}: 64B loop-header straddle detected "
                    f"(header={hex(layout.header_addr or 0)} mod64={layout.header_mod64}.."
                    f"{layout.header_end_mod64}, {layout.header_bytes}B, STRADDLE_64B=YES)"
                )

    return ObjCheckResult(
        hot_syms,
        step_syms,
        loop_syms,
        indirect_counts,
        rodata_sizes,
        errors,
        loop_layouts=loop_layouts,
        opcode_jmp_table_counts=opcode_table_counts,
        superchain_syms=superchain_syms,
    )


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
    if warm_dir is not None:
        cand = warm_dir
    elif DEFAULT_WARM_IR_DIR != _INITIAL_DEFAULT_WARM_IR_DIR:
        cand = DEFAULT_WARM_IR_DIR
    else:
        cand = _default_warm_ir_dir()
    nested = cand / ".lake/build/ir/LeanQbe/T/FastInterp"
    if nested.is_dir():
        return nested
    if cand.is_dir():
        return cand
    return None


def _pick_newer_artifact(
    local_cand: Path | None, warm_cand: Path | None
) -> tuple[Path, str] | None:
    if local_cand is not None and warm_cand is not None:
        try:
            if artifact_mtime(warm_cand) > artifact_mtime(local_cand):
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
    for target in PACK64_ARTIFACT_TARGETS:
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
    for target in PACK64_ARTIFACT_TARGETS:
        fname = f"{target}.c"
        local_cand = (local_ir / fname) if (local_ir / fname).is_file() else None
        warm_cand = (
            (warm_ir / fname) if warm_ir is not None and (warm_ir / fname).is_file() else None
        )
        picked = _pick_newer_artifact(local_cand, warm_cand)
        if picked is not None:
            selected.append(picked)
    return selected


def _resolve_target_primary(root: Path, lean_src: Path, target_lean: str) -> Path:
    cand = root / "LeanQbe/T/FastInterp" / target_lean
    if cand.is_file():
        return cand
    sib = lean_src.parent / target_lean
    if sib.is_file():
        return sib
    return lean_src


def _collect_existing_deps(primary: Path, dep_names: tuple[str, ...]) -> list[Path]:
    deps = [primary]
    for dep_name in dep_names:
        dep = primary.parent / dep_name
        if dep.is_file() and dep not in deps:
            deps.append(dep)
    return deps


_SUPERCHAIN_FALLBACK_DEPS: tuple[str, ...] = (
    "SuperOpSpec.lean",
    "Pack64Dec.lean",
    "CallBank.lean",
    "Pack64Mem.lean",
    "Mem.lean",
    "VMTypes.lean",
)
_STEP_FALLBACK_DEPS: tuple[str, ...] = (
    "Pack64Op.lean",
    "SuperOpSpec.lean",
    "Pack64SuperChain.lean",
    "Pack64Dec.lean",
    "CallBank.lean",
    "Pack64Mem.lean",
    "Mem.lean",
    "VMTypes.lean",
)
_VM_FALLBACK_DEPS: tuple[str, ...] = (
    "Pack64VMStep.lean",
    "Pack64Op.lean",
    "SuperOpSpec.lean",
    "Pack64SuperChain.lean",
    "Pack64Dec.lean",
    "Pack64.lean",
    "CallBank.lean",
    "Pack64Mem.lean",
    "Mem.lean",
    "VMTypes.lean",
)
_DEFAULT_FALLBACK_DEPS: tuple[str, ...] = (
    "Pack64Op.lean",
    "SuperOpSpec.lean",
    "Pack64SuperChain.lean",
    "Pack64Dec.lean",
    "Pack64VM.lean",
    "Pack64.lean",
    "CallBank.lean",
    "Pack64Mem.lean",
    "Mem.lean",
    "VMTypes.lean",
)


def _expected_sources_for_artifact(
    art_path: Path, root: Path, lean_src: Path, explicit_src: str | None = None
) -> list[Path]:
    """Return `[primary_source, *transitive_fastinterp_deps]` governing `art_path` freshness."""
    name = art_path.name
    if "Pack64SuperChain" in name:
        primary = _resolve_target_primary(root, lean_src, "Pack64SuperChain.lean")
        fallback_names = _SUPERCHAIN_FALLBACK_DEPS
    elif "Pack64VMStep" in name:
        primary = lean_src if explicit_src else _resolve_target_primary(
            root, lean_src, "Pack64VMStep.lean"
        )
        fallback_names = _STEP_FALLBACK_DEPS
    elif (
        name.startswith("Pack64VM.")
        or name.startswith("Pack64VM_")
        or "_Pack64VM." in name
        or art_path.stem == "Pack64VM"
    ):
        primary = _resolve_target_primary(root, lean_src, "Pack64VM.lean")
        fallback_names = _VM_FALLBACK_DEPS
    else:
        primary = lean_src
        fallback_names = _DEFAULT_FALLBACK_DEPS

    deps: list[Path] = [primary]
    seen: set[Path] = {primary.resolve()} if primary.exists() else set()
    if primary.is_file():
        for dep in _collect_fastinterp_imports(
            root, [primary], primary.parent, prefer_scan_dir=True
        ):
            res = dep.resolve()
            if res not in seen:
                seen.add(res)
                deps.append(dep)
    for dep in _collect_existing_deps(primary, fallback_names):
        res = dep.resolve()
        if res not in seen:
            seen.add(res)
            deps.append(dep)
    return deps


def _expected_source_for_artifact(
    art_path: Path, root: Path, lean_src: Path, explicit_src: str | None = None
) -> Path:
    return _expected_sources_for_artifact(art_path, root, lean_src, explicit_src)[0]


def check_artifacts_freshness(
    root: Path,
    artifacts: Sequence[tuple[Path, str]],
    lean_src: Path,
    explicit_src: str | None = None,
) -> list[ArtifactFreshness]:
    """Compare each `.c.o*` / `.c` artifact timestamp against its `.lean` source(s)."""
    if not artifacts:
        return []
    dep_lists = [
        _expected_sources_for_artifact(art, root, lean_src, explicit_src)
        for art, _ in artifacts
    ]
    all_deps = [dep for deps in dep_lists for dep in deps]
    git_idx = load_git_freshness_index(root, all_deps)
    results: list[ArtifactFreshness] = []
    for (art, origin), deps in zip(artifacts, dep_lists):
        art_mtime = artifact_mtime(art)
        primary = deps[0]
        src_exists, src_mtime = source_freshness_mtime(primary, git_idx)
        if not src_exists:
            results.append(
                ArtifactFreshness(art, primary, origin, True, art_mtime, None, "missing-source")
            )
            continue
        gov_src, gov_mtime = primary, src_mtime
        for dep in deps[1:]:
            dep_exists, dep_mtime = source_freshness_mtime(dep, git_idx)
            if dep_exists and dep_mtime is not None:
                if gov_mtime is None or dep_mtime > gov_mtime:
                    gov_src, gov_mtime = dep, dep_mtime
        if gov_mtime is not None and art_mtime < gov_mtime:
            # In Lake 5.0, upstream Lean edits that leave `<mod>.c` content identical update
            # `<mod>.c.hash` without touching `<mod>.c.o*`. If sibling `<mod>.c` already absorbed
            # `gov_mtime` and its raw `.c` mtime did not advance past `art_mtime`, `.c.o*` is fresh.
            absorbed_by_unchanged_c = False
            if ".c.o" in art.name:
                stem = art.name.split(".c.o", 1)[0]
                sib_c = art.parent / f"{stem}.c"
                if sib_c.is_file():
                    try:
                        sib_c_eff = artifact_mtime(sib_c)
                        sib_c_raw = sib_c.stat().st_mtime
                        absorbed_by_unchanged_c = (
                            sib_c_eff >= gov_mtime and sib_c_raw <= art_mtime
                        )
                    except OSError:
                        absorbed_by_unchanged_c = False
            if absorbed_by_unchanged_c:
                results.append(
                    ArtifactFreshness(art, gov_src, origin, False, art_mtime, gov_mtime, "")
                )
                continue
            prefix = "" if gov_src == primary else f"{gov_src.name}:"
            results.append(
                ArtifactFreshness(
                    art,
                    gov_src,
                    origin,
                    True,
                    art_mtime,
                    gov_mtime,
                    f"{prefix}art={int(art_mtime)}<src={int(gov_mtime)}",
                )
            )
        else:
            results.append(
                ArtifactFreshness(art, gov_src, origin, False, art_mtime, gov_mtime, "")
            )
    return results


def compile_pack64_c_to_obj(
    c_path: Path,
    out_obj: Path,
    root: Path,
    *,
    timeout: float = COMPILE_C_TIMEOUT_SEC,
) -> None:
    """Compile unmodified `Pack64VMStep.c` / `Pack64VM.c` using toolchain clang (`-O3`)."""
    src_path = c_path
    extra_flags: list[str] = ["-O3", "-DNDEBUG"]

    try:
        tc: Path | None = find_lean_toolchain_dir(root)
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
        subprocess.run(cmd, check=True, env=env, timeout=timeout)
        return
    cc = shutil.which("gcc") or shutil.which("clang")
    if not cc or not inc_dir or not inc_dir.is_dir():
        raise RuntimeError("no suitable C compiler or Lean include dir found for --compile-c")
    subprocess.run(
        [cc, "-c", "-o", str(out_obj), str(src_path), "-I", str(inc_dir),
         "-fdata-sections", "-ffunction-sections", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING"],
        check=True,
        timeout=timeout,
    )


def _find_default_c_files(root: Path) -> list[Path]:
    return [p for p, _ in select_default_c_files_with_origin(root, allow_warm_fallback=False)]


def check_pack64_sources(
    root: Path,
    lean_src_override: str | None = None,
    *,
    max_primary_arms: int = 42,
    require_source: bool = False,
    source_ok_suffix: str = "",
) -> int:
    """Validate Pack64VMStep, Pack64Op, and all Pack64 support Lean modules."""
    lean_src = find_lean_src(root, lean_src_override)
    scan_dir = lean_src.parent if lean_src.is_file() else (root / "LeanQbe/T/FastInterp")
    support_errors: list[str] = []
    if scan_dir.is_dir():
        lean_resolved = lean_src.resolve()
        op_src = scan_dir / "Pack64Op.lean"
        if op_src.is_file() and op_src.resolve() != lean_resolved:
            support_errors.extend(
                analyze_pack64_op_source(
                    op_src.read_text(encoding="utf-8"), source_name=op_src.name
                )
            )
    root_res = root.resolve()
    for sup_src in collect_pack64_support_sources(root, lean_src):
        try:
            rel_path = sup_src.resolve().relative_to(root_res).as_posix()
        except ValueError:
            rel_path = sup_src.name
        support_errors.extend(
            analyze_pack64_support_source(
                sup_src.read_text(encoding="utf-8"),
                source_name=sup_src.name,
                rel_path=rel_path,
            )
        )

    spec_path = (
        scan_dir / "SuperOpSpec.lean"
        if (scan_dir / "SuperOpSpec.lean").is_file()
        else (root / "LeanQbe/T/FastInterp/SuperOpSpec.lean")
    )

    if lean_src.is_file():
        src_res = analyze_pack64_source(
            lean_src.read_text(encoding="utf-8"),
            max_primary_arms=max_primary_arms,
            source_name=lean_src.name,
        )
        if spec_path.is_file():
            spec_text = spec_path.read_text(encoding="utf-8")
            sup_ops = extract_super_table_opcodes(spec_text)
            if re.search(r"\bdef\s+superTable\b", strip_lean_comments_and_strings(spec_text)) and not sup_ops:
                support_errors.append(
                    f"{spec_path.name}: could not extract superTable opcodes"
                )
            arm_set = set(src_res.flat_arms)
            for sup_op in sup_ops:
                if sup_op not in arm_set:
                    support_errors.append(
                        f"{lean_src.name}: stepPackedOp missing arm `.op{sup_op}` declared in SuperOpSpec.lean superTable"
                    )
        src_res.errors.extend(support_errors)
        if src_res.errors:
            for e in src_res.errors:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        print(
            f"check_pack64_vm: source OK ({lean_src.name}; "
            f"dispatch=flat_packop, flat_arms={len(src_res.flat_arms)}, "
            f"wildcards={src_res.primary_wildcards}, runtime_args={src_res.runtime_args}<=6)"
            f"{source_ok_suffix}"
        )
        return 0
    if support_errors:
        for e in support_errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    if require_source:
        print(f"ERROR: missing Lean source `{lean_src}`", file=sys.stderr)
        return 1
    print(f"check_pack64_vm: SKIP source (missing `{lean_src}`)")
    return 0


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
        "--elf",
        default=None,
        help="Optional linked static `fi_pack64` ELF to audit (enforces 1 opcode jmp*, 0 ofByte calls, STRADDLE_64B=NO)",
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
        help="Legacy flag retained for CLI compatibility (implies --require-built)",
    )
    ap.add_argument(
        "--source-only",
        action="store_true",
        help="Run static Lean source checks only (skip ELF/object/C checks)",
    )
    ap.add_argument("--max-primary-arms", type=int, default=42)
    ap.add_argument(
        "--min-indirect-jmps",
        type=int,
        default=None,
        help="Min indirect jumps in runPackedLoop (default: 1 for flat single-switch dispatch)",
    )
    ap.add_argument("--min-step-indirect-jmps", type=int, default=1)
    ap.add_argument("--objdump", default="objdump", help="objdump executable")
    args = ap.parse_args(argv)
    if args.require_threaded:
        args.require_built = True
    if args.source_only and (
        args.require_built
        or args.require_fresh
        or args.elf
        or args.obj
        or args.c_file
        or args.compile_c
    ):
        ap.error("--source-only cannot be combined with binary/object verification flags")
    fail_on_stale = args.require_fresh or (args.require_built and not args.allow_stale)

    root = Path(args.root).resolve() if args.root else Path(__file__).resolve().parent.parent
    src_rc = check_pack64_sources(
        root,
        args.lean_src,
        max_primary_arms=args.max_primary_arms,
        require_source=bool(args.lean_src or args.require_built),
    )
    if src_rc != 0 or args.source_only:
        return src_rc

    warm_dir = Path(args.warm_dir) if args.warm_dir else None
    allow_warm = (not args.no_warm_fallback) and (not args.c_file)
    lean_src = find_lean_src(root, args.lean_src)
    has_split_src = (root / "LeanQbe/T/FastInterp/Pack64VMStep.lean").is_file()
    has_vm_src = (root / "LeanQbe/T/FastInterp/Pack64VM.lean").is_file()
    has_superchain_src = (root / "LeanQbe/T/FastInterp/Pack64SuperChain.lean").is_file()

    if args.elf:
        elf_path = Path(args.elf)
        if not elf_path.is_file():
            print(f"ERROR: ELF binary not found: `{elf_path}`", file=sys.stderr)
            return 1
        elf_h = subprocess.check_output(
            [args.objdump, "-h", str(elf_path)], text=True, timeout=OBJDUMP_TIMEOUT_SEC
        )
        # Disassemble only runPackedLoop* to keep linked-ELF inspection fast (<0.5s)
        nm_out = subprocess.check_output(
            ["nm", "-S", str(elf_path)], text=True, timeout=OBJDUMP_TIMEOUT_SEC
        )
        loop_dis_parts: list[str] = []
        for ln in nm_out.splitlines():
            parts = ln.split()
            if len(parts) == 4 and "runPackedLoop" in parts[3] and "___boxed" not in parts[3]:
                st = int(parts[0], 16)
                sz = int(parts[1], 16)
                if sz > 0:
                    loop_dis_parts.append(
                        subprocess.check_output(
                            [
                                args.objdump,
                                "-d",
                                f"--start-address={hex(st)}",
                                f"--stop-address={hex(st + sz)}",
                                str(elf_path),
                            ],
                            text=True,
                            timeout=OBJDUMP_TIMEOUT_SEC,
                        )
                    )
        bin_res = analyze_pack64_objdump(
            elf_h,
            "\n".join(loop_dis_parts),
            min_loop_indirect_jmps=args.min_indirect_jmps if args.min_indirect_jmps is not None else 1,
            min_step_indirect_jmps=args.min_step_indirect_jmps,
            require_step_packed=False,
            require_run_loop=True,
            linked_elf=True,
            check_straddle=True,
        )
        if bin_res.errors:
            for e in bin_res.errors:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        lay_parts = []
        for sym in bin_res.run_loop_syms:
            lay = bin_res.loop_layouts.get(sym, LoopLayoutInfo())
            st_s = "YES" if lay.straddles_64b else "NO"
            lay_parts.append(
                f"opcode_jmp_tables={lay.opcode_jmp_tables}, total_jmp*={lay.total_indirect_jmps}, "
                f"ofbyte_calls={lay.ofbyte_calls}, header={hex(lay.header_addr or 0)} "
                f"(mod64={lay.header_mod64}..{lay.header_end_mod64}, {lay.header_bytes}B), "
                f"STRADDLE_64B={st_s}"
            )
        print(f"check_pack64_vm: elf OK ({elf_path.name}; {'; '.join(lay_parts)})")
        return 0

    with tempfile.TemporaryDirectory() as td:
        selected_objs = select_built_objs_with_origin(
            root,
            args.obj,
            allow_warm_fallback=allow_warm,
            warm_dir=warm_dir,
        )
        freshness_inputs: list[tuple[Path, str]] = []
        selected_origins: list[str] = []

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
                    for target in PACK64_ARTIFACT_TARGETS:
                        if obj_p.name.startswith(f"{target}."):
                            sib_c = obj_p.parent / f"{target}.c"
                            break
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
                "(Pack64VMStep/Pack64VM/Pack64SuperChain .c.o not built; "
                "pass --require-built to enforce)"
            )
            return 0

        names = {p.name for p in obj_paths}
        has_step_obj = any("Pack64VMStep" in n for n in names)
        has_vm_obj = any(
            n.startswith("Pack64VM.") or "_Pack64VM." in n or Path(n).stem == "Pack64VM"
            for n in names
        )
        has_sc_obj = any("Pack64SuperChain" in n for n in names)
        if args.require_built and not args.obj and not args.c_file and has_split_src:
            if not has_step_obj:
                print("ERROR: built Pack64VMStep object not found", file=sys.stderr)
                return 1
            if has_vm_src and not has_vm_obj:
                print("ERROR: built Pack64VM object not found", file=sys.stderr)
                return 1
            if has_superchain_src and not has_sc_obj:
                print("ERROR: built Pack64SuperChain object not found", file=sys.stderr)
                return 1

        if args.obj or args.c_file:
            has_any_split_obj = has_step_obj or has_vm_obj or has_sc_obj
            if has_any_split_obj and (has_split_src or has_sc_obj or has_step_obj):
                require_step = has_step_obj
                require_loop = has_vm_obj
                require_superchain = has_sc_obj
            else:
                require_step, require_loop, require_superchain = True, True, False
        elif has_split_src:
            require_step = has_step_obj
            require_loop = has_vm_obj
            require_superchain = has_sc_obj
        else:
            require_step = True
            require_loop = True
            require_superchain = has_sc_obj

        min_loop_jmps = args.min_indirect_jmps if args.min_indirect_jmps is not None else 1

        objdump_h_parts = [
            subprocess.check_output(
                [args.objdump, "-h", str(p)], text=True, timeout=OBJDUMP_TIMEOUT_SEC
            )
            for p in obj_paths
        ]
        objdump_dr_parts = [
            subprocess.check_output(
                [args.objdump, "-dr", str(p)], text=True, timeout=OBJDUMP_TIMEOUT_SEC
            )
            for p in obj_paths
        ]
        bin_res = analyze_pack64_objdump(
            "\n".join(objdump_h_parts),
            "\n".join(objdump_dr_parts),
            min_loop_indirect_jmps=min_loop_jmps,
            min_step_indirect_jmps=args.min_step_indirect_jmps,
            require_step_packed=require_step,
            require_run_loop=require_loop,
            linked_elf=False,
            check_straddle=True,
            require_superchain=require_superchain,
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
            f"{s.rsplit('_', 1)[-1] or s}:{bin_res.opcode_jmp_table_counts.get(s, bin_res.indirect_jmp_counts.get(s, 0))}"
            for s in bin_res.step_packed_syms
        )
        loop_desc = ", ".join(
            f"loop:{bin_res.opcode_jmp_table_counts.get(s, bin_res.indirect_jmp_counts.get(s, 0))}"
            for s in bin_res.run_loop_syms
        )
        layout_desc_parts = []
        for sym in bin_res.run_loop_syms:
            lay = bin_res.loop_layouts.get(sym)
            if lay and lay.header_addr is not None:
                st_s = "YES" if lay.straddles_64b else "NO"
                layout_desc_parts.append(
                    f"header_mod64={lay.header_mod64}..{lay.header_end_mod64}({lay.header_bytes}B), "
                    f"STRADDLE_64B={st_s}"
                )
        layout_suffix = (f", {'; '.join(layout_desc_parts)}") if layout_desc_parts else ""
        ro_hex = {
            s.split("FastInterp_")[-1]: f"0x{bin_res.rodata_sizes[s]:x}"
            for s in bin_res.step_packed_syms + bin_res.run_loop_syms
            if s in bin_res.rodata_sizes
        }
        jmp_desc = ", ".join(p for p in (step_desc, loop_desc) if p)
        obj_names = " + ".join(p.name for p in obj_paths)
        if stale_items:
            print(
                f"check_pack64_vm: object [STALE] ({obj_names}; source={origin_desc}, "
                f"stale=[{stale_desc}], hot_funcs={len(bin_res.checked_funcs)}, "
                f"opcode_jmp*=[{jmp_desc}], rodata={ro_hex}{layout_suffix})"
            )
        else:
            print(
                f"check_pack64_vm: object OK ({obj_names}; source={origin_desc}, "
                f"hot_funcs={len(bin_res.checked_funcs)}, opcode_jmp*=[{jmp_desc}], "
                f"rodata={ro_hex}{layout_suffix})"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_check())
