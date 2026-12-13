#!/usr/bin/env python3
"""Deterministic dual-arch generator for sharded native `Realization byteSem` modules.

Reads a declarative JSON manifest (`kind: "dual_arch_native_sharded"`, e.g.
`scripts/manifests/flint_native.json`) and emits arch-isolated, firewall-clean Lean 4.37 modules
for 100–500+ function verified C0/QBE modules under bounded RSS and default `maxHeartbeats`:

  1. Arch-free `TFlatFn` materialization (`<build_ns>/Flat.lean`, auto-batched into
     `FlatB0..FlatB{B-1}.lean` + `Flat.lean` when `fn_count > flat_batch_size`):
     zero Amd64/Arm64 imports, zero `MainHints`/`Spill`/`Live` imports (`[H1]`/`[L4]` clean).
  2. Per-arch live hints & stack bounds (`LeanQbe/T/{Amd64,Arm64}/Examples/<NativeName>/Bounds.lean`):
     parallel `Task.spawn` pass emitting compiled `hints{i}` and `ext{i}` with zero `Targ`/`*Lemmas*`.
  3. Per-arch `~16–20`-fn cert segments (`.../Seg{i:02d}.lean`):
     independent `seg_cert!` invocations (`pruneExt := true`) keeping each worker `< 3 GB` RSS.
  4. Per-arch master `LinkedCert` & directive shards (`.../Cert.lean`):
     linear `O(#segs)` `LinkedCert.ofSegs` assembly + chunk-aligned `ds0..ds{S-1}` + flattening proof
     (plus `O(1)` `compileModule_labelsUnique` witness on Arm64).
  5. Multi-file ImageCheck shards (enabled automatically when `max(est_dirs) > threshold` or
     explicitly via `multi_file_image: true`):
     - `Sk0..Sk{P-1}.lean`: Pass-1 `x64_sketch_shard`/`arm64_meta_shard` + `abiClean` + reloc/lit
     - `Meta.lean`: global label table (`deferSorted` on x64 when `x64_sort_shards > 0`; `allowDup` on Arm64)
     - `Sort0..Sort{M-1}.lean` (x64 only when `x64_sort_shards > 0`): parallel `x64_sorted_shard`
     - `Enc0..Enc{P-1}.lean`: Pass-2 `x64_encode_shard` / `arm64_encode_shard`
     - `Lit.lean`: `x64_chain_sorted` + `x64_img_lit` / `arm64_img_lit`
     - `Chk0..Chk{P-1}.lean`: Pass-3 `x64_check_shard` / `arm64_walk_shard`
  6. Top-level realization (`LeanQbe/T/{Amd64,Arm64}/Examples/<NativeName>.lean`):
     `x64_chain_image`/`arm64_chain_image` (or `qbe_realize (cert := ...)` when single-file image
     mode is selected), `@[expose, native_realization]`, `#assert_std3`, and lifted `CodeImage.Spec`s.

Repository invariants statically enforced on every generated `.lean` file:
  - `module` header & `set_option autoImplicit false`
  - `<= 100` columns, `0` trailing whitespace, `< 2500` LOC/file (`<= 1500`), `<= 450` LOC/decl
  - `0` `import all`, `0` `public meta import`, `0` `public import ...Elab`
  - `0` cross-arch imports (`Amd64` vs `Arm64`), `0` `MainHints`/`Spill`/`Live` in `Build/*`
  - `0` `sorry`/`admit`/`native_decide`/`bv_decide`/`unsafe`, `#assert_std3` on every `Realization`
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

MAX_LINE_LEN = 100
MAX_FILE_LINES = 1500
MAX_DECL_LINES = 450
DEFAULT_SHARD_DIR_THRESHOLD = 6000
DEFAULT_SEG_SIZE = 16
DEFAULT_FLAT_BATCH_SIZE = 160
DEFAULT_MAX_BOUND = 2048
DEFAULT_CHUNK_SIZE = 1
DEFAULT_MAX_DIRS = 600
DEFAULT_MAX_SEG_DIRS = 550
DEFAULT_HEAVY_FN_DIRS = 200
DEFAULT_STAGED_FN_DIRS = 165
DEFAULT_MANIFEST = "scripts/manifests/flint_native.json"

LICENSE_HEADER = [
    "/-",
    "Copyright (c) 2026 LeanQbe Contributors. All rights reserved.",
    "Released under Apache 2.0 license as described in the file LICENSE.",
    "-/",
]


@dataclass(frozen=True)
class ArchConfig:
    """Architecture-specific constants for Amd64 vs Arm64 emission."""

    key: str
    dir_name: str
    arch_tag: str
    spec_suffix: str
    isa_title: str
    ns_prefix: str
    isa_mod: str
    targ_mod: str
    lemmas_mod: str
    isa_sym: str
    targ: str
    layout: str
    lt: str
    cl: str


ARCH_CONFIGS: dict[str, ArchConfig] = {
    "amd64": ArchConfig(
        key="amd64",
        dir_name="Amd64",
        arch_tag="X64",
        spec_suffix="x64",
        isa_title="SysV x86-64",
        ns_prefix="LeanQbe.T.Amd64",
        isa_mod="LeanQbe.T.Amd64.Isa",
        targ_mod="LeanQbe.T.Amd64.Targ",
        lemmas_mod="LeanQbe.T.Amd64.TargLemmas",
        isa_sym="x64Isa",
        targ="x64Target",
        layout="x64Layout",
        lt="x64LegalTarget",
        cl="x64LabelClean",
    ),
    "arm64": ArchConfig(
        key="arm64",
        dir_name="Arm64",
        arch_tag="Arm64",
        spec_suffix="arm64",
        isa_title="AAPCS64 Arm64",
        ns_prefix="LeanQbe.T.Arm64",
        isa_mod="LeanQbe.T.Arm64.Isa",
        targ_mod="LeanQbe.T.Arm64.Targ",
        lemmas_mod="LeanQbe.T.Arm64.TargLemmas",
        isa_sym="armIsa",
        targ="armTarget",
        layout="armLayout",
        lt="armLegalTarget",
        cl="armLabelClean",
    ),
}


@dataclass(frozen=True)
class LiftedSpec:
    """One `QbeCallSpec` theorem lifted via `Realization.lift` into `CodeImage.Spec`."""

    name: str
    fn: str
    abi: str
    dom: str
    post: str
    call_spec: str
    params: tuple[str, ...] = ()


@dataclass(frozen=True)
class TargetSpec:
    """Validated target specification for dual-arch sharded native realization."""

    id: str
    enabled: bool
    stem: str
    build_ns: str
    native_name: str
    src_mod: str
    src_mod_sym: str
    unit_mod: str
    unit_sym: str
    unit_open_ns: tuple[str, ...]
    fn_count: int
    est_dirs_x64: int
    est_dirs_arm64: int
    max_bound: int
    chunk_size: int
    max_dirs: int
    seg_size: int
    flat_batch_size: int
    slices: tuple[tuple[int, int], ...]
    multi_file_image: bool
    image_groups: tuple[tuple[int, ...], ...]
    sk_files: int
    enc_files: int
    chk_files: int
    x64_sort_shards: int
    x64_sort_slices: int
    staged_segs: frozenset[int]
    exports: tuple[str, ...]
    lifted_specs: tuple[LiftedSpec, ...]
    native_ns_prefix: str = ""

    def native_ns(self, arch: ArchConfig) -> str:
        """Return target namespace (`<prefix>.<Arch>.<NativeName>` or legacy `Examples`)."""
        if self.native_ns_prefix:
            return f"{self.native_ns_prefix}.{arch.dir_name}.{self.native_name}"
        return f"{arch.ns_prefix}.Examples.{self.native_name}"


def ns_to_rel_path(mod_ns: str) -> str:
    """Map a Lean module namespace (`A.B.C`) to its repo-relative path (`A/B/C.lean`)."""
    return "/".join(mod_ns.split(".")) + ".lean"


def partition_even_ranges(total: int, max_chunk: int) -> tuple[tuple[int, int], ...]:
    """Partition `[0, total)` into balanced contiguous ranges of size `<= max_chunk`."""
    if total <= 0:
        raise ValueError(f"total must be > 0, got {total}")
    if max_chunk <= 0:
        raise ValueError(f"max_chunk must be > 0, got {max_chunk}")
    k = max(1, math.ceil(total / max_chunk))
    out: list[tuple[int, int]] = []
    pos = 0
    for j in range(k):
        rem = total - pos
        rem_k = k - j
        cnt = (rem + rem_k - 1) // rem_k
        out.append((pos, pos + cnt))
        pos += cnt
    return tuple(out)


def partition_profiled_slices(
    dir_counts: list[int],
    tflat_sizes: list[int] | None = None,
    *,
    max_seg_dirs: int = 550,
    max_seg_fns: int = DEFAULT_SEG_SIZE,
    heavy_tflat: int = 120,
    heavy_dirs: int = 200,
) -> tuple[tuple[int, int], ...]:
    """Partition functions into RSS-safe `Seg*` slices isolating auto-staged heavy functions.

    Any function with `tflat_size >= heavy_tflat` (triggering `seg_cert!` auto-staging) or
    `dir_count >= heavy_dirs` is placed in its own 1-function `Seg*` leaf so peak worker RSS
    stays `<= 3 GB`; remaining functions are packed up to `(max_seg_fns, max_seg_dirs)`.
    """
    n = len(dir_counts)
    if n <= 0:
        raise ValueError("dir_counts must be non-empty")
    if tflat_sizes is not None and len(tflat_sizes) != n:
        raise ValueError(f"tflat_sizes length {len(tflat_sizes)} != dir_counts length {n}")
    out: list[tuple[int, int]] = []
    cur_start: int | None = None
    cur_dirs = 0
    cur_fns = 0
    for i, d in enumerate(dir_counts):
        tf = tflat_sizes[i] if tflat_sizes is not None else 0
        is_heavy = d >= heavy_dirs or tf >= heavy_tflat
        if is_heavy:
            if cur_start is not None:
                out.append((cur_start, i))
                cur_start = None
                cur_dirs = 0
                cur_fns = 0
            out.append((i, i + 1))
            continue
        if cur_start is None:
            cur_start = i
            cur_dirs = d
            cur_fns = 1
        elif cur_fns + 1 > max_seg_fns or cur_dirs + d > max_seg_dirs:
            out.append((cur_start, i))
            cur_start = i
            cur_dirs = d
            cur_fns = 1
        else:
            cur_dirs += d
            cur_fns += 1
    if cur_start is not None:
        out.append((cur_start, n))
    return tuple(out)


def estimate_c0_fn_dirs(body: str) -> int:
    """Offline static x64 directive-count estimator for one C0 function body."""
    stmts = body.count(";")
    branches = len(re.findall(r"\b(?:if|else|while|for)\b", body))
    calls = len(re.findall(r"\b[a-zA-Z_]\w*\s*\(", body))
    ops = len(re.findall(r"(?:==|!=|<=|>=|<<|>>|&&|\|\||[+\-*/%&|^])", body))
    return max(12, int(round(1.32 * (1.6 * stmts + 2.5 * branches + 1.2 * calls + 0.4 * ops))))


def parse_c0_blocks_from_lean(lean_path: Path) -> dict[str, list[tuple[str, int]]]:
    """Extract `{block_name: [(fn_name, est_dirs), ...]}` from C0 macro blocks in a `.lean` file."""
    blocks: dict[str, list[tuple[str, int]]] = {}
    in_c0, bname, buf = False, "", []
    for ln in lean_path.read_text(encoding="utf-8").splitlines():
        if not in_c0:
            m = re.match(r'^(?:\w+_c0!|c0!)\s+(\w+)\s+"(.*)$', ln)
            if m:
                in_c0, bname, buf = True, m.group(1), [m.group(2)]
            continue
        if ln.strip() != '"':
            buf.append(ln)
            continue
        in_c0 = False
        code = re.sub(r"//.*", "", re.sub(r"/\*.*?\*/", "", "\n".join(buf), flags=re.S))
        fns: list[tuple[str, int]] = []
        i, n, sig_start = 0, len(code), 0
        while i < n:
            if code[i] == ";":
                sig_start = i + 1
                i += 1
            elif code[i] == "{":
                header = code[sig_start:i].strip()
                depth, j = 1, i + 1
                while j < n and depth > 0:
                    depth += (code[j] == "{") - (code[j] == "}")
                    j += 1
                mfn = re.search(r"\b([a-zA-Z_]\w*)\s*\([^()]*\)\s*$", header, re.S)
                if mfn and not header.startswith(("typedef", "struct", "enum", "union")):
                    fns.append((mfn.group(1), estimate_c0_fn_dirs(header + " " + code[i:j])))
                sig_start = i = j
            else:
                i += 1
        blocks[bname] = fns
    return blocks


def resolve_module_fn_weights(
    repo_root: Path, src_mod: str, src_mod_sym: str
) -> list[tuple[str, int]]:
    """Statically resolve `[(fn_name, est_dirs), ...]` for `src_mod.src_mod_sym.fns`."""
    parsed_blocks: dict[str, dict[str, list[tuple[str, int]]]] = {}
    parsed_defs: dict[str, dict[str, str]] = {}
    parsed_imps: dict[str, list[str]] = {}
    def_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+)?def\s+(\w+)\s*:\s*"
        r"(?:Module|List\s+Fn)\s*:=\s*(.*?)(?=\n\s*(?:/--|def\s|theorem\s|end\b|$))",
        re.M | re.S,
    )

    def _load_mod(mod: str) -> None:
        if mod in parsed_defs:
            return
        p = repo_root / ns_to_rel_path(mod)
        if not p.is_file():
            parsed_blocks[mod], parsed_defs[mod], parsed_imps[mod] = {}, {}, []
            return
        txt = p.read_text(encoding="utf-8")
        parsed_blocks[mod] = parse_c0_blocks_from_lean(p)
        parsed_imps[mod] = re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", txt, re.M)
        parsed_defs[mod] = {m.group(1): m.group(2).strip() for m in def_pat.finditer(txt)}

    def _find_sym(mod: str, sym: str, visited: set[str]) -> tuple[str, str] | None:
        if mod in visited:
            return None
        visited.add(mod)
        _load_mod(mod)
        if sym in parsed_defs[mod]:
            return (mod, parsed_defs[mod][sym])
        if sym.endswith("_fns") and sym[:-4] in parsed_blocks[mod]:
            return (mod, f"__BLOCK__:{sym[:-4]}")
        for imp in parsed_imps[mod]:
            if imp.startswith("LeanQbe.T."):
                hit = _find_sym(imp, sym, visited)
                if hit is not None:
                    return hit
        return None

    def _find_fn_weight(mod: str, fn_nm: str, visited: set[str]) -> int | None:
        if mod in visited:
            return None
        visited.add(mod)
        _load_mod(mod)
        for fns in parsed_blocks[mod].values():
            for nm, w in fns:
                if nm == fn_nm:
                    return w
        for imp in parsed_imps[mod]:
            if imp.startswith("LeanQbe.T."):
                hit = _find_fn_weight(imp, fn_nm, visited)
                if hit is not None:
                    return hit
        return None

    def _eval_expr(mod: str, expr: str) -> list[tuple[str, int]]:
        s = expr.strip()
        if s.startswith("⟨"):
            s = s[1:].split(",", 1)[0].strip()
        elif s.startswith("{"):
            m_fns = re.search(r"\bfns\s*:=\s*(.*?)(?:,|\}|$)", s, re.S)
            if m_fns is not None:
                s = m_fns.group(1).strip()
        out: list[tuple[str, int]] = []
        for part in (p.strip() for p in s.split("++") if p.strip()):
            if part.startswith("[") and part.endswith("]"):
                for tok in (t.strip() for t in part[1:-1].split(",") if t.strip()):
                    fn_nm = tok.split(".")[-1]
                    w = _find_fn_weight(mod, fn_nm, set())
                    out.append((fn_nm, w if w is not None else 25))
                continue
            sym = (part[:-4] if part.endswith(".fns") else part).split(".")[-1]
            hit = _find_sym(mod, sym, set())
            if hit is None:
                raise ValueError(f"cannot resolve `{part}` from `{mod}`")
            if hit[1].startswith("__BLOCK__:"):
                out.extend(parsed_blocks[hit[0]][hit[1].split(":", 1)[1]])
            else:
                out.extend(_eval_expr(hit[0], hit[1]))
        return out

    hit = _find_sym(src_mod, src_mod_sym, set())
    if hit is None:
        raise ValueError(f"cannot locate `{src_mod_sym}` in `{src_mod}` under `{repo_root}`")
    return _eval_expr(hit[0], hit[1])


def partition_weighted_groups(
    weights: list[int], n_groups: int
) -> tuple[tuple[int, ...], ...]:
    """Contiguously partition `0..len(weights)-1` into `g` groups minimizing max group weight."""
    n = len(weights)
    if n <= 0:
        raise ValueError("weights must be non-empty")
    g = max(1, min(n_groups, n))
    if g == 1:
        return (tuple(range(n)),)
    if g == n:
        return tuple((i,) for i in range(n))

    def _can_pack(cap: int) -> bool:
        used, cur = 1, 0
        for w in weights:
            if cur + w > cap:
                used, cur = used + 1, w
                if used > g:
                    return False
            else:
                cur += w
        return True

    lo, hi = max(weights), sum(weights)
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if _can_pack(mid) else (mid + 1, hi)
    out: list[tuple[int, ...]] = []
    pos = 0
    for grp_idx in range(g):
        limit = n - (g - grp_idx - 1)
        cur_w, end = weights[pos], pos + 1
        while end < limit and cur_w + weights[end] <= lo:
            cur_w += weights[end]
            end += 1
        out.append(tuple(range(pos, end)))
        pos = end
    return tuple(out)


def auto_partition_weights(
    dir_counts: list[int],
    *,
    max_seg_dirs: int = DEFAULT_MAX_SEG_DIRS,
    max_seg_fns: int = DEFAULT_SEG_SIZE,
    heavy_fn_dirs: int = DEFAULT_HEAVY_FN_DIRS,
    staged_fn_dirs: int = DEFAULT_STAGED_FN_DIRS,
    n_image_shards: int | None = None,
) -> tuple[tuple[tuple[int, int], ...], tuple[tuple[int, ...], ...], frozenset[int]]:
    """Auto-slice functions by directive weight, isolate heavy fns, mark staged segs, and group."""
    slices = partition_profiled_slices(
        dir_counts, max_seg_dirs=max_seg_dirs, max_seg_fns=max_seg_fns, heavy_dirs=heavy_fn_dirs
    )
    staged_segs = frozenset(
        si
        for si, (a, b) in enumerate(slices)
        if any(dir_counts[i] >= staged_fn_dirs for i in range(a, b))
    )
    seg_weights = [sum(dir_counts[a:b]) for a, b in slices]
    image_groups = (
        partition_weighted_groups(seg_weights, n_image_shards)
        if n_image_shards is not None
        else tuple((i,) for i in range(len(slices)))
    )
    return slices, image_groups, staged_segs


def _find_src_root(manifest_path: Path, repo_root: Path | None, src_mod: str) -> Path:
    rel = ns_to_rel_path(src_mod)
    cands: list[Path] = []
    if repo_root is not None:
        cands.append(repo_root.resolve())
    cur = manifest_path.resolve().parent
    cands.extend((cur, *cur.parents, Path(__file__).resolve().parent.parent))
    for cand in cands:
        if (cand / rel).is_file():
            return cand
    return cands[0]


def group_indices_even(n_items: int, n_groups: int) -> tuple[tuple[int, ...], ...]:
    """Partition `0..n_items-1` evenly into `min(n_items, max(1, n_groups))` non-empty tuples."""
    if n_items <= 0:
        raise ValueError(f"n_items must be > 0, got {n_items}")
    g = max(1, min(n_groups, n_items))
    out: list[tuple[int, ...]] = []
    pos = 0
    for j in range(g):
        rem = n_items - pos
        rem_g = g - j
        cnt = (rem + rem_g - 1) // rem_g
        out.append(tuple(range(pos, pos + cnt)))
        pos += cnt
    return tuple(out)


def compute_flat_batches(
    slices: tuple[tuple[int, int], ...], flat_batch_size: int
) -> tuple[tuple[int, ...], ...]:
    """Group slice indices into batches whose total function count stays `<= flat_batch_size`."""
    total_fns = slices[-1][1]
    if total_fns <= flat_batch_size:
        return (tuple(range(len(slices))),)
    batches: list[list[int]] = []
    cur: list[int] = []
    cur_fns = 0
    for si, (a, b) in enumerate(slices):
        sz = b - a
        if cur and cur_fns + sz > flat_batch_size:
            batches.append(cur)
            cur = [si]
            cur_fns = sz
        else:
            cur.append(si)
            cur_fns += sz
    if cur:
        batches.append(cur)
    return tuple(tuple(b) for b in batches)


def wrap_tokens(
    prefix: str,
    tokens: list[str],
    *,
    indent: str = "  ",
    sep: str = " ",
    suffix: str = "",
) -> list[str]:
    """Wrap `prefix + sep.join(tokens) + suffix` cleanly within `MAX_LINE_LEN`."""
    if not tokens:
        return [f"{prefix}{suffix}".rstrip()]
    one = f"{prefix}{sep.join(tokens)}{suffix}"
    if len(one) <= MAX_LINE_LEN:
        return [one]
    lines: list[str] = []
    cur = prefix.rstrip()
    for idx, tok in enumerate(tokens):
        is_last = idx + 1 == len(tokens)
        piece = f"{tok}{suffix}" if is_last else tok
        joiner = sep if (cur and cur != prefix.rstrip()) else (" " if cur else "")
        if cur and len(cur) + len(joiner) + len(piece) <= MAX_LINE_LEN:
            cur = f"{cur}{joiner}{piece}"
        else:
            if cur:
                lines.append(cur)
            cur = f"{indent}{piece}"
    if cur:
        lines.append(cur)
    return lines


def format_bracket_list(
    prefix: str,
    items: list[str],
    *,
    indent: str = "  ",
    open_ch: str = "[",
    close_ch: str = "]",
) -> list[str]:
    """Format `prefix + [a, b, c]` within `MAX_LINE_LEN` columns."""
    one = f"{prefix}{open_ch}{', '.join(items)}{close_ch}"
    if len(one) <= MAX_LINE_LEN:
        return [one]
    lines: list[str] = []
    if prefix.strip():
        lines.append(prefix.rstrip())
        cur = f"{indent}{open_ch}"
    else:
        cur = f"{prefix}{open_ch}"
    cont_indent = f"{indent}  "
    for idx, item in enumerate(items):
        is_last = idx + 1 == len(items)
        tail = close_ch if is_last else ","
        piece = f"{item}{tail}"
        sep = "" if cur.endswith(open_ch) else " "
        if len(cur) + len(sep) + len(piece) <= MAX_LINE_LEN:
            cur = f"{cur}{sep}{piece}"
        else:
            lines.append(cur)
            cur = f"{cont_indent}{piece}"
    if cur:
        lines.append(cur)
    return lines


def format_array_pairs(pairs: tuple[tuple[int, int], ...], indent: str = "    ") -> list[str]:
    """Format `#[(a0, b0), (a1, b1), ...]` within `MAX_LINE_LEN`."""
    items = [f"({a}, {b})" for a, b in pairs]
    return format_bracket_list(indent, items, indent=indent, open_ch="#[", close_ch="]")


def format_exports_lit(exports: tuple[str, ...]) -> list[str]:
    """Quote exported symbol names as Lean string literals."""
    return [f'"{e}"' for e in exports]


def load_manifest(
    manifest_path: Path, repo_root: Path | None = None
) -> tuple[int, tuple[TargetSpec, ...]]:
    """Parse and strictly validate a `dual_arch_native_sharded` JSON manifest."""
    raw = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or raw.get("kind") != "dual_arch_native_sharded":
        raise ValueError(
            f"{manifest_path}: expected JSON object with `kind: 'dual_arch_native_sharded'`"
        )
    threshold = int(raw.get("default_shard_dir_threshold", DEFAULT_SHARD_DIR_THRESHOLD))
    if threshold <= 0:
        raise ValueError(f"{manifest_path}: default_shard_dir_threshold must be > 0")
    raw_targets = raw.get("targets", [])
    if not isinstance(raw_targets, list) or not raw_targets:
        raise ValueError(f"{manifest_path}: manifest requires a non-empty `targets` list")

    seen_ids: set[str] = set()
    targets: list[TargetSpec] = []
    for entry in raw_targets:
        tid = str(entry["id"])
        if tid in seen_ids:
            raise ValueError(f"{manifest_path}: duplicate target id '{tid}'")
        seen_ids.add(tid)

        fn_count = int(entry["fn_count"])
        if fn_count <= 0:
            raise ValueError(f"{tid}: fn_count must be > 0, got {fn_count}")
        seg_size = int(entry.get("seg_size", DEFAULT_SEG_SIZE))
        flat_batch_size = int(entry.get("flat_batch_size", DEFAULT_FLAT_BATCH_SIZE))

        raw_slices = entry.get("slices")
        raw_weights = entry.get("fn_weights")
        use_auto_slice = bool(entry.get("auto_slice", False)) or raw_weights is not None or any(
            k in entry for k in ("max_seg_dirs", "heavy_fn_dirs", "staged_fn_dirs")
        )
        auto_groups: tuple[tuple[int, ...], ...] | None = None
        auto_staged: frozenset[int] = frozenset()

        if raw_slices is not None:
            slices = tuple((int(pair[0]), int(pair[1])) for pair in raw_slices)
            if not slices or slices[0][0] != 0 or slices[-1][1] != fn_count:
                raise ValueError(
                    f"{tid}: explicit slices must start at 0 and end at fn_count={fn_count}"
                )
            for idx, (a, b) in enumerate(slices):
                if a >= b:
                    raise ValueError(f"{tid}: empty/inverted slice {idx}: [{a}..{b})")
                if idx > 0 and slices[idx - 1][1] != a:
                    raise ValueError(
                        f"{tid}: non-contiguous slices at {idx}: {slices[idx - 1]} -> ({a}, {b})"
                    )
        elif use_auto_slice:
            if raw_weights is not None:
                dir_counts = [int(w) for w in raw_weights]
            else:
                src_root = _find_src_root(manifest_path, repo_root, str(entry["src_mod"]))
                fn_ws = resolve_module_fn_weights(
                    src_root, str(entry["src_mod"]), str(entry["src_mod_sym"])
                )
                dir_counts = [w for _, w in fn_ws]
            if len(dir_counts) != fn_count:
                raise ValueError(
                    f"{tid}: auto_slice got {len(dir_counts)} fn weights != fn_count={fn_count}"
                )
            max_seg_dirs = int(entry.get("max_seg_dirs", DEFAULT_MAX_SEG_DIRS))
            heavy_fn_dirs = int(entry.get("heavy_fn_dirs", DEFAULT_HEAVY_FN_DIRS))
            staged_fn_dirs = int(entry.get("staged_fn_dirs", DEFAULT_STAGED_FN_DIRS))
            n_img_opt = int(entry["image_shards"]) if "image_shards" in entry else None
            slices, auto_groups, auto_staged = auto_partition_weights(
                dir_counts,
                max_seg_dirs=max_seg_dirs,
                max_seg_fns=seg_size,
                heavy_fn_dirs=heavy_fn_dirs,
                staged_fn_dirs=staged_fn_dirs,
                n_image_shards=n_img_opt,
            )
        else:
            slices = partition_even_ranges(fn_count, seg_size)

        n_segs = len(slices)
        raw_groups = entry.get("image_groups")
        if raw_groups is not None:
            image_groups = tuple(tuple(int(x) for x in grp) for grp in raw_groups)
            flat_idx = [x for grp in image_groups for x in grp]
            if flat_idx != list(range(n_segs)):
                raise ValueError(
                    f"{tid}: image_groups must partition 0..{n_segs - 1} in exact order"
                )
        elif auto_groups is not None:
            image_groups = auto_groups
        else:
            n_img = int(entry.get("image_shards", n_segs))
            image_groups = group_indices_even(n_segs, n_img)

        est_x64 = int(entry.get("est_dirs_x64", 0))
        est_arm = int(entry.get("est_dirs_arm64", 0))
        raw_mfi = entry.get("multi_file_image", "auto")
        if isinstance(raw_mfi, bool):
            multi_file = raw_mfi
        elif str(raw_mfi) == "auto":
            multi_file = max(est_x64, est_arm) > threshold
        else:
            raise ValueError(f"{tid}: multi_file_image must be bool or 'auto', got {raw_mfi!r}")

        exports = tuple(str(e) for e in entry.get("exports", []))
        if not exports:
            raise ValueError(f"{tid}: exports list must be non-empty")

        lifted_specs: list[LiftedSpec] = []
        for sp in entry.get("lifted_specs", []):
            fn_nm = str(sp["fn"])
            if fn_nm not in exports:
                raise ValueError(f"{tid}: lifted_spec '{sp['name']}' references unexported '{fn_nm}'")
            lifted_specs.append(
                LiftedSpec(
                    name=str(sp["name"]),
                    fn=fn_nm,
                    abi=str(sp["abi"]),
                    dom=str(sp["dom"]),
                    post=str(sp["post"]),
                    call_spec=str(sp["call_spec"]),
                    params=tuple(str(p) for p in sp.get("params", [])),
                )
            )

        n_shards = len(image_groups)
        sk_files = max(1, min(int(entry.get("sk_files", max(1, math.ceil(n_shards / 4)))), n_shards))
        enc_files = max(1, min(int(entry.get("enc_files", sk_files)), n_shards))
        chk_files = max(1, min(int(entry.get("chk_files", max(1, math.ceil(n_shards / 2)))), n_shards))
        x64_sort_shards = int(entry.get("x64_sort_shards", 0))
        if x64_sort_shards < 0:
            raise ValueError(f"{tid}: x64_sort_shards must be >= 0")
        x64_sort_slices = int(entry.get("x64_sort_slices", max(1, min(8, n_shards))))
        staged_segs = auto_staged | frozenset(int(x) for x in entry.get("staged_segs", []))
        for s_idx in staged_segs:
            if s_idx < 0 or s_idx >= n_segs:
                raise ValueError(f"{tid}: staged_segs index {s_idx} out of range 0..{n_segs - 1}")

        targets.append(
            TargetSpec(
                id=tid,
                enabled=bool(entry.get("enabled", True)),
                stem=str(entry["stem"]),
                build_ns=str(entry["build_ns"]),
                native_name=str(entry["native_name"]),
                src_mod=str(entry["src_mod"]),
                src_mod_sym=str(entry["src_mod_sym"]),
                unit_mod=str(entry["unit_mod"]),
                unit_sym=str(entry["unit_sym"]),
                unit_open_ns=tuple(str(ns) for ns in entry.get("unit_open_ns", [])),
                fn_count=fn_count,
                est_dirs_x64=est_x64,
                est_dirs_arm64=est_arm,
                max_bound=int(entry.get("max_bound", DEFAULT_MAX_BOUND)),
                chunk_size=int(entry.get("chunk_size", DEFAULT_CHUNK_SIZE)),
                max_dirs=int(entry.get("max_dirs", DEFAULT_MAX_DIRS)),
                seg_size=seg_size,
                flat_batch_size=flat_batch_size,
                slices=slices,
                multi_file_image=multi_file,
                image_groups=image_groups,
                sk_files=sk_files,
                enc_files=enc_files,
                chk_files=chk_files,
                x64_sort_shards=x64_sort_shards,
                x64_sort_slices=x64_sort_slices,
                staged_segs=staged_segs,
                exports=exports,
                lifted_specs=tuple(lifted_specs),
                native_ns_prefix=str(
                    entry.get("native_ns_prefix", raw.get("native_ns_prefix", ""))
                ),
            )
        )
    return threshold, tuple(targets)


def _gen_comment(manifest_label: str) -> str:
    return f"-- Generated by gen_native_sharded.py ({manifest_label}); do not edit."


def render_flat_single(t: TargetSpec, manifest_label: str) -> str:
    """Render arch-free single-file `<build_ns>/Flat.lean` materializing `fnSlice0..K-1`."""
    ns = t.build_ns
    slice_lines = format_array_pairs(t.slices, indent="    ")
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.Main",
        "public import LeanQbe.T.Flat",
        f"public import {t.src_mod}",
        "meta import Lean",
        "meta import LeanQbe.T.MainCertInline",
        f"meta import {t.src_mod}",
        "",
        "/-!",
        f"# Materialized `TFlatFn` Slices for `{t.src_mod_sym}` (`{t.id}`)",
        "",
        "Arch-free (`0` Amd64/Arm64 imports, `0` `MainHints`/`Spill`/`Live` imports)",
        f"materialization of all `{t.fn_count}` functions of `{t.src_mod_sym}` into",
        f"`{len(t.slices)}` balanced slices (`fnSlice0..fnSlice{len(t.slices) - 1}`) with",
        f"per-function kernel `rfl` bridges (`{t.stem}FlatMod_fns_eq`, `{t.stem}FlatMod_eq`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T",
        f"open {t.src_mod}",
        "",
        "public section",
        "",
        "private theorem flat_cons_eq {x y : Fn} {xs ys : List Fn} (hx : x = y) (hxs : xs = ys) :",
        "    x :: xs = y :: ys := by",
        "  rw [hx, hxs]",
        "",
        "private theorem flat_append_eq {xs1 xs2 ys1 ys2 : List Fn}",
        "    (h1 : xs1 = ys1) (h2 : xs2 = ys2) : xs1 ++ xs2 = ys1 ++ ys2 := by",
        "  rw [h1, h2]",
        "",
        "meta section",
        "",
        "open Lean Elab Command",
        "",
        "private def peelListElems (listE : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do",
        "  let mut cur := listE",
        "  let mut out : Array Lean.Expr := #[]",
        "  while true do",
        "    let w ← Lean.Meta.whnf cur",
        "    if w.isAppOfArity ``List.nil 1 then",
        "      return out",
        "    else if w.isAppOfArity ``List.cons 3 then",
        "      let args := w.getAppArgs",
        "      out := out.push args[1]!",
        "      cur := args[2]!",
        "    else",
        f'      throwError "Flat ({t.id}): expected concrete List.cons/nil spine"',
        "  return out",
        "",
        "run_cmd do",
        "  let ns ← getCurrNamespace",
        f"  let pfx := ns ++ `{t.stem}FlatMod",
        f"  let fnsNm := ns ++ `{t.stem}FlatFns",
        f"  let modNm := ns ++ `{t.stem}FlatMod",
        f"  let srcModE := Lean.mkConst ``{t.src_mod_sym}",
        "  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE",
        "  let srcArr ← liftTermElabM <| peelListElems srcModFnsE",
        "  let tfs : List TFlatFn :=",
        f"    {t.src_mod_sym}.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩",
        "  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn",
        "  let fnTy := Lean.mkConst ``LeanQbe.T.Fn",
        "  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy",
        "  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy",
        "  let modTy := Lean.mkConst ``LeanQbe.T.Module",
        "  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false",
        "  if srcArr.size != fnConsts.length then",
        f'    throwError "Flat ({t.id}): srcArr {{srcArr.size}} != fnConsts {{fnConsts.length}}"',
        f"  if srcArr.size != {t.fn_count} then",
        f'    throwError "Flat ({t.id}): expected {t.fn_count} functions, got {{srcArr.size}}"',
        "  let flatArr := flatConsts.toArray",
        "  let fnArr := fnConsts.toArray",
        "  let slices : Array (Nat × Nat) :=",
        *slice_lines,
        "  liftCoreM do",
        "    let nilFlatE := mkApp (Lean.mkConst ``List.nil [.zero]) flatTy",
        "    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy",
        "    let mut flatParts : Array Lean.Expr := #[]",
        "    let mut fnParts : Array Lean.Expr := #[]",
        "    let mut srcParts : Array Lean.Expr := #[]",
        "    let mut partEqNms : Array Name := #[]",
        "    for si in [:slices.size] do",
        "      let (a, b) := slices[si]!",
        "      let fSub := (flatArr.extract a b).toList",
        "      let fnSub := (fnArr.extract a b).toList",
        "      let srcSub := (srcArr.extract a b).toList",
        '      let fpNm := ns ++ Name.mkSimple s!"flatSlice{si}"',
        '      let fnNm := ns ++ Name.mkSimple s!"fnSlice{si}"',
        "      addCertDef fpNm listFlatTy (InlineMeta.mkListLit .zero flatTy fSub) false",
        "      addCertDef fnNm listFnTy (InlineMeta.mkListLit 1 fnTy fnSub) false",
        "      let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE",
        "      let mut restFlat := nilFnE",
        "      let mut restSrc := nilFnE",
        "      for revK in [:(b - a)] do",
        "        let k := (b - a) - 1 - revK",
        "        let i := a + k",
        "        let fFlatE := fnArr[i]!",
        "        let fSrcE := srcArr[i]!",
        f'        let stNm := ns ++ `{t.stem}FlatStep ++ Name.mkSimple s!"f{{i}}"',
        "        addKernelEqThm stNm fnTy fFlatE fSrcE .one",
        "        restProof := mkAppN (Lean.mkConst ``flat_cons_eq)",
        "          #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]",
        "        restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat",
        "        restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc",
        '      let pEqNm := ns ++ Name.mkSimple s!"fnSlice{si}_eq"',
        "      let srcListE := InlineMeta.mkListLit 1 fnTy srcSub",
        "      addCertThm pEqNm (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnNm) srcListE)",
        "        restProof",
        "      flatParts := flatParts.push (Lean.mkConst fpNm)",
        "      fnParts := fnParts.push (Lean.mkConst fnNm)",
        "      srcParts := srcParts.push srcListE",
        "      partEqNms := partEqNms.push pEqNm",
        "    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :",
        "        Lean.Expr :=",
        "      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE",
        "    let allFlatE := catExpr .zero flatTy nilFlatE flatParts",
        "    let allFnE := catExpr 1 fnTy nilFnE fnParts",
        "    let allSrcE := catExpr 1 fnTy nilFnE srcParts",
        "    addCertDef fnsNm listFlatTy allFlatE false",
        "    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)",
        "      allFnE",
        "      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))",
        "      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))",
        "      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))",
        "    addCertDef modNm modTy modVal false",
        "    let mut catProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE",
        "    let mut accFlat := nilFnE",
        "    let mut accSrc := nilFnE",
        "    for revSi in [:slices.size] do",
        "      let si := slices.size - 1 - revSi",
        "      let fp := fnParts[si]!",
        "      let sp := srcParts[si]!",
        "      catProof := mkAppN (Lean.mkConst ``flat_append_eq)",
        "        #[fp, accFlat, sp, accSrc, Lean.mkConst partEqNms[si]!, catProof]",
        "      accFlat := mkApp3 (Lean.mkConst ``List.append [1]) fnTy fp accFlat",
        "      accSrc := mkApp3 (Lean.mkConst ``List.append [1]) fnTy sp accSrc",
        f"    let spineEqNm := ns ++ `{t.stem}Fns_spine_eq",
        "    addKernelEqThm spineEqNm listFnTy allSrcE srcModFnsE .one",
        "    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)",
        "    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])",
        "      #[listFnTy, flatModFnsE, allSrcE, srcModFnsE, catProof, Lean.mkConst spineEqNm]",
        f"    addCertThm (ns ++ `{t.stem}FlatMod_fns_eq)",
        "      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatModFnsE srcModFnsE) fullEq",
        "",
        "end",
        "",
        f"/-- Whole-module equality between materialized `{t.stem}FlatMod` and `{t.src_mod_sym}`. -/",
        f"theorem {t.stem}FlatMod_eq : {t.stem}FlatMod = {t.src_mod_sym} :=",
        "  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))",
        f"    {t.stem}FlatMod_fns_eq",
        "",
        "end",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_flat_batch(
    t: TargetSpec,
    batch_idx: int,
    n_batches: int,
    slice_idxs: tuple[int, ...],
    manifest_label: str,
) -> str:
    """Render arch-free batch `<build_ns>/FlatB{batch_idx}.lean` for large (`> 160`-fn) modules."""
    ns = t.build_ns
    a0 = t.slices[slice_idxs[0]][0]
    b1 = t.slices[slice_idxs[-1]][1]
    batch_triples = [f"({si}, {t.slices[si][0]}, {t.slices[si][1]})" for si in slice_idxs]
    triple_lines = format_bracket_list(
        "    ", batch_triples, indent="    ", open_ch="#[", close_ch="]"
    )
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.Main",
        "public import LeanQbe.T.Flat",
        f"public import {t.src_mod}",
        "meta import Lean",
        "meta import LeanQbe.T.MainCertInline",
        f"meta import {t.src_mod}",
        "",
        "/-!",
        f"# Materialized `TFlatFn` Batch `{batch_idx}/{n_batches}` (`[{a0}..{b1})`, `{b1 - a0}` fns)",
        "",
        f"Arch-free slice materialization for `{t.src_mod_sym}` (`fnSlice{slice_idxs[0]}..`",
        f"`fnSlice{slice_idxs[-1]}`). Zero Amd64/Arm64 or `MainHints`/`Spill`/`Live` imports.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T",
        f"open {t.src_mod}",
        "",
        "public section",
        "",
        f"private theorem flatB{batch_idx}_cons_eq {{x y : Fn}} {{xs ys : List Fn}}",
        "    (hx : x = y) (hxs : xs = ys) : x :: xs = y :: ys := by",
        "  rw [hx, hxs]",
        "",
        "meta section",
        "",
        "open Lean Elab Command",
        "",
        "private def peelListElems (listE : Lean.Expr) : Lean.MetaM (Array Lean.Expr) := do",
        "  let mut cur := listE",
        "  let mut out : Array Lean.Expr := #[]",
        "  while true do",
        "    let w ← Lean.Meta.whnf cur",
        "    if w.isAppOfArity ``List.nil 1 then",
        "      return out",
        "    else if w.isAppOfArity ``List.cons 3 then",
        "      let args := w.getAppArgs",
        "      out := out.push args[1]!",
        "      cur := args[2]!",
        "    else",
        f'      throwError "FlatB{batch_idx} ({t.id}): expected concrete List.cons/nil spine"',
        "  return out",
        "",
        "run_cmd do",
        "  let ns ← getCurrNamespace",
        f"  let pfx := ns ++ `{t.stem}FlatB{batch_idx}",
        f"  let srcModE := Lean.mkConst ``{t.src_mod_sym}",
        "  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE",
        "  let srcArr ← liftTermElabM <| peelListElems srcModFnsE",
        f"  if srcArr.size != {t.fn_count} then",
        f'    throwError "FlatB{batch_idx} ({t.id}): expected {t.fn_count} fns, got {{srcArr.size}}"',
        f"  let subSrc := ({t.src_mod_sym}.fns.drop {a0}).take {b1 - a0}",
        "  let tfs : List TFlatFn :=",
        "    subSrc.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩",
        "  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn",
        "  let fnTy := Lean.mkConst ``LeanQbe.T.Fn",
        "  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy",
        "  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy",
        "  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false",
        "  let flatArr := flatConsts.toArray",
        "  let fnArr := fnConsts.toArray",
        "  let slices : Array (Nat × Nat × Nat) :=",
        *triple_lines,
        "  liftCoreM do",
        "    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy",
        "    for (si, a, b) in slices do",
        f"      let la := a - {a0}",
        f"      let lb := b - {a0}",
        "      let fSub := (flatArr.extract la lb).toList",
        "      let fnSub := (fnArr.extract la lb).toList",
        "      let srcSub := (srcArr.extract a b).toList",
        '      let fpNm := ns ++ Name.mkSimple s!"flatSlice{si}"',
        '      let fnNm := ns ++ Name.mkSimple s!"fnSlice{si}"',
        '      let srcNm := ns ++ Name.mkSimple s!"srcSlice{si}"',
        "      addCertDef fpNm listFlatTy (InlineMeta.mkListLit .zero flatTy fSub) false",
        "      addCertDef fnNm listFnTy (InlineMeta.mkListLit 1 fnTy fnSub) false",
        "      addCertDef srcNm listFnTy (InlineMeta.mkListLit 1 fnTy srcSub) false",
        "      let mut restProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE",
        "      let mut restFlat := nilFnE",
        "      let mut restSrc := nilFnE",
        "      for revK in [:(b - a)] do",
        "        let k := (b - a) - 1 - revK",
        "        let i := a + k",
        "        let li := la + k",
        "        let fFlatE := fnArr[li]!",
        "        let fSrcE := srcArr[i]!",
        f'        let stNm := ns ++ `{t.stem}FlatStep ++ Name.mkSimple s!"f{{i}}"',
        "        addKernelEqThm stNm fnTy fFlatE fSrcE .one",
        f"        restProof := mkAppN (Lean.mkConst ``flatB{batch_idx}_cons_eq)",
        "          #[fFlatE, fSrcE, restFlat, restSrc, Lean.mkConst stNm, restProof]",
        "        restFlat := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fFlatE restFlat",
        "        restSrc := mkApp3 (Lean.mkConst ``List.cons [1]) fnTy fSrcE restSrc",
        '      let pEqNm := ns ++ Name.mkSimple s!"fnSlice{si}_eq"',
        "      addCertThm pEqNm",
        "        (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy (Lean.mkConst fnNm) (Lean.mkConst srcNm))",
        "        restProof",
        "",
        "end",
        "",
        "end",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_flat_hub(t: TargetSpec, n_batches: int, manifest_label: str) -> str:
    """Render arch-free `<build_ns>/Flat.lean` joining batched `FlatB0..FlatB{B-1}`."""
    ns = t.build_ns
    pub_imps = [
        "public import LeanQbe.T.Main",
        "public import LeanQbe.T.Flat",
        f"public import {t.src_mod}",
        *(f"public import {ns}.FlatB{bi}" for bi in range(n_batches)),
    ]
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        *pub_imps,
        "meta import Lean",
        "meta import LeanQbe.T.MainCertInline",
        "",
        "/-!",
        f"# Materialized `TFlatFn` Hub for `{t.src_mod_sym}` (`{t.id}`)",
        "",
        f"Joins `{n_batches}` arch-free `FlatB*` batches (`{len(t.slices)}` slices, `{t.fn_count}` fns)",
        f"into `{t.stem}FlatMod` with `O(#slices)` proof `{t.stem}FlatMod_fns_eq`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T",
        f"open {t.src_mod}",
        "",
        "public section",
        "",
        "private theorem flat_append_eq {xs1 xs2 ys1 ys2 : List Fn}",
        "    (h1 : xs1 = ys1) (h2 : xs2 = ys2) : xs1 ++ xs2 = ys1 ++ ys2 := by",
        "  rw [h1, h2]",
        "",
        "meta section",
        "",
        "open Lean Elab Command",
        "",
        "run_cmd do",
        "  let ns ← getCurrNamespace",
        f"  let fnsNm := ns ++ `{t.stem}FlatFns",
        f"  let modNm := ns ++ `{t.stem}FlatMod",
        f"  let srcModE := Lean.mkConst ``{t.src_mod_sym}",
        "  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE",
        "  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn",
        "  let fnTy := Lean.mkConst ``LeanQbe.T.Fn",
        "  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy",
        "  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy",
        "  let modTy := Lean.mkConst ``LeanQbe.T.Module",
        f"  let nSlices : Nat := {len(t.slices)}",
        "  liftCoreM do",
        "    let nilFlatE := mkApp (Lean.mkConst ``List.nil [.zero]) flatTy",
        "    let nilFnE := mkApp (Lean.mkConst ``List.nil [1]) fnTy",
        "    let mut flatParts : Array Lean.Expr := #[]",
        "    let mut fnParts : Array Lean.Expr := #[]",
        "    let mut srcParts : Array Lean.Expr := #[]",
        "    let mut partEqNms : Array Name := #[]",
        "    for si in [:nSlices] do",
        '      flatParts := flatParts.push (Lean.mkConst (ns ++ Name.mkSimple s!"flatSlice{si}"))',
        '      fnParts := fnParts.push (Lean.mkConst (ns ++ Name.mkSimple s!"fnSlice{si}"))',
        '      srcParts := srcParts.push (Lean.mkConst (ns ++ Name.mkSimple s!"srcSlice{si}"))',
        '      partEqNms := partEqNms.push (ns ++ Name.mkSimple s!"fnSlice{si}_eq")',
        "    let catExpr (u : Level) (ty : Lean.Expr) (nilE : Lean.Expr) (ps : Array Lean.Expr) :",
        "        Lean.Expr :=",
        "      ps.foldr (fun p acc => mkApp3 (Lean.mkConst ``List.append [u]) ty p acc) nilE",
        "    let allFlatE := catExpr .zero flatTy nilFlatE flatParts",
        "    let allFnE := catExpr 1 fnTy nilFnE fnParts",
        "    let allSrcE := catExpr 1 fnTy nilFnE srcParts",
        "    addCertDef fnsNm listFlatTy allFlatE false",
        "    let modVal := mkApp4 (Lean.mkConst ``LeanQbe.T.Module.mk)",
        "      allFnE",
        "      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Extern))",
        "      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.Sym))",
        "      (mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.RodataDef))",
        "    addCertDef modNm modTy modVal false",
        "    let mut catProof := mkApp2 (Lean.mkConst ``Eq.refl [2]) listFnTy nilFnE",
        "    let mut accFlat := nilFnE",
        "    let mut accSrc := nilFnE",
        "    for revSi in [:nSlices] do",
        "      let si := nSlices - 1 - revSi",
        "      let fp := fnParts[si]!",
        "      let sp := srcParts[si]!",
        "      catProof := mkAppN (Lean.mkConst ``flat_append_eq)",
        "        #[fp, accFlat, sp, accSrc, Lean.mkConst partEqNms[si]!, catProof]",
        "      accFlat := mkApp3 (Lean.mkConst ``List.append [1]) fnTy fp accFlat",
        "      accSrc := mkApp3 (Lean.mkConst ``List.append [1]) fnTy sp accSrc",
        f"    let spineEqNm := ns ++ `{t.stem}Fns_spine_eq",
        "    addKernelEqThm spineEqNm listFnTy allSrcE srcModFnsE .one",
        "    let flatModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst modNm)",
        "    let fullEq := mkAppN (Lean.mkConst ``Eq.trans [2])",
        "      #[listFnTy, flatModFnsE, allSrcE, srcModFnsE, catProof, Lean.mkConst spineEqNm]",
        f"    addCertThm (ns ++ `{t.stem}FlatMod_fns_eq)",
        "      (mkApp3 (Lean.mkConst ``Eq [2]) listFnTy flatModFnsE srcModFnsE) fullEq",
        "",
        "end",
        "",
        f"/-- Whole-module equality between materialized `{t.stem}FlatMod` and `{t.src_mod_sym}`. -/",
        f"theorem {t.stem}FlatMod_eq : {t.stem}FlatMod = {t.src_mod_sym} :=",
        "  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))",
        f"    {t.stem}FlatMod_fns_eq",
        "",
        "end",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_bounds(t: TargetSpec, arch: ArchConfig, manifest_label: str) -> str:
    """Render per-arch `<NativeName>/Bounds.lean` computing compiled `hints{i}` & `ext{i}`."""
    ns = t.native_ns(arch)
    slice_lines = format_array_pairs(t.slices, indent="    ")
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.Main",
        f"public import {arch.isa_mod}",
        "meta import Lean",
        f"meta import {arch.isa_mod}",
        "meta import LeanQbe.T.MainHints",
        "meta import LeanQbe.T.MainFlat",
        "meta import LeanQbe.T.MainCertMeta",
        f"meta import {t.src_mod}",
        "",
        "/-!",
        f"# Sharded Live Hints & Stack Bounds for `{t.src_mod_sym}` ({arch.isa_title})",
        "",
        f"Computes live register-allocation hints (`hints0..hints{len(t.slices) - 1}`) and",
        f"reverse-accumulated callee stack bounds (`ext0..ext{len(t.slices) - 1}`) across all",
        f"`{len(t.slices)}` slices of `{t.src_mod_sym}` (`{t.fn_count}` functions,",
        f"`maxBound = {t.max_bound}`) with zero `Targ`/`*Lemmas*` imports.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        "",
        "public section",
        "",
        "meta section",
        "",
        "open Lean Elab Command",
        "",
        "run_cmd do",
        "  let ns ← getCurrNamespace",
        "  let flats : Array TFlatFn :=",
        f"    ({t.src_mod}.{t.src_mod_sym}.fns.map fun f =>",
        "      ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray",
        f"  if flats.size != {t.fn_count} then",
        f'    throwError "Bounds ({arch.dir_name}): expected {t.fn_count} fns, got {{flats.size}}"',
        f"  let hintsFn := spillHintsFn {arch.isa_sym}",
        "  let tasks := flats.map fun tf => Task.spawn fun () =>",
        "    let ef := earlyOptFlat tf",
        f"    let mf := midStageFlat {arch.lt} ef",
        "    let h := hintsFn mf.toFn",
        "    (mf.sig, h, TFlat.ext mf.body)",
        "  let stage1 := tasks.map Task.get",
        "  let mut acc : List (SigEntry × Nat) := []",
        f"  let mut allHints : Array {arch.isa_sym}.Hints := #[]",
        "  let mut allPairs : Array (SigEntry × Nat) := #[]",
        "  let mut i := 0",
        "  for (sig, h, ext) in stage1 do",
        f"    match checkAndBoundExt {arch.isa_sym} {arch.isa_sym}.frame.raBytes [] 0 acc h ext with",
        f'    | none => throwError "Bounds ({arch.dir_name}): bound check failed at {{i}} ({{sig.1}})"',
        "    | some b =>",
        f"      if b > {t.max_bound} then",
        f'        throwError "Bounds ({arch.dir_name}): bound {{b}} > {t.max_bound} at {{sig.1}}"',
        "      acc := (sig, b) :: acc",
        "      allHints := allHints.push h",
        "      allPairs := allPairs.push (sig, b)",
        "    i := i + 1",
        "  let slices : Array (Nat × Nat) :=",
        *slice_lines,
        f"  let listHintsTy := Lean.toTypeExpr (List {arch.isa_sym}.Hints)",
        "  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)",
        "  let tys := mkCertTypes",
        "  liftCoreM do",
        "    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy",
        "    for idx in [:slices.size] do",
        "      let (a, b) := slices[idx]!",
        f"      let hs : List {arch.isa_sym}.Hints := (allHints.extract a b).toList",
        "      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse",
        '      let hNm := ns ++ Name.mkSimple s!"hints{idx}"',
        '      let cNm := ns ++ Name.mkSimple s!"extChunk{idx}"',
        '      let eNm := ns ++ Name.mkSimple s!"ext{idx}"',
        "      addCertDef hNm listHintsTy (Lean.toExpr hs) true",
        "      addCertDef cNm tys.listExtTy (Lean.toExpr psRev) true",
        "      addCertDef eNm tys.listExtTy prevExtE true",
        "      prevExtE := mkApp3 (Lean.mkConst ``List.append [.zero]) extElemTy",
        "        (Lean.mkConst cNm) (Lean.mkConst eNm)",
        "",
        "end",
        "",
        "end",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_seg(
    t: TargetSpec,
    arch: ArchConfig,
    seg_idx: int,
    flat_import_mod: str,
    manifest_label: str,
) -> str:
    """Render per-arch `<NativeName>/Seg{seg_idx:02d}.lean` calling `seg_cert!`."""
    ns = t.native_ns(arch)
    a, b = t.slices[seg_idx]
    seg_tag = f"{seg_idx:02d}"
    opts = [
        f"(hints := hints{seg_idx})",
        f"(ext := ext{seg_idx})",
        f"(chunkSize := {t.chunk_size})",
        f"(maxDirs := {t.max_dirs})",
        f"(maxBound := {t.max_bound})",
        "(pruneExt := true)",
    ]
    if seg_idx in t.staged_segs:
        opts.append("(staged := true)")
    cmd_head = f"seg_cert! cert{seg_tag} {arch.targ} {arch.layout} {arch.lt} {arch.cl}"
    cmd_prefix = ["set_option maxRecDepth 2048 in"] if seg_idx in t.staged_segs else []
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {arch.lemmas_mod}",
        f"public import {flat_import_mod}",
        "import LeanQbe.T.MainCertFlat",
        "import LeanQbe.T.MainCertSegElab",
        "meta import Lean",
        f"meta import {arch.isa_mod}",
        f"meta import {ns}.Bounds",
        "",
        "/-!",
        f"# `{t.id}` {arch.isa_title} Cert Shard `Seg{seg_tag}` (`[{a}..{b})`, `{b - a}` fns)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        f"open {t.build_ns}",
        "",
        *cmd_prefix,
        "open scoped LeanQbe.T in",
        *wrap_tokens(f"{cmd_head} ", [f"fnSlice{seg_idx}"], indent="  "),
        *wrap_tokens("  ", opts, indent="  "),
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_cert(t: TargetSpec, arch: ArchConfig, manifest_label: str) -> str:
    """Render per-arch `<NativeName>/Cert.lean` chaining `Seg*` via `LinkedCert.ofSegs`."""
    ns = t.native_ns(arch)
    n_segs = len(t.slices)
    n_groups = len(t.image_groups)
    segs_sym = f"{t.stem}{arch.arch_tag}Segs"
    cert_sym = f"{t.stem}{arch.arch_tag}Cert"
    fns_thm = f"{t.stem}{arch.arch_tag}_fns_eq"
    link_thm = f"{t.stem}{arch.arch_tag}_link"

    seg_imps = [f"public import {ns}.Seg{i:02d}" for i in range(n_segs)]
    group_decls: list[str] = []
    for gi, idxs in enumerate(t.image_groups):
        certs_l = [f"cert{i:02d}" for i in idxs]
        group_decls.append(
            f"@[expose] public noncomputable def g{gi} :"
            f" List (SegChunks {arch.targ} {arch.lt} [] 0 {t.max_bound}) :="
        )
        group_decls.extend(format_bracket_list("  ", certs_l, indent="  "))
        group_decls.append("")

    g_names = [f"g{gi}" for gi in range(n_groups)]
    segs_rhs = wrap_tokens("  ", g_names, indent="  ", sep=" ++ ")

    ds_decls: list[str] = []
    for gi in range(n_groups):
        ds_decls.append(
            f"@[expose] public noncomputable def ds{gi} : _root_.Program :="
            f" chunksCode (SegChunks.allChunks g{gi})"
        )
    ds_names = [f"ds{gi}" for gi in range(n_groups)]
    ds_list_lines = format_bracket_list("    ", ds_names, indent="    ", close_ch="].flatten := by")
    ds_list_lines[0] = f"    {cert_sym}.code = [" + ds_list_lines[0].lstrip()[1:]
    if len(ds_list_lines[0]) > MAX_LINE_LEN:
        ds_list_lines = [
            f"    {cert_sym}.code =",
            *format_bracket_list("      ", ds_names, indent="      ", close_ch="].flatten := by"),
        ]

    # Build right-associated `ds0 ++ (ds1 ++ ... (ds{S-1} ++ []))` change term
    change_tokens: list[str] = []
    for idx, dn in enumerate(ds_names):
        if idx + 1 < n_groups:
            change_tokens.append(f"{dn} ++ (")
        else:
            change_tokens.append(f"{dn} ++ []" + ")" * (n_groups - 1))
    change_lines = wrap_tokens(
        f"  change chunksCode (SegChunks.allChunks {segs_sym}) = ",
        change_tokens,
        indent="    ",
        sep="",
    )
    if len(change_lines[0]) > MAX_LINE_LEN:
        change_lines = [
            f"  change chunksCode (SegChunks.allChunks {segs_sym}) =",
            *wrap_tokens("    ", change_tokens, indent="    ", sep=""),
        ]

    if n_groups == 1:
        flat_simp_items = ["ds0", "List.append_nil"]
    elif n_groups == 2:
        flat_simp_items = [
            "SegChunks.allChunks_append",
            "SegChunks.chunksCode_append",
            *ds_names,
            "List.append_nil",
        ]
    else:
        flat_simp_items = [
            "SegChunks.allChunks_append",
            "SegChunks.chunksCode_append",
            *ds_names,
            "List.append_nil",
            "List.append_assoc",
        ]
    flat_simp_lines = format_bracket_list("  simp only ", flat_simp_items, indent="    ")

    arm_unique_lines: list[str] = []
    if arch.key == "arm64":
        arm_unique_lines = [
            "",
            f"public theorem {t.stem}Code_unique : ∀ (i j : Nat) (l : String),",
            f"    {cert_sym}.code[i]? = some (.label l) →",
            f"    {cert_sym}.code[j]? = some (.label l) → i = j := by",
            f"  have hpart := checkLinkList_parts {cert_sym}.linkCheck",
            "  intro i j l hi hj",
            "  have h := compileModule_labelsUnique armLabelClean",
            f"    {cert_sym}.compiled.compileModule_eq hpart.2.2.2.1",
            "    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩)"
            " i j l",
            "  simp only [List.map_nil, List.append_nil] at h",
            "  exact h hi hj",
        ]

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {t.build_ns}.Flat",
        *seg_imps,
        "import LeanQbe.T.FlatLemmas",
        "",
        "/-!",
        f"# Whole-Module {arch.isa_title} `LinkedCert` (`{t.native_name}.Cert`)",
        "",
        f"Assembles `{cert_sym} : LinkedCert {arch.targ} ... {t.src_mod_sym} [] [] 0 {t.max_bound}`",
        f"over all `{t.fn_count}` functions from `{n_segs}` parallel `Seg*` shards via",
        f"`LinkedCert.ofSegs`, and exposes `{n_groups}` chunk-aligned slices"
        f" (`ds0..ds{n_groups - 1}`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        f"open {t.src_mod}",
        f"open {t.build_ns}",
        "",
        *group_decls,
        f"@[expose] public noncomputable def {segs_sym} :",
        f"    List (SegChunks {arch.targ} {arch.lt} [] 0 {t.max_bound}) :=",
        *segs_rhs,
        "",
        f"public theorem {fns_thm} :",
        f"    {t.src_mod_sym}.fns = SegChunks.allFns {segs_sym} := by",
        f"  rw [← {t.stem}FlatMod_fns_eq]",
        "  rfl",
        "",
        f"public theorem {link_thm} :",
        f"    checkLinkList {arch.layout} [] (SegChunks.allChunks {segs_sym}) = true := by",
        "  t_kernel_rfl",
        "",
        f"/-- Full `{t.fn_count}`-fn {arch.isa_title} `LinkedCert` for `{t.src_mod_sym}`. -/",
        f"@[expose] public noncomputable def {cert_sym} :",
        f"    LinkedCert {arch.targ} {arch.layout} {arch.lt} {arch.cl}",
        f"      {t.src_mod_sym} [] [] 0 {t.max_bound} :=",
        f"  LinkedCert.ofSegs {segs_sym} {fns_thm} {link_thm}",
        *arm_unique_lines,
        "",
        *ds_decls,
        "",
        f"public theorem {t.stem}Code_eq_flatten :",
        *ds_list_lines,
        *change_lines,
        f"  dsimp only [{segs_sym}]",
        *flat_simp_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_sk_shard(
    t: TargetSpec,
    arch: ArchConfig,
    file_idx: int,
    n_files: int,
    shard_idxs: tuple[int, ...],
    manifest_label: str,
) -> str:
    """Render Pass-1 sketch/meta + `abiClean` + reloc/lit shard `Sk{file_idx}.lean`."""
    ns = t.native_ns(arch)
    if arch.key == "amd64":
        doc_kind = "Sketch, `abiClean`, & `noBareRelLabelProg`"
        cmd_name = "x64_sketch_shard"
        rel_fn = "noBareRelLabelProg"
        rel_pfx = "noBareRel"
    else:
        doc_kind = "Meta, `abiClean`, & `noLitAddrProg`"
        cmd_name = "arm64_meta_shard"
        rel_fn = "noLitAddrProg"
        rel_pfx = "noLitAddr"

    body: list[str] = []
    for k, j in enumerate(shard_idxs):
        if k > 0:
            body.append("")
        body.append(f"{cmd_name} sk{j} := ds{j}")
        body.append(f"public theorem abiClean_ds{j} : abiClean ds{j} = true := by t_kernel_rfl")
        body.append(f"public theorem {rel_pfx}_ds{j} : {rel_fn} ds{j} = true := by t_kernel_rfl")

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"public import {arch.ns_prefix}.Native.AbiClean",
        f"public import {arch.ns_prefix}.Native.ByteSemDecode",
        f"public import {ns}.Cert",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        "import LeanQbe.T.FlatLemmas",
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"meta import {ns}.Cert",
        "",
        "/-!",
        f"# Pass-1 {doc_kind} Shard {file_idx}/{n_files} ({arch.dir_name} `{t.native_name}`)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck {arch.ns_prefix}.Native",
        "",
        *body,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_meta(
    t: TargetSpec,
    arch: ArchConfig,
    n_sk_files: int,
    n_shards: int,
    manifest_label: str,
) -> str:
    """Render global image metadata & label table `<NativeName>/Meta.lean`."""
    ns = t.native_ns(arch)
    sk_names = [f"sk{j}" for j in range(n_shards)]
    exp_lits = format_exports_lit(t.exports)
    meta_sym = f"{t.stem}Meta"

    priv_imps = [f"import {ns}.Sk{i}" for i in range(n_sk_files)]
    meta_imps = [f"meta import {ns}.Sk{i}" for i in range(n_sk_files)]

    if arch.key == "amd64":
        cmd = "x64_img_meta"
        tail_flag = "deferSorted" if t.x64_sort_shards > 0 else f"(sortSlices := {t.x64_sort_slices})"
    else:
        cmd = "arm64_img_meta"
        tail_flag = "allowDup"

    sk_lines = format_bracket_list(f"{cmd} {meta_sym} := ", sk_names, indent="  ")
    exp_lines = format_bracket_list(
        "  exports ", exp_lits, indent="    ", close_ch=f"] {tail_flag}"
    )
    if len(exp_lines[-1]) > MAX_LINE_LEN:
        exp_lines = [
            *format_bracket_list("  exports ", exp_lits, indent="    "),
            f"  {tail_flag}",
        ]

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        *priv_imps,
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        *meta_imps,
        "",
        "/-!",
        f"# Image Metadata & Label Table ({arch.dir_name} `{t.native_name}`, `{n_shards}` Shards)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck",
        "",
        *sk_lines,
        *exp_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_x64_sort_shard(
    t: TargetSpec,
    sort_idx: int,
    n_sort: int,
    manifest_label: str,
) -> str:
    """Render Amd64 sorted-label shard `<NativeName>/Sort{sort_idx}.lean`."""
    ns = t.native_ns(ARCH_CONFIGS["amd64"])
    meta_sym = f"{t.stem}Meta"
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.Amd64.AsmV2.ImageCheck",
        "import LeanQbe.T.Amd64.AsmV2.ImageCheckElab",
        f"public import {ns}.Meta",
        "meta import Lean",
        "meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab",
        f"meta import {ns}.Meta",
        "",
        "/-!",
        f"# Sorted-Label Shard {sort_idx}/{n_sort} (Amd64 `{t.native_name}`)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T.Amd64.AsmV2.ImageCheck",
        "",
        f"x64_sorted_shard sort{sort_idx} := {meta_sym} at {sort_idx} of {n_sort}",
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_enc_shard(
    t: TargetSpec,
    arch: ArchConfig,
    file_idx: int,
    n_files: int,
    shard_idxs: tuple[int, ...],
    manifest_label: str,
) -> str:
    """Render Pass-2 encode shard `<NativeName>/Enc{file_idx}.lean`."""
    ns = t.native_ns(arch)
    cmd = "x64_encode_shard" if arch.key == "amd64" else "arm64_encode_shard"
    meta_sym = f"{t.stem}Meta"
    body = [f"{cmd} enc{j} := ds{j} from {meta_sym} at {j}" for j in shard_idxs]
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"import {ns}.Cert",
        f"import {ns}.Meta",
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"meta import {ns}.Cert",
        f"meta import {ns}.Meta",
        "",
        "/-!",
        f"# Pass-2 Encode Shard {file_idx}/{n_files} ({arch.dir_name} `{t.native_name}`)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck",
        "",
        *body,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_lit(
    t: TargetSpec,
    arch: ArchConfig,
    n_enc_files: int,
    n_shards: int,
    manifest_label: str,
) -> str:
    """Render Pass-2 image literal assembly `<NativeName>/Lit.lean`."""
    ns = t.native_ns(arch)
    meta_sym = f"{t.stem}Meta"
    img_sym = f"{t.stem}Img"
    exp_lits = format_exports_lit(t.exports)

    priv_imps: list[str] = []
    meta_imps: list[str] = [
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"meta import {ns}.Meta",
    ]
    body: list[str] = []

    if arch.key == "amd64" and t.x64_sort_shards > 0:
        for si in range(t.x64_sort_shards):
            priv_imps.append(f"import {ns}.Sort{si}")
            meta_imps.append(f"meta import {ns}.Sort{si}")
        sort_names = [f"sort{si}" for si in range(t.x64_sort_shards)]
        body.extend(
            format_bracket_list(
                f"x64_chain_sorted {meta_sym}Sorted := {meta_sym} with ",
                sort_names,
                indent="  ",
            )
        )
        body.append("")

    for ei in range(n_enc_files):
        priv_imps.append(f"import {ns}.Enc{ei}")
        meta_imps.append(f"meta import {ns}.Enc{ei}")

    if arch.key == "amd64":
        doc_title = f"Pass-2 `Nat`-Literal Image Assembly (Amd64 `{t.native_name}`)"
        enc_elems = [f"enc{j}.rawNat" for j in range(n_shards)]
        body.append(f"x64_img_lit {img_sym} := {meta_sym}")
    else:
        doc_title = f"Pass-2 `ImageLit` Assembly (Arm64 `{t.native_name}`)"
        enc_elems = [f"enc{j}" for j in range(n_shards)]
        body.append(f"arm64_img_lit {img_sym} := {meta_sym}")

    body.extend(format_bracket_list("  with ", enc_elems, indent="    "))
    body.extend(format_bracket_list("  exports ", exp_lits, indent="    "))

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"public import {ns}.Meta",
        *priv_imps,
        *meta_imps,
        "",
        "/-!",
        f"# {doc_title}",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck",
        "",
        *body,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_chk_shard(
    t: TargetSpec,
    arch: ArchConfig,
    file_idx: int,
    n_files: int,
    shard_idxs: tuple[int, ...],
    enc_file_of_shard: dict[int, int],
    manifest_label: str,
) -> str:
    """Render Pass-3 kernel validation shard `<NativeName>/Chk{file_idx}.lean`."""
    ns = t.native_ns(arch)
    meta_sym = f"{t.stem}Meta"
    img_sym = f"{t.stem}Img"

    pub_imps = [
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"public import {ns}.Cert",
        f"public import {ns}.Meta",
    ]
    meta_imps = [
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"meta import {ns}.Cert",
        f"meta import {ns}.Meta",
    ]
    if arch.key == "amd64":
        used_enc_files = sorted({enc_file_of_shard[j] for j in shard_idxs})
        for ef in used_enc_files:
            pub_imps.append(f"public import {ns}.Enc{ef}")
            meta_imps.append(f"meta import {ns}.Enc{ef}")
    pub_imps.append(f"public import {ns}.Lit")
    meta_imps.append(f"meta import {ns}.Lit")

    if arch.key == "amd64":
        doc_kind = "Kernel Validation"
        body = [
            f"x64_check_shard chk{j} := ds{j} with enc{j} on {img_sym} using {meta_sym} at {j}"
            for j in shard_idxs
        ]
    else:
        doc_kind = "Kernel Walk Validation"
        body = [
            f"arm64_walk_shard wk{j} := ds{j} on {img_sym} using {meta_sym} at {j}"
            for j in shard_idxs
        ]

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        *pub_imps,
        *meta_imps,
        "",
        "/-!",
        f"# Pass-3 {doc_kind} Shard {file_idx}/{n_files} ({arch.dir_name} `{t.native_name}`)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck",
        "",
        *body,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def _render_flatten_cases(n_shards: int, thm_pfx: str) -> list[str]:
    """Render `rcases hds with rfl | ...` discharging each `ds{j}` shard theorem."""
    if n_shards == 1:
        return [
            "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds",
            "  subst hds",
            f"  exact {thm_pfx}_ds0",
        ]
    rfl_tokens = ["rfl" if i + 1 == n_shards else "rfl |" for i in range(n_shards)]
    rcases_lines = wrap_tokens("  rcases hds with ", rfl_tokens, indent="    ")
    return [
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds",
        *rcases_lines,
        *(f"  · exact {thm_pfx}_ds{j}" for j in range(n_shards)),
    ]


def _render_lifted_specs(t: TargetSpec, arch: ArchConfig) -> list[str]:
    """Render lifted host-free `CodeImage.Spec` theorems + `#assert_std3` guards."""
    out: list[str] = []
    img_expr = f"{t.stem}Img" if arch.key == "amd64" else f"{t.stem}Img.image"
    real_sym = f"{t.stem}Real"
    for sp in t.lifted_specs:
        thm_nm = f"{sp.name}_{arch.spec_suffix}_spec"
        if sp.params:
            head_lines = wrap_tokens(
                f"public theorem {thm_nm} ",
                list(sp.params),
                indent="    ",
                suffix=" :",
            )
        else:
            head_lines = [f"public theorem {thm_nm} :"]
        spec_line = f"    {img_expr}.Spec byteSem {sp.dom} \"{sp.fn}\" {sp.abi} {sp.post} :="
        if len(spec_line) > MAX_LINE_LEN:
            spec_lines = wrap_tokens(
                f"    {img_expr}.Spec byteSem ",
                [sp.dom, f'"{sp.fn}"', sp.abi, sp.post],
                indent="      ",
                suffix=" :=",
            )
        else:
            spec_lines = [spec_line]
        out.extend(
            [
                "",
                f"/-- Closed host-free {arch.isa_title} `CodeImage.Spec` for `{sp.fn}`. -/",
                *head_lines,
                *spec_lines,
                f"  {real_sym}.lift (by decide) {sp.call_spec}",
                "",
                f"#assert_std3 {thm_nm}",
            ]
        )
    return out


def render_native_top_sharded(
    t: TargetSpec,
    arch: ArchConfig,
    n_sk_files: int,
    n_chk_files: int,
    n_shards: int,
    manifest_label: str,
) -> str:
    """Render multi-file sharded top-level `LeanQbe/T/{Amd64,Arm64}/Examples/<NativeName>.lean`."""
    ns = t.native_ns(arch)
    cert_sym = f"{t.stem}{arch.arch_tag}Cert"
    meta_sym = f"{t.stem}Meta"
    img_sym = f"{t.stem}Img"
    real_sym = f"{t.stem}Real"
    ds_names = [f"ds{j}" for j in range(n_shards)]
    exp_lits = format_exports_lit(t.exports)

    pub_imps = [
        f"public import {arch.ns_prefix}.Native.Realize",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"public import {t.unit_mod}",
        "public import LeanQbe.T.Native.ExecConfig",
        f"public import {ns}.Cert",
    ]
    priv_imps = [f"import {arch.ns_prefix}.AsmV2.ImageCheckElab"]
    if arch.key == "amd64":
        pub_imps.append(f"public import {ns}.Meta")
        pub_imps.append(f"public import {ns}.Lit")
    else:
        pub_imps.append(f"public import {ns}.Lit")
        priv_imps.append(f"import {ns}.Meta")

    for i in range(n_sk_files):
        priv_imps.append(f"import {ns}.Sk{i}")
    for i in range(n_chk_files):
        priv_imps.append(f"import {ns}.Chk{i}")
    priv_imps.extend(
        [
            "import LeanQbe.T.FlatLemmas",
            "import LeanQbe.T.Native.Std3Guard",
        ]
    )

    meta_imps = [
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        f"meta import {ns}.Cert",
        f"meta import {ns}.Meta",
        f"meta import {ns}.Lit",
        *(f"meta import {ns}.Chk{i}" for i in range(n_chk_files)),
        "meta import LeanQbe.T.Native.Std3Guard",
    ]

    other_arch = "Arm64" if arch.key == "amd64" else "x86-64"
    open_extra = [f"open {ons}" for ons in t.unit_open_ns]
    exp_list_lines = format_bracket_list("    ", exp_lits, indent="    ")

    if arch.key == "amd64":
        chk_names = [f"chk{j}" for j in range(n_shards)]
        chain_lines = [
            "open LeanQbe.T.Amd64.AsmV2.ImageCheck in",
            f"x64_chain_image {img_sym} := {cert_sym}.code",
            *format_bracket_list("  from ", ds_names, indent="    "),
            *format_bracket_list("  with ", chk_names, indent="    "),
            f"  using {meta_sym}",
        ]
        if t.x64_sort_shards > 0:
            chain_lines.append(f"  (sorted := {meta_sym}Sorted)")
        chain_lines.append(f"  proof {t.stem}Code_eq_flatten")

        rel_lines = [
            f"public theorem {t.stem}_noBareRelLabel :",
            f"    ∀ base : Int64, base.toUInt64.toNat + {img_sym}.text.size < 2 ^ 64 →",
            f"      noBareRelLabelProg ({img_sym}.hostOf base).prog = true := by",
            "  intro base _",
            f"  change noBareRelLabelProg {cert_sym}.code = true",
            f"  rw [{t.stem}Code_eq_flatten]",
            "  refine noBareRelLabelProg_flatten fun ds hds => ?_",
            *_render_flatten_cases(n_shards, "noBareRel"),
        ]
        ok_lines = [
            f"public theorem {img_sym}_ok : ImageOk {img_sym}",
            *format_bracket_list("    ", exp_lits, indent="    ", close_ch="] :="),
            f"  ImageOk.of_checkValidNat {img_sym}.valid",
        ]
        real_lines = [
            f"/-- Closed host-free {arch.isa_title} `byteSem` realization of `{t.unit_sym}`",
            f"(`0` `hbuild`, `0` {other_arch} imports, `abiClean`, `<= std3`). -/",
            f"@[expose, native_realization] public noncomputable def {real_sym} :",
            f"    Realization byteSem {t.unit_sym} :=",
            f"  realizeLinked {t.unit_sym} {cert_sym} (by decide)",
            f"    {img_sym}",
            *exp_list_lines,
            f"    {img_sym}_ok {img_sym}.hostOf {img_sym}.loaded",
            f"    {t.stem}_abiClean {t.stem}_noBareRelLabel",
        ]
    else:
        wk_names = [f"wk{j}" for j in range(n_shards)]
        chain_lines = [
            "open LeanQbe.T.Arm64.AsmV2.ImageCheck in",
            f"arm64_chain_image {img_sym} := {cert_sym}.code",
            *format_bracket_list("  from ", ds_names, indent="    "),
            *format_bracket_list("  with ", wk_names, indent="    "),
            f"  unique {t.stem}Code_unique",
            f"  proof {t.stem}Code_eq_flatten",
        ]
        rel_lines = [
            f"public theorem {t.stem}_noLitAddr :",
            f"    ∀ base : Int64, base.toUInt64.toNat + {img_sym}.image.text.size < 2 ^ 64 →",
            f"      noLitAddrProg (imageHostOf {img_sym}.core base).prog = true := by",
            "  intro base _",
            f"  rw [imageHostOf_prog, noLitAddrProg_append, {t.stem}Code_eq_flatten]",
            "  simp only [Bool.and_eq_true]",
            f"  refine ⟨noLitAddrProg_flatten fun ds hds => ?_, noLitAddrProg_poolTail {img_sym}⟩",
            *_render_flatten_cases(n_shards, "noLitAddr"),
        ]
        ok_lines = [
            f"public theorem {img_sym}_ok : ImageOk {img_sym}.image",
            *format_bracket_list("    ", exp_lits, indent="    ", close_ch="] :="),
            f"  ImageOk.of_checkValidNat (checkImageCore_validNat {img_sym}.core)",
        ]
        real_lines = [
            f"/-- Closed host-free {arch.isa_title} `byteSem` realization of `{t.unit_sym}`",
            f"(`0` `hbuild`, `0` {other_arch} imports, `abiClean`, `<= std3`). -/",
            f"@[expose, native_realization] public noncomputable def {real_sym} :",
            f"    Realization byteSem {t.unit_sym} :=",
            f"  realizeLinked {t.unit_sym} {cert_sym} (by decide)",
            f"    {img_sym}.image",
            *exp_list_lines,
            f"    {img_sym}_ok (imageHostOf {img_sym}.core) {img_sym}.hosts",
            f"    {t.stem}_abiClean {t.stem}_noLitAddr",
        ]

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        *pub_imps,
        *priv_imps,
        *meta_imps,
        "",
        "/-!",
        f"# Closed Host-Free {arch.isa_title} `byteSem` Realization (`{t.native_name}`)",
        "",
        f"Zero `hbuild` hypotheses, `0` {other_arch} imports, `<= std3`, `0` `sorry`, `0` `unsafe`:",
        f"* `{cert_sym}`: sharded {arch.isa_title} `LinkedCert` over all `{t.fn_count}` functions",
        f"  of `{t.unit_sym}.mod` (`{len(t.slices)}` parallel `Seg*` shards).",
        f"* `{img_sym}`: kernel-validated relocation-free code image assembled from `{n_shards}`",
        f"  multi-file `ImageCheck` shards exporting `{len(t.exports)}` symbol(s).",
        f"* `@[native_realization] {real_sym} : Realization byteSem {t.unit_sym}`",
        "  (guarded by `#assert_std3`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T LeanQbe.T.Native",
        *open_extra,
        f"open {arch.ns_prefix} {arch.ns_prefix}.AsmV2 {arch.ns_prefix}.AsmV2.ImageCheck",
        f"open {arch.ns_prefix}.Native",
        "",
        *chain_lines,
        "",
        f"public theorem {t.stem}_abiClean : abiClean {cert_sym}.code = true := by",
        f"  rw [{t.stem}Code_eq_flatten]",
        "  refine abiClean_flatten fun ds hds => ?_",
        *_render_flatten_cases(n_shards, "abiClean"),
        "",
        *rel_lines,
        "",
        *ok_lines,
        "",
        *real_lines,
        "",
        f"#assert_std3 {real_sym}",
        *_render_lifted_specs(t, arch),
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_native_top_single(
    t: TargetSpec,
    arch: ArchConfig,
    n_shards: int,
    manifest_label: str,
) -> str:
    """Render single-file `qbe_realize (cert := ...)` top-level `<NativeName>.lean`."""
    ns = t.native_ns(arch)
    cert_sym = f"{t.stem}{arch.arch_tag}Cert"
    real_sym = f"{t.stem}Real"
    exp_lits = format_exports_lit(t.exports)
    other_arch = "Arm64" if arch.key == "amd64" else "x86-64"
    open_extra = [f"open {ons}" for ons in t.unit_open_ns]
    opts = [
        f"(name := {t.stem})",
        f"(cert := {cert_sym})",
        f"(imageShards := {n_shards})",
    ]
    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.Native.Realize",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"public import {t.unit_mod}",
        "public import LeanQbe.T.Native.ExecConfig",
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {ns}.Cert",
        f"import {arch.ns_prefix}.Native.RealizeElab",
        "import LeanQbe.T.Native.Std3Guard",
        "meta import Lean",
        f"meta import {arch.ns_prefix}.Native.RealizeElab",
        f"meta import {t.unit_mod}",
        f"meta import {ns}.Cert",
        "meta import LeanQbe.T.Native.Std3Guard",
        "",
        "/-!",
        f"# Closed Host-Free {arch.isa_title} `byteSem` Realization (`{t.native_name}`)",
        "",
        f"Zero `hbuild` hypotheses, `0` {other_arch} imports, `<= std3`:",
        f"* Reuses sharded `{cert_sym}` (`{t.fn_count}` fns across `{len(t.slices)}` `Seg*` files).",
        f"* Emits `{t.stem}Img` & `@[native_realization] {real_sym}` via `qbe_realize`.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T LeanQbe.T.Native",
        *open_extra,
        f"open {arch.ns_prefix} {arch.ns_prefix}.AsmV2 {arch.ns_prefix}.AsmV2.ImageCheck",
        f"open {arch.ns_prefix}.Native",
        "",
        f"qbe_realize {t.unit_sym}",
        *format_bracket_list("  exports ", exp_lits, indent="    "),
        *wrap_tokens("  ", opts, indent="  "),
        "",
        f"#assert_std3 {real_sym}",
        *_render_lifted_specs(t, arch),
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def plan_target_files(
    t: TargetSpec,
    arches: tuple[str, ...],
    manifest_label: str,
) -> list[tuple[str, str]]:
    """Build deterministic `(repo_rel_path, content)` pairs for one `TargetSpec`."""
    files: list[tuple[str, str]] = []

    # 1. Arch-free `TFlatFn` materialization under `<build_ns>/`
    flat_batches = compute_flat_batches(t.slices, t.flat_batch_size)
    flat_mod_of_slice: dict[int, str] = {}
    if len(flat_batches) == 1:
        flat_mod = f"{t.build_ns}.Flat"
        files.append((ns_to_rel_path(flat_mod), render_flat_single(t, manifest_label)))
        for si in range(len(t.slices)):
            flat_mod_of_slice[si] = flat_mod
    else:
        for bi, sidxs in enumerate(flat_batches):
            bmod = f"{t.build_ns}.FlatB{bi}"
            files.append(
                (
                    ns_to_rel_path(bmod),
                    render_flat_batch(t, bi, len(flat_batches), sidxs, manifest_label),
                )
            )
            for si in sidxs:
                flat_mod_of_slice[si] = bmod
        hub_mod = f"{t.build_ns}.Flat"
        files.append(
            (ns_to_rel_path(hub_mod), render_flat_hub(t, len(flat_batches), manifest_label))
        )

    # 2. Per-arch shards & top-level realization
    n_shards = len(t.image_groups)
    sk_groups = group_indices_even(n_shards, t.sk_files)
    enc_groups = group_indices_even(n_shards, t.enc_files)
    chk_groups = group_indices_even(n_shards, t.chk_files)
    enc_file_of_shard = {j: fi for fi, grp in enumerate(enc_groups) for j in grp}

    for arch_key in arches:
        arch = ARCH_CONFIGS[arch_key]
        base_mod = t.native_ns(arch)

        files.append((ns_to_rel_path(f"{base_mod}.Bounds"), render_bounds(t, arch, manifest_label)))

        for si in range(len(t.slices)):
            seg_mod = f"{base_mod}.Seg{si:02d}"
            files.append(
                (
                    ns_to_rel_path(seg_mod),
                    render_seg(t, arch, si, flat_mod_of_slice[si], manifest_label),
                )
            )

        files.append((ns_to_rel_path(f"{base_mod}.Cert"), render_cert(t, arch, manifest_label)))

        if t.multi_file_image:
            for fi, grp in enumerate(sk_groups):
                files.append(
                    (
                        ns_to_rel_path(f"{base_mod}.Sk{fi}"),
                        render_sk_shard(t, arch, fi, len(sk_groups), grp, manifest_label),
                    )
                )
            files.append(
                (
                    ns_to_rel_path(f"{base_mod}.Meta"),
                    render_meta(t, arch, len(sk_groups), n_shards, manifest_label),
                )
            )
            if arch.key == "amd64" and t.x64_sort_shards > 0:
                for si in range(t.x64_sort_shards):
                    files.append(
                        (
                            ns_to_rel_path(f"{base_mod}.Sort{si}"),
                            render_x64_sort_shard(t, si, t.x64_sort_shards, manifest_label),
                        )
                    )
            for fi, grp in enumerate(enc_groups):
                files.append(
                    (
                        ns_to_rel_path(f"{base_mod}.Enc{fi}"),
                        render_enc_shard(t, arch, fi, len(enc_groups), grp, manifest_label),
                    )
                )
            files.append(
                (
                    ns_to_rel_path(f"{base_mod}.Lit"),
                    render_lit(t, arch, len(enc_groups), n_shards, manifest_label),
                )
            )
            for fi, grp in enumerate(chk_groups):
                files.append(
                    (
                        ns_to_rel_path(f"{base_mod}.Chk{fi}"),
                        render_chk_shard(
                            t, arch, fi, len(chk_groups), grp, enc_file_of_shard, manifest_label
                        ),
                    )
                )
            files.append(
                (
                    ns_to_rel_path(base_mod),
                    render_native_top_sharded(
                        t, arch, len(sk_groups), len(chk_groups), n_shards, manifest_label
                    ),
                )
            )
        else:
            files.append(
                (
                    ns_to_rel_path(base_mod),
                    render_native_top_single(t, arch, n_shards, manifest_label),
                )
            )

    return files


_BANNED_TOK_RE = re.compile(
    r"\b(?:sorry|admit|native_decide|bv_decide|unsafe|import\s+all)\b"
)
_H1_FORBIDDEN_RE = re.compile(
    r"\bLeanQbe\.T\.(?:Live|LiveW62|Spill|MainHints|MainSplice)\b"
)
_DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|meta|scoped|local)\s+)*"
    r"(?:theorem|def|abbrev|structure|inductive|run_cmd)\b"
)


def _strip_comments_for_scan(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in no_block.splitlines())


def validate_generated_files(files: list[tuple[str, str]]) -> None:
    """Enforce formatting, LOC/decl, arch-isolation, and firewall invariants on emitted files."""
    seen_paths: set[str] = set()
    for rel, content in files:
        if rel in seen_paths:
            raise ValueError(f"duplicate generated path: {rel}")
        seen_paths.add(rel)
        if not content.endswith("\n"):
            raise ValueError(f"{rel}: missing trailing newline")
        lines = content.splitlines()
        if len(lines) > MAX_FILE_LINES:
            raise ValueError(f"{rel}: {len(lines)} LOC exceeds <= {MAX_FILE_LINES}")
        if "module" not in lines[:10]:
            raise ValueError(f"{rel}: missing `module` header")
        if "set_option autoImplicit false" not in lines:
            raise ValueError(f"{rel}: missing `set_option autoImplicit false`")
        for idx, ln in enumerate(lines, 1):
            if len(ln) > MAX_LINE_LEN:
                raise ValueError(f"{rel}:{idx}: line width {len(ln)} > {MAX_LINE_LEN}: {ln}")
            if ln.endswith((" ", "\t")):
                raise ValueError(f"{rel}:{idx}: trailing whitespace")

        # Check max declaration span <= MAX_DECL_LINES
        decl_starts = [i for i, ln in enumerate(lines) if _DECL_START_RE.match(ln)]
        for k, st in enumerate(decl_starts):
            end = decl_starts[k + 1] if k + 1 < len(decl_starts) else len(lines)
            if end - st > MAX_DECL_LINES:
                raise ValueError(f"{rel}:{st + 1}: declaration span {end - st} > {MAX_DECL_LINES}")

        code = _strip_comments_for_scan(content)
        m = _BANNED_TOK_RE.search(code)
        if m:
            raise ValueError(f"{rel}: forbidden token `{m.group(0)}`")
        if re.search(r"^\s*public\s+meta\s+import\b", code, re.M):
            raise ValueError(f"{rel}: forbidden `public meta import`")
        if re.search(r"^\s*public\s+import\s+\S*Elab\b", code, re.M):
            raise ValueError(f"{rel}: forbidden `public import *Elab`")

        if "/Build/" in f"/{rel}":
            if _H1_FORBIDDEN_RE.search(code):
                raise ValueError(f"{rel}: `[H1]` violation (MainHints/Spill/Live in Build/)")
            if re.search(r"\bLeanQbe\.T\.(?:Amd64|Arm64)\b", code):
                raise ValueError(f"{rel}: Build/Flat file must stay arch-free")
        if "/Amd64/" in f"/{rel}" and re.search(r"\b(?:Arm64|AArch64)\b", code):
            raise ValueError(f"{rel}: cross-arch Arm64 reference in Amd64 file")
        if "/Arm64/" in f"/{rel}" and re.search(r"\b(?:Amd64|Kraken\.X64)\b", code):
            raise ValueError(f"{rel}: cross-arch Amd64 reference in Arm64 file")
        if re.match(
            r"^(?:LeanQbe/T/(?:Amd64|Arm64)/Examples|LeanQbe/T/Examples/[^/]+/(?:Amd64|Arm64))"
            r"/Native[^/]+\.lean$",
            rel,
        ):
            if "#assert_std3" not in code:
                raise ValueError(f"{rel}: top-level Native realization missing `#assert_std3`")


def parse_arches(raw: str) -> tuple[str, ...]:
    """Parse comma-separated `--arch` option into validated ordered keys."""
    out: list[str] = []
    for tok in raw.split(","):
        k = tok.strip().lower()
        if not k:
            continue
        if k not in ARCH_CONFIGS:
            raise ValueError(f"unknown arch '{k}' (expected amd64, arm64)")
        if k not in out:
            out.append(k)
    if not out:
        raise ValueError("--arch must specify at least one architecture")
    return tuple(out)


def build_plan(
    manifest_path: Path,
    repo_root: Path,
    *,
    arches: tuple[str, ...] = ("amd64", "arm64"),
    target_filter: set[str] | None = None,
    include_disabled: bool = False,
) -> tuple[list[TargetSpec], list[tuple[str, str]]]:
    """Load manifest, select targets, render all files, and validate invariants."""
    _, all_targets = load_manifest(manifest_path, repo_root=repo_root)
    if target_filter is not None:
        known = {t.id for t in all_targets}
        unknown = sorted(target_filter - known)
        if unknown:
            raise ValueError(f"unknown target(s): {', '.join(unknown)}")
        selected = [t for t in all_targets if t.id in target_filter]
    else:
        selected = [t for t in all_targets if include_disabled or t.enabled]
    try:
        manifest_label = manifest_path.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        manifest_label = manifest_path.name
    files: list[tuple[str, str]] = []
    for t in selected:
        files.extend(plan_target_files(t, arches, manifest_label))
    validate_generated_files(files)
    return selected, files


def apply_plan(root: Path, files: list[tuple[str, str]], *, write: bool) -> tuple[int, list[str]]:
    """Either write files deterministically or check exact disk parity (`--check`)."""
    diffs: list[str] = []
    changed = 0
    for rel, expected in files:
        dest = root / rel
        if dest.is_file() and dest.read_text(encoding="utf-8") == expected:
            continue
        diffs.append(rel)
        if write:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(expected, encoding="utf-8")
            changed += 1
    return changed, diffs


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic dual-arch sharded native realization generator."
    )
    parser.add_argument("--manifest", default=DEFAULT_MANIFEST, help="JSON manifest path.")
    parser.add_argument(
        "--root", default=str(Path(__file__).resolve().parent.parent), help="Repository root dir."
    )
    parser.add_argument("--arch", default="amd64,arm64", help="Comma-separated arches.")
    parser.add_argument("--targets", default=None, help="Comma-separated target IDs.")
    parser.add_argument(
        "--include-disabled", action="store_true", help="Include disabled targets (dry-runs/tests)."
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Verify disk parity (default).")
    mode.add_argument("--write", action="store_true", help="Write generated files to disk.")
    mode.add_argument("--list", action="store_true", help="Print planned targets and files.")
    mode.add_argument(
        "--profile-slices", action="store_true", help="Print offline C0 directive-weight profile."
    )
    args = parser.parse_args(argv)

    root = Path(args.root).resolve()
    manifest_path = Path(args.manifest)
    if not manifest_path.is_absolute():
        manifest_path = root / manifest_path
    arches = parse_arches(args.arch)
    target_filter = (
        {tok.strip() for tok in args.targets.split(",") if tok.strip()}
        if args.targets
        else None
    )

    selected, files = build_plan(
        manifest_path,
        root,
        arches=arches,
        target_filter=target_filter,
        include_disabled=args.include_disabled,
    )

    if args.profile_slices:
        for t in selected:
            src_root = _find_src_root(manifest_path, root, t.src_mod)
            ws = resolve_module_fn_weights(src_root, t.src_mod, t.src_mod_sym)
            dirs = [w for _, w in ws]
            seg_dirs = [sum(dirs[a:b]) for a, b in t.slices]
            grp_dirs = [sum(seg_dirs[si] for si in grp) for grp in t.image_groups]
            iso_fns = [ws[a][0] for a, b in t.slices if b - a == 1]
            print(
                f"target={t.id} fns={t.fn_count} est_dirs={sum(dirs)} segs={len(t.slices)} "
                f"isolated_1fn={len(iso_fns)} staged={len(t.staged_segs)} "
                f"max_seg_dirs={max(seg_dirs)} img_shards={len(t.image_groups)} "
                f"ds_dirs=[{min(grp_dirs)}..{max(grp_dirs)}] "
                f"sk={t.sk_files} enc={t.enc_files} chk={t.chk_files} sort={t.x64_sort_shards}"
            )
        return 0

    if args.list:
        for t in selected:
            mode_tag = "multi-file-image" if t.multi_file_image else "single-file-qbe_realize"
            print(
                f"target={t.id} enabled={t.enabled} fns={t.fn_count} segs={len(t.slices)} "
                f"img_shards={len(t.image_groups)} mode={mode_tag}"
            )
        for rel, _ in files:
            print(f"  {rel}")
        print(f"total: {len(files)} file(s)")
        return 0

    if args.write:
        changed, _ = apply_plan(root, files, write=True)
        print(
            f"gen_native_sharded: wrote {changed}/{len(files)} file(s) "
            f"for {len(selected)} target(s) ({','.join(arches)})"
        )
        return 0

    _, diffs = apply_plan(root, files, write=False)
    if diffs:
        print(
            f"gen_native_sharded: {len(diffs)}/{len(files)} file(s) out of date:",
            file=sys.stderr,
        )
        for rel in diffs[:25]:
            print(f"  {rel}", file=sys.stderr)
        if len(diffs) > 25:
            print(f"  ... (+{len(diffs) - 25} more)", file=sys.stderr)
        return 1
    print(
        f"gen_native_sharded: OK ({len(files)}/{len(files)} files up to date "
        f"for {len(selected)} target(s), {','.join(arches)})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
