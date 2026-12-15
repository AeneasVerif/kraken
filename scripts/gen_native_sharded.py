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
from pathlib import Path
from typing import Any

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import _gen_native_prefix as _pfx  # noqa: E402
import _gen_native_sharded_render as _render  # noqa: E402
from _gen_native_sharded_render import (  # noqa: E402, F401
    ARCH_CONFIGS,
    LICENSE_HEADER,
    MAX_LINE_LEN,
    ArchConfig,
    LiftedSpec,
    TargetSpec,
    _gen_comment,
    _render_flatten_cases,
    _render_lifted_specs,
    _seg_uses_live_hints,
    format_array_pairs,
    format_bracket_list,
    format_exports_lit,
    render_bounds,
    render_cert,
    render_chk_shard,
    render_enc_shard,
    render_flat_batch,
    render_flat_hub,
    render_flat_single,
    render_lit,
    render_meta,
    render_native_top_sharded,
    render_native_top_single,
    render_seg,
    render_seg_batch,
    render_sk_shard,
    render_x64_sort_shard,
    wrap_tokens,
)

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
        prefix_spec = _pfx.parse_prefix_spec(tid, entry.get("prefix"), fn_count)
        slice_fn_count = (fn_count - prefix_spec.fn_count) if prefix_spec else fn_count
        slice_src_sym = prefix_spec.tail_src_sym if prefix_spec else str(entry["src_mod_sym"])
        seg_size = int(entry.get("seg_size", DEFAULT_SEG_SIZE))
        flat_batch_size = int(entry.get("flat_batch_size", DEFAULT_FLAT_BATCH_SIZE))

        raw_slices = entry.get("slices")
        raw_weights = entry.get("fn_weights")
        use_auto_slice = bool(entry.get("auto_slice", False)) or raw_weights is not None or any(
            k in entry for k in ("max_seg_dirs", "heavy_fn_dirs", "staged_fn_dirs")
        )
        auto_groups: tuple[tuple[int, ...], ...] | None = None
        auto_staged: frozenset[int] = frozenset()
        resolved_dir_counts: list[int] | None = None

        if raw_slices is not None:
            slices = tuple((int(pair[0]), int(pair[1])) for pair in raw_slices)
            if not slices or slices[0][0] != 0 or slices[-1][1] != slice_fn_count:
                raise ValueError(
                    f"{tid}: explicit slices must start at 0 and end at fn_count={slice_fn_count}"
                )
            for idx, (a, b) in enumerate(slices):
                if a >= b:
                    raise ValueError(f"{tid}: empty/inverted slice {idx}: [{a}..{b})")
                if idx > 0 and slices[idx - 1][1] != a:
                    raise ValueError(
                        f"{tid}: non-contiguous slices at {idx}: {slices[idx - 1]} -> ({a}, {b})"
                    )
            if raw_weights is not None and len(raw_weights) == slice_fn_count:
                resolved_dir_counts = [int(w) for w in raw_weights]
        elif use_auto_slice:
            if raw_weights is not None:
                dir_counts = [int(w) for w in raw_weights]
            else:
                src_root = _find_src_root(manifest_path, repo_root, str(entry["src_mod"]))
                fn_ws = resolve_module_fn_weights(
                    src_root, str(entry["src_mod"]), slice_src_sym
                )
                dir_counts = [w for _, w in fn_ws]
            if len(dir_counts) != slice_fn_count:
                raise ValueError(
                    f"{tid}: auto_slice got {len(dir_counts)} fn weights != fn_count={slice_fn_count}"
                )
            resolved_dir_counts = dir_counts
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
            slices = partition_even_ranges(slice_fn_count, seg_size)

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
        if prefix_spec is not None and not multi_file:
            raise ValueError(f"{tid}: prefix reuse requires multi_file_image=True")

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
        total_shards = (prefix_spec.image_shards + n_shards) if prefix_spec else n_shards
        sk_files = max(1, min(int(entry.get("sk_files", max(1, math.ceil(n_shards / 4)))), n_shards))
        enc_files = max(1, min(int(entry.get("enc_files", sk_files)), total_shards))
        chk_files = max(
            1, min(int(entry.get("chk_files", max(1, math.ceil(total_shards / 2)))), total_shards)
        )
        x64_sort_shards = int(entry.get("x64_sort_shards", 0))
        if x64_sort_shards < 0:
            raise ValueError(f"{tid}: x64_sort_shards must be >= 0")
        if x64_sort_shards > 0:
            raw_sort_files = int(entry.get("x64_sort_files", x64_sort_shards))
            if raw_sort_files <= 0:
                raise ValueError(f"{tid}: x64_sort_files must be > 0, got {raw_sort_files}")
            x64_sort_files = min(raw_sort_files, x64_sort_shards)
        else:
            x64_sort_files = 0
        x64_sort_slices = int(entry.get("x64_sort_slices", max(1, min(8, n_shards))))
        staged_segs = auto_staged | frozenset(int(x) for x in entry.get("staged_segs", []))
        for s_idx in staged_segs:
            if s_idx < 0 or s_idx >= n_segs:
                raise ValueError(f"{tid}: staged_segs index {s_idx} out of range 0..{n_segs - 1}")

        raw_hints_mode = entry.get("hints_mode")
        raw_hints_live = entry.get("hints_live")
        if raw_hints_live is not None and not isinstance(raw_hints_live, bool):
            raise ValueError(f"{tid}: hints_live must be bool, got {raw_hints_live!r}")
        if raw_hints_mode is not None:
            hints_mode = str(raw_hints_mode)
            if hints_mode not in ("precomputed", "live"):
                raise ValueError(
                    f"{tid}: hints_mode must be 'precomputed' or 'live', got {hints_mode!r}"
                )
            if raw_hints_live is not None and (hints_mode == "live") != raw_hints_live:
                raise ValueError(
                    f"{tid}: conflicting hints_mode={hints_mode!r} and hints_live={raw_hints_live!r}"
                )
        elif raw_hints_live is not None:
            hints_mode = "live" if raw_hints_live else "precomputed"
        else:
            hints_mode = "precomputed"

        legacy_hint_slices_arm64 = frozenset(
            int(x) for x in entry.get("legacy_hint_slices_arm64", [])
        )
        for s_idx in legacy_hint_slices_arm64:
            if s_idx < 0 or s_idx >= n_segs:
                raise ValueError(
                    f"{tid}: legacy_hint_slices_arm64 index {s_idx} out of range 0..{n_segs - 1}"
                )

        raw_seg_batches = entry.get("seg_batches")
        seg_group_size = int(entry.get("seg_group_size", 1))
        if seg_group_size <= 0:
            raise ValueError(f"{tid}: seg_group_size must be > 0, got {seg_group_size}")
        if raw_seg_batches is not None:
            n_seg_batches = int(raw_seg_batches)
            if n_seg_batches <= 0:
                raise ValueError(f"{tid}: seg_batches must be > 0, got {n_seg_batches}")
            if seg_group_size > 1:
                raise ValueError(
                    f"{tid}: specify at most one of seg_batches or seg_group_size"
                )
        elif seg_group_size > 1:
            n_seg_batches = max(1, math.ceil(n_segs / seg_group_size))
        else:
            n_seg_batches = 0

        if n_seg_batches > 0:
            if resolved_dir_counts is None:
                try:
                    src_root = _find_src_root(manifest_path, repo_root, str(entry["src_mod"]))
                    fn_ws = resolve_module_fn_weights(
                        src_root, str(entry["src_mod"]), str(entry["src_mod_sym"])
                    )
                    if len(fn_ws) == fn_count:
                        resolved_dir_counts = [w for _, w in fn_ws]
                except (ValueError, OSError):
                    resolved_dir_counts = None
            if resolved_dir_counts is not None:
                seg_weights = [sum(resolved_dir_counts[a:b]) for a, b in slices]
                seg_batch_groups = partition_weighted_groups(seg_weights, n_seg_batches)
            else:
                seg_batch_groups = group_indices_even(n_segs, n_seg_batches)
        else:
            seg_batch_groups = ()

        inline_sk_into_meta = bool(entry.get("inline_sk_into_meta", False))
        if inline_sk_into_meta:
            sk_files = 0
        if prefix_spec is not None and (inline_sk_into_meta or seg_batch_groups):
            raise ValueError(
                f"{tid}: prefix reuse is not compatible with inline_sk_into_meta or seg_batches"
            )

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
                hints_mode=hints_mode,
                legacy_hint_slices_arm64=legacy_hint_slices_arm64,
                seg_batch_groups=seg_batch_groups,
                inline_sk_into_meta=inline_sk_into_meta,
                x64_sort_files=x64_sort_files,
                prefix=prefix_spec,
            )
        )
    return threshold, tuple(targets)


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
    pfx = t.prefix
    n_tail_shards = len(t.image_groups)
    n_pfx_shards = pfx.image_shards if pfx else 0
    n_shards = n_pfx_shards + n_tail_shards
    sk_groups = (
        ()
        if t.inline_sk_into_meta
        else tuple(
            tuple(n_pfx_shards + j for j in grp)
            for grp in group_indices_even(n_tail_shards, t.sk_files)
        )
    )
    enc_groups = group_indices_even(n_shards, t.enc_files)
    chk_groups = group_indices_even(n_shards, t.chk_files)
    enc_file_of_shard = {j: fi for fi, grp in enumerate(enc_groups) for j in grp}

    for arch_key in arches:
        arch = ARCH_CONFIGS[arch_key]
        base_mod = t.native_ns(arch)

        bounds_txt = (
            _pfx.render_prefix_bounds(_render, t, arch, manifest_label)
            if pfx
            else render_bounds(t, arch, manifest_label)
        )
        files.append((ns_to_rel_path(f"{base_mod}.Bounds"), bounds_txt))

        if t.seg_batch_groups:
            for bi, seg_idxs in enumerate(t.seg_batch_groups):
                seg_mod = f"{base_mod}.SBatch{bi:02d}"
                files.append(
                    (
                        ns_to_rel_path(seg_mod),
                        render_seg_batch(
                            t, arch, bi, seg_idxs, flat_mod_of_slice, manifest_label
                        ),
                    )
                )
        else:
            for si in range(len(t.slices)):
                seg_mod = f"{base_mod}.Seg{si:02d}"
                files.append(
                    (
                        ns_to_rel_path(seg_mod),
                        render_seg(t, arch, si, flat_mod_of_slice[si], manifest_label),
                    )
                )

        cert_txt = (
            _pfx.render_prefix_cert(_render, t, arch, manifest_label)
            if pfx
            else render_cert(t, arch, manifest_label)
        )
        files.append((ns_to_rel_path(f"{base_mod}.Cert"), cert_txt))

        if t.multi_file_image:
            if not t.inline_sk_into_meta:
                for fi, grp in enumerate(sk_groups):
                    files.append(
                        (
                            ns_to_rel_path(f"{base_mod}.Sk{fi}"),
                            render_sk_shard(t, arch, fi, len(sk_groups), grp, manifest_label),
                        )
                    )
            meta_txt = (
                _pfx.render_prefix_meta(_render, t, arch, len(sk_groups), manifest_label)
                if pfx
                else render_meta(t, arch, len(sk_groups), n_shards, manifest_label)
            )
            files.append((ns_to_rel_path(f"{base_mod}.Meta"), meta_txt))
            if arch.key == "amd64" and t.x64_sort_shards > 0:
                sort_groups = group_indices_even(t.x64_sort_shards, t.x64_sort_files)
                for fi, grp in enumerate(sort_groups):
                    files.append(
                        (
                            ns_to_rel_path(f"{base_mod}.Sort{fi}"),
                            render_x64_sort_shard(
                                t, fi, len(sort_groups), grp, t.x64_sort_shards, manifest_label
                            ),
                        )
                    )
            for fi, grp in enumerate(enc_groups):
                enc_txt = (
                    _pfx.render_prefix_enc_shard(
                        _render, t, arch, fi, len(enc_groups), grp, manifest_label
                    )
                    if pfx
                    else render_enc_shard(t, arch, fi, len(enc_groups), grp, manifest_label)
                )
                files.append((ns_to_rel_path(f"{base_mod}.Enc{fi}"), enc_txt))
            files.append(
                (
                    ns_to_rel_path(f"{base_mod}.Lit"),
                    render_lit(t, arch, len(enc_groups), n_shards, manifest_label),
                )
            )
            for fi, grp in enumerate(chk_groups):
                chk_txt = (
                    _pfx.render_prefix_chk_shard(
                        _render, t, arch, fi, len(chk_groups), grp, enc_file_of_shard, manifest_label
                    )
                    if pfx
                    else render_chk_shard(
                        t, arch, fi, len(chk_groups), grp, enc_file_of_shard, manifest_label
                    )
                )
                files.append((ns_to_rel_path(f"{base_mod}.Chk{fi}"), chk_txt))
            top_txt = (
                _pfx.render_prefix_native_top_sharded(
                    _render, t, arch, len(sk_groups), len(chk_groups), manifest_label
                )
                if pfx
                else render_native_top_sharded(
                    t, arch, len(sk_groups), len(chk_groups), n_shards, manifest_label
                )
            )
            files.append((ns_to_rel_path(base_mod), top_txt))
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
