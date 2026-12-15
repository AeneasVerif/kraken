#!/usr/bin/env python3
"""Deterministic generator for subsystem-aligned declarative `Build/` certificates (`P1-6`).

Emits stable, position-free Lean modules mirroring a callee-first subsystem DAG (such as the
41 subsystems of `LeanQbe/T/Examples/Kissat/Src/Full.lean` or a custom JSON `--manifest`):

  1. `<Base>/Inl/<S>.lean`              - single `inline_seg!` call per subsystem
  2. `<Base>/Inl/Full.lean`             - O(#segs) `InlSeg.module_inlinePlan_fns_of_segs`
  3. `<Base>/{Amd64,Arm64}/<S>.lean`         - single `seg_cert!` call reading oracle `hints` & `ext`
  4. `<Base>/{Amd64,Arm64}/<S>/<Fn|FnG*>.lean` - `fn_cert!` leaves (single or `FnG*` batched)
  5. `<Base>/{Amd64,Arm64}/Full.lean`        - `LinkedCert.ofSegs` (or `ofCheckedSegGroups`) master

Repository invariants enforced on every emitted `.lean` file:
  - `module` header & `set_option autoImplicit false`
  - `<= 1500` LOC, `<= 100` cols, `0` `import all`, `0` `meta import ...Spill`
  - `0` positional `drop`/`take` slices below the master
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)
import gen_build_twins  # noqa: E402

MAX_LINE_LEN = 100
MAX_FILE_LINES = 1500
DEFAULT_HEAVY_THRESHOLD = 1000
DEFAULT_KISSAT_BASE_NS = "LeanQbe.T.Examples.Kissat.Build"
DEFAULT_KISSAT_TAIL_SEGS: tuple[str, ...] = (
    "Congruence",
    "Sweep",
    "Vivify",
    "Kitten",
    "Forward",
    "Definition",
)
LEGACY_KISSAT_MAX_SEG_NODES = 2300
DEFAULT_KISSAT_SPLIT_SEGS: tuple[str, ...] = ()
# Calibrated against live `module_times.tsv` (~140-293 s/kN) so every residual
# multi-function Kissat `seg_cert!` stays <= ~120s.
DEFAULT_KISSAT_MAX_SEG_NODES = 650
DEFAULT_MAX_BOUND = 2048
DEFAULT_MAX_DIRS = 600
DEFAULT_FN_BATCH_MAX_FNS = 10
DEFAULT_FN_BATCH_MAX_NODES = 2500
_ORACLE_HINT_CHARS_PER_NODE = 7
_ORACLE_HINT_BLOCK_RE = re.compile(
    r"@\[expose\]\s+def\s+hint_([A-Za-z0-9_]+)\s*:.*?(?=@\[expose\]\s+def\s+ext_)", re.S
)
_ORACLE_HINT_DEF_RE = re.compile(r"@\[expose\]\s+def\s+hint_([A-Za-z0-9_]+)\s*:")
_BUILD_EXCLUDE_RE = re.compile(r"\(exclude\s*:=\s*\[(.*?)\]\)", re.S)
_H1_FORBIDDEN_RE = re.compile(
    r"\bimport\s+LeanQbe\.T\.(?:Spill|Live|LiveW62|MainHints|MainSplice)\b"
)


@dataclass(frozen=True)
class ArchInfo:
    """Architecture constants for declarative `seg_cert!` / `fn_cert!` / `Full.lean` emission."""

    key: str
    dir_name: str
    ns_prefix: str
    isa_title: str
    isa_mod: str
    targ_mod: str
    lemmas_mod: str
    targ: str
    layout: str
    lt: str
    cl: str


ARCH_INFOS: dict[str, ArchInfo] = {
    "amd64": ArchInfo(
        key="amd64",
        dir_name="Amd64",
        ns_prefix="LeanQbe.T.Amd64",
        isa_title="SysV x64",
        isa_mod="LeanQbe.T.Amd64.Isa",
        targ_mod="LeanQbe.T.Amd64.Targ",
        lemmas_mod="LeanQbe.T.Amd64.TargLemmas",
        targ="x64Target",
        layout="x64Layout",
        lt="x64LegalTarget",
        cl="x64LabelClean",
    ),
    "arm64": ArchInfo(
        key="arm64",
        dir_name="Arm64",
        ns_prefix="LeanQbe.T.Arm64",
        isa_title="AAPCS64 Arm64",
        isa_mod="LeanQbe.T.Arm64.Isa",
        targ_mod="LeanQbe.T.Arm64.Targ",
        lemmas_mod="LeanQbe.T.Arm64.TargLemmas",
        targ="armTarget",
        layout="armLayout",
        lt="armLegalTarget",
        cl="armLabelClean",
    ),
}


@dataclass(frozen=True)
class HeavyFnBatch:
    """One deterministic batch of isolated heavy functions (`<FnId>` or `FnG{k}`)."""

    mod_id: str
    fns: tuple[str, ...]
    is_grouped: bool = True


@dataclass(frozen=True)
class SegSpec:
    """Metadata for one callee-first subsystem segment."""

    name: str
    src_mod: str
    src_fns: str
    fns: tuple[str, ...]
    deps: tuple[str, ...] = ()
    exports: tuple[str, ...] = ()
    heavy_fns: tuple[str, ...] = ()
    heavy_batches: tuple[HeavyFnBatch, ...] = ()


@dataclass(frozen=True)
class BuildManifest:
    """Resolved subsystem DAG manifest for declarative `Build/` generation."""

    base_ns: str
    src_full_mod: str
    src_full_mod_sym: str
    segs: tuple[SegSpec, ...]
    max_bound: int = DEFAULT_MAX_BOUND
    max_dirs: int = DEFAULT_MAX_DIRS
    chunk_size: int = 1
    tree_groups: int = 0
    heavy_threshold: int = DEFAULT_HEAVY_THRESHOLD
    max_seg_nodes: int = 0
    seg_target_nodes: int = 0
    split_segs: tuple[str, ...] = ()
    fn_batch_max_fns: int = DEFAULT_FN_BATCH_MAX_FNS
    fn_batch_max_nodes: int = DEFAULT_FN_BATCH_MAX_NODES


SRC_FULL_APPEND_RE = re.compile(r"\b([A-Z][A-Za-z0-9_]*)\.fns\b")


def parse_src_full_subsystems(src_full_path: Path) -> list[str]:
    """Extract the ordered topological subsystem names from `Src/Full.lean`."""
    text = src_full_path.read_text(encoding="utf-8")
    m = re.search(r"def\s+kissatFns\s*:\s*List\s+Fn\s*:=(.*?)def\s+kissatModule", text, re.S)
    if not m:
        raise ValueError(f"could not locate `def kissatFns` block in {src_full_path}")
    names = SRC_FULL_APPEND_RE.findall(m.group(1))
    if not names:
        raise ValueError(f"no `<Subsystem>.fns` entries found in {src_full_path}")
    return names


def to_lean_ident(fn_name: str) -> str:
    """Convert a C/QBE symbol name into a valid PascalCase Lean module suffix."""
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", fn_name) if p]
    if not parts:
        raise ValueError(f"cannot derive Lean module name from empty fn '{fn_name}'")
    out = "".join(p[0].upper() + p[1:] for p in parts)
    if not out[0].isalpha():
        out = "Fn" + out
    return out


def ns_to_rel_path(mod_ns: str) -> str:
    """Map a Lean module namespace (`A.B.C`) to its repo-relative path (`A/B/C.lean`)."""
    return gen_build_twins._ns_to_rel_path(mod_ns)


def wrap_line(prefix: str, items: list[str], indent: str = "  ", sep: str = " ") -> list[str]:
    """Wrap `prefix + sep.join(items)` cleanly within `MAX_LINE_LEN`."""
    return [prefix] if not items else gen_build_twins._wrap_line(prefix, items, indent, sep)


def load_profile_sizes(profile_path: Path) -> dict[str, int]:
    """Load per-function IR node counts or measured RAM metric from a JSON profile."""
    raw = json.loads(profile_path.read_text(encoding="utf-8"))
    out: dict[str, int] = {}
    if isinstance(raw, list):
        for row in raw:
            if isinstance(row, dict) and "name" in row:
                sz = int(
                    row.get(
                        "flat_size",
                        row.get("mid_tflat_size", row.get("ir_size", row.get("size", 0))),
                    )
                )
                out[str(row["name"])] = sz
    elif isinstance(raw, dict):
        for k, v in raw.items():
            if isinstance(v, (int, float)):
                out[str(k)] = int(v)
            elif isinstance(v, dict):
                out[str(k)] = int(
                    v.get("flat_size", v.get("mid_tflat_size", v.get("size", 0)))
                )
    else:
        raise ValueError(f"unsupported profile JSON format in {profile_path}")
    return out


def parse_split_segs(raw_values: list[str] | None) -> tuple[str, ...] | None:
    """Parse comma-separated `--split-segs` tokens (`None` if unset, `()` for `all`)."""
    if not raw_values:
        return None
    out: list[str] = []
    for raw in raw_values:
        for tok in raw.split(","):
            nm = tok.strip()
            if not nm:
                continue
            if nm.lower() in ("all", "*"):
                return ()
            if nm not in out:
                out.append(nm)
    return tuple(out) if out else None


def parse_seg_heavy_thresholds(raw_items: list[str] | None) -> dict[str, int]:
    """Parse repeatable `--seg-heavy-threshold SUB=N` overrides."""
    out: dict[str, int] = {}
    if not raw_items:
        return out
    for raw in raw_items:
        if "=" not in raw:
            raise ValueError(f"invalid --seg-heavy-threshold '{raw}' (expected SUB=N)")
        sub, val_s = raw.split("=", 1)
        sub = sub.strip()
        if not sub:
            raise ValueError(f"empty subsystem in --seg-heavy-threshold '{raw}'")
        try:
            thr = int(val_s.strip())
        except ValueError as err:
            raise ValueError(f"invalid threshold in --seg-heavy-threshold '{raw}'") from err
        if thr <= 0:
            raise ValueError(f"--seg-heavy-threshold for '{sub}' must be > 0, got {thr}")
        out[sub] = thr
    return out


def _resolve_split_budget(
    *,
    base_ns: str,
    has_profile: bool,
    seg_names: set[str],
    max_seg_nodes: int | None,
    seg_target_nodes: int,
    split_segs: tuple[str, ...] | None,
    legacy_tail_only: bool = False,
    seg_thr_map: dict[str, int],
) -> tuple[int, int, tuple[str, ...]]:
    """Validate overrides and resolve `(max_seg_nodes, seg_target_nodes, active_split_segs)`."""
    if seg_target_nodes < 0:
        raise ValueError(f"--seg-target-nodes must be >= 0, got {seg_target_nodes}")
    unknown_thr = [s for s in seg_thr_map if s not in seg_names]
    if unknown_thr:
        raise ValueError(
            f"--seg-heavy-threshold references unknown segment(s): {', '.join(unknown_thr)}"
        )
    if legacy_tail_only and split_segs is not None:
        raise ValueError("--legacy-tail-only cannot be combined with --split-segs")
    if split_segs:
        unknown = [s for s in split_segs if s not in seg_names]
        if unknown:
            raise ValueError(f"--split-segs references unknown segment(s): {', '.join(unknown)}")

    default_split = DEFAULT_KISSAT_TAIL_SEGS if legacy_tail_only else DEFAULT_KISSAT_SPLIT_SEGS
    active_split = default_split if split_segs is None else split_segs

    if max_seg_nodes is not None:
        if max_seg_nodes < 0:
            raise ValueError(f"--max-seg-nodes must be >= 0, got {max_seg_nodes}")
        eff_max = max_seg_nodes
    elif has_profile and base_ns == DEFAULT_KISSAT_BASE_NS:
        eff_max = LEGACY_KISSAT_MAX_SEG_NODES if legacy_tail_only else DEFAULT_KISSAT_MAX_SEG_NODES
    else:
        eff_max = 0

    eff_target = seg_target_nodes if 0 < seg_target_nodes < eff_max else eff_max
    return eff_max, eff_target, active_split


def select_heavy_fns(
    seg_name: str,
    fns: tuple[str, ...],
    explicit_heavy: list[str],
    prof: dict[str, int],
    *,
    heavy_threshold: int,
    max_seg_nodes: int = 0,
    seg_target_nodes: int = 0,
    split_segs: tuple[str, ...] = (),
    seg_heavy_thresholds: dict[str, int] | None = None,
) -> tuple[str, ...]:
    """Select heavy functions for `fn_cert!` isolation in topological `fns` order.

    Applies per-fn threshold (`seg_heavy_thresholds.get(seg_name, heavy_threshold)`) first, then
    if `max_seg_nodes > 0` (and `seg_name` is in `split_segs`, or `split_segs` is empty), pulls
    the heaviest remaining functions while the remaining `seg_cert!` node sum exceeds
    `max_seg_nodes` (targeting `seg_target_nodes`), always retaining at least 1 non-heavy fn.
    """
    eff_thr = (seg_heavy_thresholds or {}).get(seg_name, heavy_threshold)
    heavy_set: set[str] = set(explicit_heavy)
    for fn in fns:
        if fn not in heavy_set and prof.get(fn, 0) >= eff_thr:
            heavy_set.add(fn)

    if max_seg_nodes > 0 and (not split_segs or seg_name in split_segs):
        rem = [(prof.get(fn, 0), idx, fn) for idx, fn in enumerate(fns) if fn not in heavy_set]
        rem_total = sum(sz for sz, _, _ in rem)
        if rem_total > max_seg_nodes:
            target = seg_target_nodes if 0 < seg_target_nodes < max_seg_nodes else max_seg_nodes
            rem_count = len(rem)
            for sz, _, fn in sorted(rem, key=lambda row: (-row[0], row[1])):
                if rem_total <= target or rem_count <= 1 or sz <= 0:
                    break
                heavy_set.add(fn)
                rem_total -= sz
                rem_count -= 1

    extra = [fn for fn in fns if fn not in explicit_heavy and fn in heavy_set]
    return tuple(explicit_heavy + extra)


def estimate_oracle_hint_nodes(root: Path, base_ns: str, seg_name: str) -> dict[str, int]:
    """Estimate per-fn IR node weights from dual-arch `Oracle/{Amd64,Arm64}/<S>.lean` hints."""
    out: dict[str, int] = {}
    for arch_dir in ("Amd64", "Arm64"):
        oracle_p = root / ns_to_rel_path(f"{base_ns}.Oracle.{arch_dir}.{seg_name}")
        if not oracle_p.is_file():
            continue
        txt = oracle_p.read_text(encoding="utf-8")
        for m in _ORACLE_HINT_BLOCK_RE.finditer(txt):
            fn = m.group(1)
            chars = sum(len(s) for s in re.findall(r'"([^"]*)"', m.group(0)))
            est = max(1, chars // _ORACLE_HINT_CHARS_PER_NODE)
            if est > out.get(fn, 0):
                out[fn] = est
    return out


def pack_heavy_fn_batches(
    heavy_fns: tuple[str, ...],
    weights: dict[str, int],
    *,
    max_fns: int = DEFAULT_FN_BATCH_MAX_FNS,
    max_nodes: int = DEFAULT_FN_BATCH_MAX_NODES,
) -> tuple[HeavyFnBatch, ...]:
    """Deterministically pack `heavy_fns` into node-weight-balanced `FnG0`, `FnG1`, ... batches.

    Preserves topological function order within and across batches. Single-fn subsystems or
    `max_fns <= 1` stay as name-keyed `<FnId>.lean` leaves (`is_grouped=False`).
    """
    if not heavy_fns:
        return ()
    if max_fns <= 1 or len(heavy_fns) <= 1:
        return tuple(HeavyFnBatch(to_lean_ident(fn), (fn,), is_grouped=False) for fn in heavy_fns)

    fn_weights = [max(1, int(weights.get(fn, 1))) for fn in heavy_fns]
    # Compute minimum batch count k via greedy contiguous scan.
    k = 1
    cur_cnt = 0
    cur_w = 0
    for w in fn_weights:
        if cur_cnt > 0 and (cur_cnt >= max_fns or (max_nodes > 0 and cur_w + w > max_nodes)):
            k += 1
            cur_cnt = 1
            cur_w = w
        else:
            cur_cnt += 1
            cur_w += w

    if k == 1:
        return (HeavyFnBatch("FnG0", heavy_fns, is_grouped=True),)

    # Contiguous DP partitioning heavy_fns into k batches of size 1..max_fns minimizing max weight.
    n = len(heavy_fns)
    inf = 10**18
    dp = [[inf] * (k + 1) for _ in range(n + 1)]
    parent = [[-1] * (k + 1) for _ in range(n + 1)]
    dp[0][0] = 0
    pref = [0]
    for w in fn_weights:
        pref.append(pref[-1] + w)
    for b in range(1, k + 1):
        for i in range(b, n + 1):
            lo = max(b - 1, i - max_fns)
            for j in range(lo, i):
                if dp[j][b - 1] == inf:
                    continue
                cand = max(dp[j][b - 1], pref[i] - pref[j])
                if cand < dp[i][b]:
                    dp[i][b] = cand
                    parent[i][b] = j

    slices: list[tuple[str, ...]] = []
    cur_i = n
    for b in range(k, 0, -1):
        j = parent[cur_i][b]
        slices.append(heavy_fns[j:cur_i])
        cur_i = j
    slices.reverse()
    grouped_idx = 0
    out: list[HeavyFnBatch] = []
    for grp in slices:
        if len(grp) == 1:
            out.append(HeavyFnBatch(to_lean_ident(grp[0]), grp, is_grouped=False))
        else:
            out.append(HeavyFnBatch(f"FnG{grouped_idx}", grp, is_grouped=True))
            grouped_idx += 1
    return tuple(out)


def seg_heavy_batches(seg: SegSpec) -> tuple[HeavyFnBatch, ...]:
    """Return resolved `HeavyFnBatch` sequence for `seg` (falling back to single-fn leaves)."""
    if seg.heavy_batches:
        return seg.heavy_batches
    return tuple(HeavyFnBatch(to_lean_ident(fn), (fn,), is_grouped=False) for fn in seg.heavy_fns)


def load_manifest(
    root: Path,
    manifest_path: Path | None,
    *,
    base_ns: str,
    src_full_mod: str,
    src_full_mod_sym: str,
    heavy_threshold: int,
    profile_path: Path | None,
    max_bound: int,
    max_dirs: int,
    chunk_size: int,
    tree_groups: int,
    max_seg_nodes: int | None = None,
    seg_target_nodes: int = 0,
    split_segs: tuple[str, ...] | None = None,
    legacy_tail_only: bool = False,
    seg_heavy_thresholds: dict[str, int] | None = None,
    fn_batch_max_fns: int = DEFAULT_FN_BATCH_MAX_FNS,
    fn_batch_max_nodes: int = DEFAULT_FN_BATCH_MAX_NODES,
    from_existing_build: bool = False,
) -> BuildManifest:
    """Build a validated `BuildManifest` from `--manifest` JSON or `Src/Full.lean`."""
    if tree_groups < 0:
        raise ValueError(f"--tree-groups must be >= 0, got {tree_groups}")
    if chunk_size < 1:
        raise ValueError(f"--chunk-size must be >= 1, got {chunk_size}")
    if fn_batch_max_fns < 1:
        raise ValueError(f"--fn-batch-max-fns must be >= 1, got {fn_batch_max_fns}")
    if fn_batch_max_nodes < 0:
        raise ValueError(f"--fn-batch-max-nodes must be >= 0, got {fn_batch_max_nodes}")
    prof = load_profile_sizes(profile_path) if profile_path else {}
    seg_thr_map = dict(seg_heavy_thresholds or {})

    if manifest_path is not None:
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
        m_base_ns = str(raw.get("base_ns", base_ns))
        m_src_full = str(raw.get("src_full_mod", src_full_mod))
        m_src_sym = str(raw.get("src_full_mod_sym", src_full_mod_sym))
        raw_segs = raw.get("segs", [])
        if not isinstance(raw_segs, list) or not raw_segs:
            raise ValueError(f"manifest {manifest_path} must contain a non-empty `segs` list")
        seg_name_set = {str(e["name"]) for e in raw_segs}
        eff_max_seg, eff_target, eff_split = _resolve_split_budget(
            base_ns=m_base_ns,
            has_profile=bool(prof),
            seg_names=seg_name_set,
            max_seg_nodes=max_seg_nodes,
            seg_target_nodes=seg_target_nodes,
            split_segs=split_segs,
            legacy_tail_only=legacy_tail_only,
            seg_thr_map=seg_thr_map,
        )
        seen_names: list[str] = []
        segs: list[SegSpec] = []
        for entry in raw_segs:
            nm = str(entry["name"])
            if nm in seen_names:
                raise ValueError(f"duplicate segment '{nm}' in manifest")
            deps = tuple(str(d) for d in entry.get("deps", []))
            for d in deps:
                if d not in seen_names:
                    raise ValueError(
                        f"segment '{nm}' depends on '{d}' which does not precede it (DAG violation)"
                    )
            fns = tuple(str(f) for f in entry.get("fns", []))
            exports = tuple(str(e) for e in entry.get("exports", []))
            for e in exports:
                if fns and e not in fns:
                    raise ValueError(f"segment '{nm}' exports unknown fn '{e}'")
            explicit_heavy = [str(h) for h in entry.get("heavy_fns", [])]
            heavy = select_heavy_fns(
                nm,
                fns,
                explicit_heavy,
                prof,
                heavy_threshold=heavy_threshold,
                max_seg_nodes=eff_max_seg,
                seg_target_nodes=eff_target,
                split_segs=eff_split,
                seg_heavy_thresholds=seg_thr_map,
            )
            batch_weights = dict(prof)
            if heavy and any(fn not in batch_weights for fn in heavy):
                est = estimate_oracle_hint_nodes(root, m_base_ns, nm)
                for fn in heavy:
                    if fn not in batch_weights and fn in est:
                        batch_weights[fn] = est[fn]
            batches = pack_heavy_fn_batches(
                heavy,
                batch_weights,
                max_fns=fn_batch_max_fns,
                max_nodes=fn_batch_max_nodes,
            )
            segs.append(
                SegSpec(
                    name=nm,
                    src_mod=str(entry["src_mod"]),
                    src_fns=str(entry.get("src_fns", "fns")),
                    fns=fns,
                    deps=deps,
                    exports=exports,
                    heavy_fns=heavy,
                    heavy_batches=batches,
                )
            )
            seen_names.append(nm)
    else:
        src_full_file = root / ns_to_rel_path(src_full_mod)
        sub_names = parse_src_full_subsystems(src_full_file)
        m_base_ns, m_src_full, m_src_sym = base_ns, src_full_mod, src_full_mod_sym
        eff_max_seg, eff_target, eff_split = _resolve_split_budget(
            base_ns=base_ns,
            has_profile=bool(prof),
            seg_names=set(sub_names),
            max_seg_nodes=max_seg_nodes,
            seg_target_nodes=seg_target_nodes,
            split_segs=split_segs,
            legacy_tail_only=legacy_tail_only,
            seg_thr_map=seg_thr_map,
        )
        src_pkg = src_full_mod.rsplit(".", 1)[0]
        if from_existing_build:
            segs = []
            for nm in sub_names:
                oracle_p = root / ns_to_rel_path(f"{base_ns}.Oracle.Amd64.{nm}")
                if not oracle_p.is_file():
                    raise ValueError(f"missing oracle file for --from-existing-build: {oracle_p}")
                fns = tuple(_ORACLE_HINT_DEF_RE.findall(oracle_p.read_text(encoding="utf-8")))
                build_p = root / ns_to_rel_path(f"{base_ns}.Amd64.{nm}")
                if not build_p.is_file():
                    raise ValueError(f"missing build seg for --from-existing-build: {build_p}")
                m_excl = _BUILD_EXCLUDE_RE.search(build_p.read_text(encoding="utf-8"))
                heavy = tuple(re.findall(r'"([^"]+)"', m_excl.group(1))) if m_excl else ()
                batch_weights = dict(prof)
                if heavy and any(fn not in batch_weights for fn in heavy):
                    est = estimate_oracle_hint_nodes(root, base_ns, nm)
                    for fn in heavy:
                        if fn not in batch_weights and fn in est:
                            batch_weights[fn] = est[fn]
                batches = pack_heavy_fn_batches(
                    heavy,
                    batch_weights,
                    max_fns=fn_batch_max_fns,
                    max_nodes=fn_batch_max_nodes,
                )
                segs.append(
                    SegSpec(
                        name=nm,
                        src_mod=f"{src_pkg}.{nm}",
                        src_fns="fns",
                        fns=fns,
                        heavy_fns=heavy,
                        heavy_batches=batches,
                    )
                )
        else:
            segs = [
                SegSpec(name=nm, src_mod=f"{src_pkg}.{nm}", src_fns="fns", fns=())
                for nm in sub_names
            ]
    return BuildManifest(
        base_ns=m_base_ns,
        src_full_mod=m_src_full,
        src_full_mod_sym=m_src_sym,
        segs=tuple(segs),
        max_bound=max_bound,
        max_dirs=max_dirs,
        chunk_size=chunk_size,
        tree_groups=tree_groups,
        heavy_threshold=heavy_threshold,
        max_seg_nodes=eff_max_seg,
        seg_target_nodes=eff_target,
        split_segs=eff_split,
        fn_batch_max_fns=fn_batch_max_fns,
        fn_batch_max_nodes=fn_batch_max_nodes,
    )


def _format_kv_list(key: str, elems: list[str], sep: str, open_ch: str, close_ch: str) -> list[str]:
    """Format `(<key> := <open><elems joined by sep><close>)` wrapped within `MAX_LINE_LEN`."""
    one = f"({key} := {open_ch}{sep.join(elems)}{close_ch})"
    if len(one) + 2 <= MAX_LINE_LEN:
        return [f"  {one}"]
    out = [f"  ({key} := {open_ch}".rstrip()]
    for idx, el in enumerate(elems):
        if sep == ", ":
            tail = "," if idx + 1 < len(elems) else f"{close_ch})"
            out.append(f"    {el}{tail}")
        else:
            pfx = "    " if idx == 0 else f"    {sep.strip()} "
            tail = f"{close_ch})" if idx + 1 == len(elems) else ""
            out.append(f"{pfx}{el}{tail}")
    return out


def render_inl_seg(mf: BuildManifest, seg: SegSpec) -> str:
    """Render declarative `<Base>/Inl/<S>.lean` calling `inline_seg!`."""
    ns = f"{mf.base_ns}.Inl.{seg.name}"
    oracle_mod = f"{mf.base_ns}.Oracle.{seg.name}"
    exp_mod = f"{mf.base_ns}.Inl.{seg.name}.Exports"

    pub_imports = [
        "public import LeanQbe.T.InlinePlanSeg",
        f"public import {seg.src_mod}",
        f"public import {oracle_mod}",
    ]
    for dep in seg.deps:
        pub_imports.append(f"public import {mf.base_ns}.Inl.{dep}.Exports")
    if seg.exports:
        pub_imports.append(f"public import {exp_mod}")

    meta_imports = [
        "import LeanQbe.T.MainCertSegElab",
        "meta import Lean",
        f"meta import {seg.src_mod}",
        f"meta import {oracle_mod}",
    ]
    for dep in seg.deps:
        meta_imports.append(f"meta import {mf.base_ns}.Inl.{dep}.Exports")

    cmd_lines = wrap_line(
        "inline_seg! inl ",
        [f"{seg.src_mod}.{seg.src_fns}", f"(plan := {oracle_mod}.plan)"],
        indent="  ",
    )
    if seg.deps:
        dep_elems = [f"{mf.base_ns}.Inl.{d}.Exports.fns" for d in seg.deps]
        cmd_lines.extend(_format_kv_list("deps", dep_elems, " ++ ", "", ""))
    if seg.exports:
        cmd_lines.append(f"  (exports := {exp_mod}.fns)")

    lines = [
        "module",
        "",
        *pub_imports,
        *meta_imports,
        "",
        "/-!",
        f"# Plan-Inlined Subsystem `{seg.name}`",
        "",
        "Declarative subsystem inlining leaf (`inline_seg!`). Imports only `Src` + local `Oracle`",
        "+ dependency `Exports` leaves.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "public section",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T",
        "open scoped LeanQbe.T",
        "",
        *cmd_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def _render_dep_sub_lines(
    mf: BuildManifest,
    prev_segs: list[SegSpec],
    dep_name: str,
    indent: str,
    *,
    suffix: str = "",
) -> list[str]:
    """Build wrapped `depL`/`depR` proof lines for `dep_name.Exports.fns` within 100 cols."""
    idx = next(i for i, s in enumerate(prev_segs) if s.name == dep_name)
    base = (
        f"{mf.base_ns}.Inl.{dep_name}.inl.exports_sub"
        if dep_name == "Full"
        else f"{dep_name}.inl.exports_sub"
    )
    lefts = len(prev_segs) - (idx + 1)
    tokens = ["depL <|" for _ in range(lefts)]
    tokens.extend(["depR", f"{base}{suffix}"])
    return wrap_line(indent, tokens, indent=indent)


def _render_deps_mem_lines(
    mf: BuildManifest,
    prev_segs: list[SegSpec],
    deps: tuple[str, ...],
    indent: str,
) -> list[str]:
    """Build left-associated `depE` proof lines for `∀ e ∈ seg.depsExports, e ∈ prevFns`."""
    if not deps:
        return [f"{indent}InlSeg.forall_mem_nil,"]
    if len(deps) == 1:
        return _render_dep_sub_lines(mf, prev_segs, deps[0], indent, suffix=",")

    # Lean `++` is left-associative: `d0 ++ d1 ++ ... ++ d_{k-1}` parses as
    # `((d0 ++ d1) ++ ...) ++ d_{k-1}`. With `depE h_right h_left`, peeling from the
    # right yields constant-indent `depE (d_{k-1}) <| ... <| depE (d1) <| d0`.
    out: list[str] = []
    rev_deps = list(reversed(deps))
    for i, dep_name in enumerate(rev_deps):
        is_last = i + 1 == len(rev_deps)
        if is_last:
            sub = _render_dep_sub_lines(mf, prev_segs, dep_name, indent, suffix=",")
            out.extend(sub)
        else:
            sub = _render_dep_sub_lines(mf, prev_segs, dep_name, f"{indent}  ", suffix=") <|")
            sub[0] = f"{indent}depE (" + sub[0].lstrip()
            if len(sub[0]) > MAX_LINE_LEN:
                sub = _render_dep_sub_lines(
                    mf, prev_segs, dep_name, f"{indent}  ", suffix=") <|"
                )
                out.append(f"{indent}depE (")
                out.extend(sub)
            else:
                out.extend(sub)
    return out


def render_inl_full(mf: BuildManifest) -> str:
    """Render `<Base>/Inl/Full.lean` joining all subsystem `InlSeg`s in `O(#segs)`."""
    ns = f"{mf.base_ns}.Inl.Full"
    pub_imports = [
        "public import LeanQbe.T.InlinePlanSeg",
        f"public import {mf.src_full_mod}",
    ]
    for seg in mf.segs:
        pub_imports.append(f"public import {mf.base_ns}.Oracle.{seg.name}")
        pub_imports.append(f"public import {mf.base_ns}.Inl.{seg.name}")

    plan_terms = [f"{mf.base_ns}.Oracle.{s.name}.plan" for s in mf.segs]
    seg_terms = [f"{mf.base_ns}.Inl.{s.name}.inl.seg" for s in mf.segs]
    src_mod_ref = f"{mf.src_full_mod}.{mf.src_full_mod_sym}"

    lines = [
        "module",
        "",
        *pub_imports,
        "",
        "/-!",
        f"# Whole-Module Plan-Inlined Assembly (`{len(mf.segs)}` Subsystems)",
        "",
        "Assembles `(srcMod.inlinePlan fullPlan).fns = InlSeg.allFns allSegs` in `O(#segs)`",
        "without unfolding any function bodies.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "public section",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T",
        "",
        "/-- Concatenated whole-module inline plan across all subsystems. -/",
        "@[expose] def fullPlan : InlPlan :=",
    ]
    for idx, pt in enumerate(plan_terms):
        pfx = "  " if idx == 0 else "  ++ "
        lines.append(f"{pfx}{pt}")
    lines.extend(
        [
            "",
            "/-- Ordered list of per-subsystem materialized `InlSeg` certificates. -/",
            "@[expose] noncomputable def allSegs : List InlSeg := [",
        ]
    )
    for idx, st in enumerate(seg_terms):
        comma = "," if idx + 1 < len(seg_terms) else ""
        lines.append(f"  {st}{comma}")
    lines.extend(
        [
            "]",
            "",
            "/-- Concatenated post-inline function list across all subsystems. -/",
            "@[expose] noncomputable def inlFns : List Fn := InlSeg.allFns allSegs",
            "",
            "private def catLAcc {α : Type _} (acc : List α) : List (List α) → List α",
            "  | [] => acc",
            "  | b :: rest => catLAcc (acc ++ b) rest",
            "",
            "private def catL {α : Type _} : List (List α) → List α",
            "  | [] => []",
            "  | a :: rest => catLAcc a rest",
            "",
            "private theorem catLAcc_eq {α : Type _} : ∀ (acc : List α) (xs : List (List α)),",
            "    catLAcc acc xs = acc ++ xs.foldr (· ++ ·) []",
            "  | acc, [] => (List.append_nil acc).symm",
            "  | acc, b :: rest => by",
            "    dsimp only [catLAcc, List.foldr_cons]",
            "    rw [catLAcc_eq (acc ++ b) rest, List.append_assoc]",
            "",
            "private theorem foldr_append_eq_allSrcFns :",
            "    ∀ (segs : List InlSeg),",
            "      (segs.map InlSeg.srcFns).foldr (· ++ ·) [] = InlSeg.allSrcFns segs",
            "  | [] => rfl",
            "  | s :: rest => congrArg (s.srcFns ++ ·) (foldr_append_eq_allSrcFns rest)",
            "",
            "private theorem catL_eq_allSrcFns :",
            "    ∀ (segs : List InlSeg), catL (segs.map InlSeg.srcFns) = InlSeg.allSrcFns segs",
            "  | [] => rfl",
            "  | s :: rest => by",
            "    show catLAcc s.srcFns (rest.map InlSeg.srcFns) = s.srcFns ++ InlSeg.allSrcFns rest",
            "    rw [catLAcc_eq, foldr_append_eq_allSrcFns]",
            "",
            "private theorem foldr_append_eq_flatMap {α β : Type _} (f : α → List β) :",
            "    ∀ (xs : List α), (xs.map f).foldr (· ++ ·) [] = xs.flatMap f",
            "  | [] => rfl",
            "  | x :: rest => congrArg (f x ++ ·) (foldr_append_eq_flatMap f rest)",
            "",
            "private theorem catL_eq_flatMap {α β : Type _} (f : α → List β) :",
            "    ∀ (xs : List α), catL (xs.map f) = xs.flatMap f",
            "  | [] => rfl",
            "  | x :: rest => by",
            "    show catLAcc (f x) (rest.map f) = f x ++ rest.flatMap f",
            "    rw [catLAcc_eq, foldr_append_eq_flatMap]",
            "",
            "private theorem allSrc_eq :",
            f"    {src_mod_ref}.fns =",
            "      InlSeg.allSrcFns allSegs :=",
            "  catL_eq_allSrcFns allSegs",
            "",
            "private theorem fullPlan_eq : fullPlan = allSegs.flatMap InlSeg.plan :=",
            "  catL_eq_flatMap InlSeg.plan allSegs",
            "",
            "private inductive StrTrie where",
            "  | empty : StrTrie",
            "  | node : Bool → List (UInt8 × StrTrie) → StrTrie",
            "",
            "private def findChild : List (UInt8 × StrTrie) → UInt8 → Option StrTrie",
            "  | [], _ => none",
            "  | (k, v) :: rest, c =>",
            "    if k.toBitVec.toNat == c.toBitVec.toNat then some v else findChild rest c",
            "",
            "private def updChild :",
            "    List (UInt8 × StrTrie) → UInt8 → (StrTrie → StrTrie) → List (UInt8 × StrTrie)",
            "  | [], c, f => [(c, f .empty)]",
            "  | (k, v) :: rest, c, f =>",
            "    if k.toBitVec.toNat == c.toBitVec.toNat then (k, f v) :: rest",
            "    else (k, v) :: updChild rest c f",
            "",
            "private def StrTrie.memBytes : StrTrie → List UInt8 → Bool",
            "  | .empty, _ => false",
            "  | .node p _, [] => p",
            "  | .node _ cs, c :: rest =>",
            "    match findChild cs c with | some t => t.memBytes rest | none => false",
            "",
            "private def StrTrie.insBytes : StrTrie → List UInt8 → StrTrie",
            "  | .empty, [] => .node true []",
            "  | .empty, c :: rest => .node false [(c, StrTrie.empty.insBytes rest)]",
            "  | .node _ cs, [] => .node true cs",
            "  | .node p cs, c :: rest => .node p (updChild cs c (fun t => t.insBytes rest))",
            "",
            "private def StrTrie.checkList (t : StrTrie) : List Sym → Option StrTrie",
            "  | [] => some t",
            "  | s :: rest =>",
            "    let bs := s.toByteArray.data.toList",
            "    if t.memBytes bs then none else (t.insBytes bs).checkList rest",
            "",
            "private def StrTrie.checkSegs (t : StrTrie) : List InlSeg → Option StrTrie",
            "  | [] => some t",
            "  | s :: rest =>",
            "    match t.checkList (s.srcFns.map Fn.name) with",
            "    | none => none",
            "    | some t' => t'.checkSegs rest",
            "",
            "private theorem u8_beq_eq {a b : UInt8}",
            "    (h : (a.toBitVec.toNat == b.toBitVec.toNat) = true) : a = b := by",
            "  have h1 : a.toBitVec = b.toBitVec := BitVec.eq_of_toNat_eq (beq_iff_eq.mp h)",
            "  exact UInt8.ofBitVec_toBitVec a ▸ UInt8.ofBitVec_toBitVec b ▸",
            "    congrArg UInt8.ofBitVec h1",
            "",
            "private theorem findChild_updChild_self (cs : List (UInt8 × StrTrie)) (c : UInt8)",
            "    (f : StrTrie → StrTrie) :",
            "    findChild (updChild cs c f) c = some (f ((findChild cs c).getD .empty)) := by",
            "  induction cs with",
            "  | nil => simp [updChild, findChild]",
            "  | cons kv rest ih =>",
            "    rcases kv with ⟨k, v⟩",
            "    dsimp only [updChild, findChild]",
            "    cases h : (k.toBitVec.toNat == c.toBitVec.toNat)",
            "    · simp only [Bool.false_eq_true, ↓reduceIte, findChild, h, ih]",
            "    · simp only [↓reduceIte, findChild, h, Option.getD_some]",
            "",
            "private theorem findChild_updChild_ne (cs : List (UInt8 × StrTrie)) {c q : UInt8}",
            "    (hne : c ≠ q) (f : StrTrie → StrTrie) :",
            "    findChild (updChild cs c f) q = findChild cs q := by",
            "  induction cs with",
            "  | nil =>",
            "    dsimp only [updChild, findChild]",
            "    have h : (c.toBitVec.toNat == q.toBitVec.toNat) = false := by",
            "      cases hb : (c.toBitVec.toNat == q.toBitVec.toNat)",
            "      · rfl",
            "      · exact False.elim (hne (u8_beq_eq hb))",
            "    simp only [h, Bool.false_eq_true, ↓reduceIte]",
            "  | cons kv rest ih =>",
            "    rcases kv with ⟨k, v⟩",
            "    dsimp only [updChild, findChild]",
            "    cases hc : (k.toBitVec.toNat == c.toBitVec.toNat)",
            "    · simp only [Bool.false_eq_true, ↓reduceIte, findChild]",
            "      cases hq : (k.toBitVec.toNat == q.toBitVec.toNat) <;>",
            "        simp only [Bool.false_eq_true, ↓reduceIte, ih]",
            "    · have hk : k = c := u8_beq_eq hc",
            "      subst hk",
            "      have hq : (k.toBitVec.toNat == q.toBitVec.toNat) = false := by",
            "        cases hb : (k.toBitVec.toNat == q.toBitVec.toNat)",
            "        · rfl",
            "        · exact False.elim (hne (u8_beq_eq hb))",
            "      simp only [↓reduceIte, findChild, hq, Bool.false_eq_true]",
            "",
            "private theorem StrTrie.memBytes_insBytes (t : StrTrie) (k q : List UInt8) :",
            "    (t.insBytes k).memBytes q = ((q == k) || t.memBytes q) := by",
            "  induction k generalizing t q with",
            "  | nil =>",
            "    cases t <;> cases q <;> simp [StrTrie.insBytes, StrTrie.memBytes, findChild]",
            "  | cons c rest ih =>",
            "    cases q with",
            "    | nil => cases t <;> simp [StrTrie.insBytes, StrTrie.memBytes]",
            "    | cons b qs =>",
            "      cases t with",
            "      | empty =>",
            "        dsimp only [StrTrie.insBytes, StrTrie.memBytes, findChild]",
            "        cases hcb : (c.toBitVec.toNat == b.toBitVec.toNat)",
            "        · have hne : (b == c) = false := by",
            "            cases hb : (b == c)",
            "            · rfl",
            "            · have heq : b = c := eq_of_beq hb; subst heq; simp at hcb",
            "          simp [hne]",
            "        · have heq : c = b := u8_beq_eq hcb; subst heq",
            "          simp [ih .empty qs, StrTrie.memBytes]",
            "      | node p cs =>",
            "        dsimp only [StrTrie.insBytes, StrTrie.memBytes]",
            "        by_cases hcb : c = b",
            "        · subst hcb",
            "          rw [findChild_updChild_self]",
            "          cases hf : findChild cs c with",
            "          | none => simp [ih .empty qs, StrTrie.memBytes]",
            "          | some sub => simp [ih sub qs]",
            "        · rw [findChild_updChild_ne cs hcb]",
            "          have hne : (b == c) = false := beq_false_of_ne (Ne.symm hcb)",
            "          simp [hne]",
            "",
            "private theorem StrTrie.checkList_ok :",
            "    ∀ {t t' : StrTrie} {xs : List Sym},",
            "      t.checkList xs = some t' →",
            "      xs.Nodup ∧",
            "      (∀ x ∈ xs, t.memBytes x.toByteArray.data.toList = false) ∧",
            "      (∀ q, t'.memBytes q = true ↔",
            "        (∃ x ∈ xs, x.toByteArray.data.toList = q) ∨ t.memBytes q = true)",
            "  | t, t', [], h => by",
            "    simp only [StrTrie.checkList, Option.some.injEq] at h; subst h",
            "    exact ⟨List.nodup_nil, (fun _ hm => nomatch hm), (fun q => by simp)⟩",
            "  | t, t', s :: rest, h => by",
            "    dsimp only [StrTrie.checkList] at h",
            "    cases hm : t.memBytes s.toByteArray.data.toList",
            "    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h",
            "      obtain ⟨hnd, hfresh, hmem⟩ := StrTrie.checkList_ok h",
            "      have hns : s ∉ rest := by",
            "        intro hsr; have hf := hfresh s hsr",
            "        rw [StrTrie.memBytes_insBytes] at hf; simp at hf",
            "      refine ⟨List.nodup_cons.mpr ⟨hns, hnd⟩, ?_, ?_⟩",
            "      · intro x hx",
            "        rcases List.mem_cons.mp hx with rfl | hxr",
            "        · exact hm",
            "        · have hf := hfresh x hxr",
            "          rw [StrTrie.memBytes_insBytes, Bool.or_eq_false_iff] at hf; exact hf.2",
            "      · intro q",
            "        rw [hmem q, StrTrie.memBytes_insBytes, Bool.or_eq_true, beq_iff_eq]",
            "        constructor",
            "        · rintro (⟨x, hxr, rfl⟩ | rfl | hq)",
            "          · exact Or.inl ⟨x, List.mem_cons_of_mem _ hxr, rfl⟩",
            "          · exact Or.inl ⟨s, List.mem_cons_self, rfl⟩",
            "          · exact Or.inr hq",
            "        · rintro (⟨x, hx, rfl⟩ | hq)",
            "          · rcases List.mem_cons.mp hx with rfl | hxr",
            "            · exact Or.inr (Or.inl rfl)",
            "            · exact Or.inl ⟨x, hxr, rfl⟩",
            "          · exact Or.inr (Or.inr hq)",
            "    · simp [hm] at h",
            "",
            "private theorem StrTrie.checkSegs_ok :",
            "    ∀ {segs : List InlSeg} {t t' : StrTrie},",
            "      t.checkSegs segs = some t' →",
            "      ((InlSeg.allSrcFns segs).map Fn.name).Nodup ∧",
            "      (∀ x ∈ (InlSeg.allSrcFns segs).map Fn.name,",
            "        t.memBytes x.toByteArray.data.toList = false)",
            "  | [], _, _, _ => ⟨List.nodup_nil, fun _ hm => nomatch hm⟩",
            "  | s :: rest, t, t', h => by",
            "    dsimp only [StrTrie.checkSegs] at h",
            "    cases hc : t.checkList (s.srcFns.map Fn.name) with",
            "    | none => simp [hc] at h",
            "    | some t1 =>",
            "      simp only [hc] at h",
            "      obtain ⟨hnd1, hfr1, hmem1⟩ := StrTrie.checkList_ok hc",
            "      obtain ⟨hnd2, hfr2⟩ := StrTrie.checkSegs_ok h",
            "      dsimp only [InlSeg.allSrcFns]; rw [List.map_append, List.nodup_append]",
            "      refine ⟨⟨hnd1, hnd2, ?_⟩, ?_⟩",
            "      · intro a ha b hb hab; subst hab",
            "        have hf := hfr2 a hb",
            "        have ht : t1.memBytes a.toByteArray.data.toList = true :=",
            "          (hmem1 _).mpr (Or.inl ⟨a, ha, rfl⟩)",
            "        rw [ht] at hf; cases hf",
            "      · intro x hx",
            "        rcases List.mem_append.mp hx with h1 | h2",
            "        · exact hfr1 x h1",
            "        · have hf := hfr2 x h2",
            "          cases ht : t.memBytes x.toByteArray.data.toList",
            "          · rfl",
            "          · have ht1 : t1.memBytes x.toByteArray.data.toList = true :=",
            "              (hmem1 _).mpr (Or.inr ht)",
            "            rw [ht1] at hf; cases hf",
            "",
            "private theorem StrTrie.nodup_of_isSome {segs : List InlSeg}",
            "    (h : (StrTrie.empty.checkSegs segs).isSome = true) :",
            "    ((InlSeg.allSrcFns segs).map Fn.name).Nodup := by",
            "  cases hc : StrTrie.empty.checkSegs segs with",
            "  | none => simp [hc] at h",
            "  | some t' => exact (StrTrie.checkSegs_ok hc).1",
            "",
            "private theorem allNames_nodup_prop :",
            "    ((InlSeg.allSrcFns allSegs).map Fn.name).Nodup :=",
            "  StrTrie.nodup_of_isSome (by decide)",
            "",
            "private theorem allNames_nodup :",
            "    listNodup ((InlSeg.allSrcFns allSegs).map Fn.name) = true :=",
            "  listNodup_iff.mpr allNames_nodup_prop",
            "",
            "private def segLocalOk (s : InlSeg) : Bool :=",
            "  let ns := s.srcFns.map Fn.name",
            "  let ds := s.depsExports.map Fn.name",
            "  s.plan.all (fun kv => ns.contains kv.1) &&",
            "  listNodup ds &&",
            "  (planTargetsFor s.plan s.srcFns).all (fun nm => ds.contains nm || ns.contains nm)",
            "",
            "private theorem allSrcFns_append :",
            "    ∀ (a b : List InlSeg),",
            "      InlSeg.allSrcFns (a ++ b) = InlSeg.allSrcFns a ++ InlSeg.allSrcFns b",
            "  | [], _ => rfl",
            "  | s :: rest, b => by",
            "    dsimp only [List.cons_append, InlSeg.allSrcFns]",
            "    rw [allSrcFns_append rest b, List.append_assoc]",
            "",
            "private theorem planFor_append_of_not_mem {a b : InlPlan} {nm : Sym}",
            "    (h : ∀ kv ∈ a, kv.1 ≠ nm) : planFor (a ++ b) nm = planFor b nm := by",
            "  induction a with",
            "  | nil => rfl",
            "  | cons kv rest ih =>",
            "    dsimp only [List.cons_append, planFor]",
            "    rw [beq_false_of_ne (h kv List.mem_cons_self)]",
            "    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)",
            "",
            "private theorem planFor_eq_nil_of_not_mem {a : InlPlan} {nm : Sym}",
            "    (h : ∀ kv ∈ a, kv.1 ≠ nm) : planFor a nm = [] := by",
            "  induction a with",
            "  | nil => rfl",
            "  | cons kv rest ih =>",
            "    dsimp only [planFor]",
            "    rw [beq_false_of_ne (h kv List.mem_cons_self)]",
            "    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)",
            "",
            "private theorem planFor_append_right_not_mem {a b : InlPlan} {nm : Sym}",
            "    (h : ∀ kv ∈ b, kv.1 ≠ nm) : planFor (a ++ b) nm = planFor a nm := by",
            "  induction a with",
            "  | nil => exact planFor_eq_nil_of_not_mem h",
            "  | cons kv rest ih =>",
            "    dsimp only [List.cons_append, planFor]",
            "    split",
            "    · rfl",
            "    · exact ih",
            "",
            "private theorem segLocal_keys {segs : List InlSeg}",
            "    (hloc : segs.all segLocalOk = true) :",
            "    ∀ kv ∈ segs.flatMap InlSeg.plan, kv.1 ∈ (InlSeg.allSrcFns segs).map Fn.name := by",
            "  induction segs with",
            "  | nil => intro _ hm; nomatch hm",
            "  | cons s rest ih =>",
            "    simp only [List.all_cons, Bool.and_eq_true] at hloc",
            "    obtain ⟨hs, hrest⟩ := hloc",
            "    dsimp only [segLocalOk] at hs; simp only [Bool.and_eq_true] at hs",
            "    intro kv hkv",
            "    dsimp only [List.flatMap_cons, InlSeg.allSrcFns] at hkv ⊢",
            "    rw [List.map_append, List.mem_append]",
            "    rcases List.mem_append.mp hkv with h1 | h2",
            "    · exact Or.inl (List.contains_iff_mem.mp (List.all_eq_true.mp hs.1.1 kv h1))",
            "    · exact Or.inr (ih hrest kv h2)",
            "",
            "private def DepsSubFrom (prevFns : List Fn) : List InlSeg → Prop",
            "  | [] => True",
            "  | s :: rest => (∀ e ∈ s.depsExports, e ∈ prevFns) ∧ DepsSubFrom (prevFns ++ s.fns) rest",
            "",
            "private theorem depsOkFrom_of_local :",
            "    ∀ (segs pre : List InlSeg) (prevFns : List Fn),",
            "      ((InlSeg.allSrcFns (pre ++ segs)).map Fn.name).Nodup →",
            "      pre.all segLocalOk = true →",
            "      segs.all segLocalOk = true →",
            "      DepsSubFrom prevFns segs →",
            "      InlSeg.DepsOkFrom ((pre ++ segs).flatMap InlSeg.plan) prevFns",
            "        ((InlSeg.allSrcFns pre).map Fn.name) segs",
            "  | [], _, _, _, _, _, _ => trivial",
            "  | s :: rest, pre, prevFns, hnd, hlocPre, hloc, ⟨hsub, hsubRest⟩ => by",
            "    simp only [List.all_cons, Bool.and_eq_true] at hloc",
            "    obtain ⟨hs, hlocRest⟩ := hloc",
            "    have hndSplit :",
            "        ((InlSeg.allSrcFns pre).map Fn.name ++",
            "          (s.srcFns.map Fn.name ++ (InlSeg.allSrcFns rest).map Fn.name)).Nodup := by",
            "      simpa [allSrcFns_append, InlSeg.allSrcFns, List.map_append] using hnd",
            "    obtain ⟨_, hndTail, hdisjPre⟩ := List.nodup_append.mp hndSplit",
            "    obtain ⟨_, _, hdisjSuf⟩ := List.nodup_append.mp hndTail",
            "    have hplan :",
            "        checkPlanAgree ((pre ++ s :: rest).flatMap InlSeg.plan) s.plan",
            "          (s.srcFns.map Fn.name) = true := by",
            "      dsimp only [checkPlanAgree]; rw [List.all_eq_true]",
            "      intro nm hnm",
            "      rw [List.flatMap_append, List.flatMap_cons]",
            "      have hnotPre : ∀ kv ∈ pre.flatMap InlSeg.plan, kv.1 ≠ nm := fun kv hkv =>",
            "        hdisjPre kv.1 (segLocal_keys hlocPre kv hkv) nm (List.mem_append_left _ hnm)",
            "      have hnotSuf : ∀ kv ∈ rest.flatMap InlSeg.plan, kv.1 ≠ nm := fun kv hkv eq =>",
            "        hdisjSuf nm hnm kv.1 (segLocal_keys hlocRest kv hkv) eq.symm",
            "      rw [planFor_append_of_not_mem hnotPre, planFor_append_right_not_mem hnotSuf,",
            "        beq_self_eq_true]",
            "    have hdeps :",
            "        checkSegDepsNames ((InlSeg.allSrcFns pre).map Fn.name)",
            "          (s.depsExports.map Fn.name) (planTargetsFor s.plan s.srcFns) = true := by",
            "      dsimp only [segLocalOk] at hs; simp only [Bool.and_eq_true] at hs",
            "      dsimp only [checkSegDepsNames]; rw [Bool.and_eq_true]",
            "      refine ⟨hs.1.2, ?_⟩",
            "      rw [List.all_eq_true]",
            "      intro nm hnm",
            "      have ht := List.all_eq_true.mp hs.2 nm hnm",
            "      rw [Bool.or_eq_true] at ht ⊢",
            "      rcases ht with hd | hself",
            "      · exact Or.inl hd",
            "      · right",
            "        have hmemSelf : nm ∈ s.srcFns.map Fn.name := List.contains_iff_mem.mp hself",
            "        have hnotInPre : nm ∉ (InlSeg.allSrcFns pre).map Fn.name := fun hmp =>",
            "          hdisjPre nm hmp nm (List.mem_append_left _ hmemSelf) rfl",
            "        have hcf : ((InlSeg.allSrcFns pre).map Fn.name).contains nm = false := by",
            "          cases hc : ((InlSeg.allSrcFns pre).map Fn.name).contains nm",
            "          · rfl",
            "          · exact False.elim (hnotInPre (List.contains_iff_mem.mp hc))",
            "        rw [hcf]; rfl",
            "    have hpreEq : (pre ++ [s]) ++ rest = pre ++ s :: rest := by simp",
            "    have hndNext : ((InlSeg.allSrcFns ((pre ++ [s]) ++ rest)).map Fn.name).Nodup := by",
            "      rwa [hpreEq]",
            "    have hlocPreNext : (pre ++ [s]).all segLocalOk = true := by simp [hlocPre, hs]",
            "    have hrest := depsOkFrom_of_local rest (pre ++ [s]) (prevFns ++ s.fns)",
            "      hndNext hlocPreNext hlocRest hsubRest",
            "    have hnamesNext :",
            "        (InlSeg.allSrcFns (pre ++ [s])).map Fn.name =",
            "          (InlSeg.allSrcFns pre).map Fn.name ++ s.srcFns.map Fn.name := by",
            "      simp [allSrcFns_append, InlSeg.allSrcFns, List.map_append]",
            "    rw [hpreEq, hnamesNext] at hrest",
            "    exact ⟨hplan, hsub, hdeps, hrest⟩",
            "",
            "private theorem allLocal_ok : allSegs.all segLocalOk = true := by decide",
            "",
            "private theorem depL {s l₁ l₂ : List Fn} (h : ∀ x ∈ s, x ∈ l₁) :",
            "    ∀ x ∈ s, x ∈ l₁ ++ l₂ :=",
            "  InlSeg.forall_mem_mono_append_left h",
            "",
            "private theorem depR {s l₁ l₂ : List Fn} (h : ∀ x ∈ s, x ∈ l₂) :",
            "    ∀ x ∈ s, x ∈ l₁ ++ l₂ :=",
            "  InlSeg.forall_mem_mono_append_right h",
            "",
            "private theorem depE {P : Fn → Prop} {l₁ l₂ : List Fn}",
            "    (h₂ : ∀ x ∈ l₂, P x) (h₁ : ∀ x ∈ l₁, P x) : ∀ x ∈ l₁ ++ l₂, P x :=",
            "  InlSeg.forall_mem_append_elim h₁ h₂",
            "",
            "private theorem deps_sub : DepsSubFrom [] allSegs := ⟨",
        ]
    )
    prev_segs: list[SegSpec] = []
    for seg in mf.segs:
        lines.extend(_render_deps_mem_lines(mf, prev_segs, seg.deps, "  "))
        prev_segs.append(seg)
    lines.extend(
        [
            "  trivial⟩",
            "",
            "private theorem deps_ok : InlSeg.DepsOkFrom fullPlan [] [] allSegs := by",
            "  rw [fullPlan_eq]",
            "  exact depsOkFrom_of_local allSegs [] [] allNames_nodup_prop rfl allLocal_ok deps_sub",
            "",
            "/-- Whole-module plan-inlining equality proved in `O(#segs)` via `InlinePlanSeg`. -/",
            "theorem inlFns_eq :",
            f"    ({src_mod_ref}.inlinePlan fullPlan).fns =",
            "      inlFns :=",
            "  InlSeg.module_inlinePlan_fns_of_segs",
            f"    {src_mod_ref} fullPlan allSegs",
            "    allSrc_eq allNames_nodup deps_ok",
            "",
            f"end {ns}",
            "",
        ]
    )
    return "\n".join(lines)


def _split_non_heavy_runs(
    fns: tuple[str, ...], heavy_fns: tuple[str, ...]
) -> list[tuple[str, int, int | str]]:
    """Return ordered sequence of `('part', part_idx, count)` and `('heavy', fn_idx, fn_name)`."""
    if not heavy_fns:
        return [("seg", 0, len(fns))]
    heavy_set = set(heavy_fns)
    out: list[tuple[str, int, int | str]] = []
    part_idx = 0
    in_run = 0
    for idx, fn in enumerate(fns):
        if fn in heavy_set:
            if in_run > 0:
                out.append(("part", part_idx, in_run))
                part_idx += 1
                in_run = 0
            out.append(("heavy", idx, fn))
        else:
            in_run += 1
    if in_run > 0:
        out.append(("part", part_idx, in_run))
    return out


def _render_arch_cert_module(
    arch: ArchInfo,
    ns: str,
    inl_mod: str,
    oracle_mod: str,
    doc_lines: list[str],
    open_line: str,
    cmd_lines: list[str],
) -> str:
    """Render shared Lean module scaffold for `seg_cert!` and `fn_cert!` leaves."""
    lines = [
        "module",
        "",
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {arch.lemmas_mod}",
        f"public import {inl_mod}",
        "import LeanQbe.T.MainCertFlat",
        "import LeanQbe.T.MainCertSegElab",
        "meta import Lean",
        f"meta import {arch.isa_mod}",
        f"meta import {oracle_mod}",
        "",
        "/-!",
        *doc_lines,
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "public section",
        "",
        f"namespace {ns}",
        "",
        open_line,
        "open scoped LeanQbe.T",
        "",
        *cmd_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_arch_seg(mf: BuildManifest, arch: ArchInfo, seg: SegSpec) -> str:
    """Render declarative `<Base>/{Amd64,Arm64}/<S>.lean` calling `seg_cert!`."""
    ns = f"{mf.base_ns}.{arch.dir_name}.{seg.name}"
    inl_mod = f"{mf.base_ns}.Inl.{seg.name}"
    oracle_mod = f"{mf.base_ns}.Oracle.{arch.dir_name}.{seg.name}"

    items = [
        f"{inl_mod}.inl.fns",
        f"(hints := {oracle_mod}.hints)",
        f"(ext := {oracle_mod}.ext)",
        f"(chunkSize := {mf.chunk_size})",
        f"(maxDirs := {mf.max_dirs})",
        f"(maxBound := {mf.max_bound})",
        "(pruneExt := true)",
    ]
    cmd_head = f"seg_cert! cert {arch.targ} {arch.layout} {arch.lt} {arch.cl} "
    cmd_lines = wrap_line(cmd_head, items, indent="  ")
    if seg.heavy_fns:
        excl_elems = [f'"{h}"' for h in seg.heavy_fns]
        cmd_lines.extend(_format_kv_list("exclude", excl_elems, ", ", "[", "]"))

    doc_lines = [
        f"# Declarative Subsystem Cert `{seg.name}` on {arch.isa_title}",
        "",
        "Zero `Spill` meta import; reads precomputed oracle `hints` and `ext`.",
    ]
    return _render_arch_cert_module(
        arch, ns, inl_mod, oracle_mod, doc_lines, f"open LeanQbe.T {arch.ns_prefix}", cmd_lines
    )


def render_arch_heavy_fn(
    mf: BuildManifest, arch: ArchInfo, seg: SegSpec, fn_idx: int, fn_name: str
) -> str:
    """Render name-keyed `<Base>/{Amd64,Arm64}/<S>/<Fn>.lean` calling `fn_cert!`."""
    fn_mod_id = to_lean_ident(fn_name)
    ns = f"{mf.base_ns}.{arch.dir_name}.{seg.name}.{fn_mod_id}"
    inl_mod = f"{mf.base_ns}.Inl.{seg.name}"
    oracle_mod = f"{mf.base_ns}.Oracle.{arch.dir_name}.{seg.name}"

    items = [
        f"Inl.{seg.name}.inl.flat.f{fn_idx}",
        f"(hints := Oracle.{arch.dir_name}.{seg.name}.hint_{fn_name})",
        f"(ext := Oracle.{arch.dir_name}.{seg.name}.ext_{fn_name})",
        f"(maxBound := {mf.max_bound})",
        "(pruneExt := true)",
    ]
    cmd_head = f"fn_cert! cert {arch.targ} {arch.layout} {arch.lt} {arch.cl} "
    cmd_lines = wrap_line(cmd_head, items, indent="  ")

    doc_title = f"# Isolated Heavy Function Cert `{seg.name}.{fn_name}` on {arch.isa_title}"
    if len(doc_title) <= MAX_LINE_LEN:
        doc_lines = [doc_title]
    else:
        doc_lines = [
            f"# Isolated Heavy Function Cert `{seg.name}.{fn_name}`",
            f"on {arch.isa_title}",
        ]
        if any(len(ln) > MAX_LINE_LEN for ln in doc_lines):
            doc_lines = [
                "# Isolated Heavy Function Cert",
                f"`{seg.name}.{fn_name}` on {arch.isa_title}",
            ]

    return _render_arch_cert_module(
        arch,
        ns,
        inl_mod,
        oracle_mod,
        doc_lines,
        f"open LeanQbe.T {arch.ns_prefix} {mf.base_ns}",
        cmd_lines,
    )


def render_arch_heavy_fn_batch(
    mf: BuildManifest, arch: ArchInfo, seg: SegSpec, batch: HeavyFnBatch
) -> str:
    """Render coalesced `<Base>/{Amd64,Arm64}/<S>/FnG<k>.lean` (or single-fn leaf)."""
    if not batch.is_grouped:
        fn_name = batch.fns[0]
        return render_arch_heavy_fn(mf, arch, seg, seg.fns.index(fn_name), fn_name)

    ns = f"{mf.base_ns}.{arch.dir_name}.{seg.name}"
    inl_mod = f"{mf.base_ns}.Inl.{seg.name}"
    oracle_mod = f"{mf.base_ns}.Oracle.{arch.dir_name}.{seg.name}"

    cmd_lines: list[str] = []
    cmd_head = f"fn_cert! cert {arch.targ} {arch.layout} {arch.lt} {arch.cl} "
    for idx, fn_name in enumerate(batch.fns):
        if idx > 0:
            cmd_lines.append("")
        fn_idx = seg.fns.index(fn_name)
        fn_mod_id = to_lean_ident(fn_name)
        items = [
            f"Inl.{seg.name}.inl.flat.f{fn_idx}",
            f"(hints := Oracle.{arch.dir_name}.{seg.name}.hint_{fn_name})",
            f"(ext := Oracle.{arch.dir_name}.{seg.name}.ext_{fn_name})",
            f"(maxBound := {mf.max_bound})",
            "(pruneExt := true)",
        ]
        cmd_lines.append(f"namespace {fn_mod_id}")
        cmd_lines.extend(wrap_line(cmd_head, items, indent="  "))
        cmd_lines.append(f"end {fn_mod_id}")

    doc_title = (
        f"# Coalesced Heavy Function Certs `{seg.name}.{batch.mod_id}` "
        f"on {arch.isa_title} (`{len(batch.fns)}` Fns)"
    )
    if len(doc_title) <= MAX_LINE_LEN:
        doc_lines = [doc_title]
    else:
        doc_lines = [
            f"# Coalesced Heavy Function Certs `{seg.name}.{batch.mod_id}`",
            f"on {arch.isa_title} (`{len(batch.fns)}` Fns)",
        ]
    doc_lines.extend(
        [
            "",
            "Zero `Spill`/`MainHints`/`Live` imports (`[H1]` clean); reads precomputed oracle hints.",
        ]
    )

    return _render_arch_cert_module(
        arch,
        ns,
        inl_mod,
        oracle_mod,
        doc_lines,
        f"open LeanQbe.T {arch.ns_prefix} {mf.base_ns}",
        cmd_lines,
    )


def _partition_balanced_groups(items: list[str], num_groups: int) -> list[list[str]]:
    """Split `items` into `min(num_groups, len(items))` contiguous balanced non-empty slices."""
    if not items or num_groups <= 1:
        return [items] if items else []
    eff = min(num_groups, len(items))
    base, rem = divmod(len(items), eff)
    groups: list[list[str]] = []
    pos = 0
    for idx in range(eff):
        sz = base + (1 if idx < rem else 0)
        groups.append(items[pos : pos + sz])
        pos += sz
    return groups


def render_arch_full(mf: BuildManifest, arch: ArchInfo) -> str:
    """Render `<Base>/{Amd64,Arm64}/Full.lean` assembling `ofSegs` or `ofCheckedSegGroups`."""
    ns = f"{mf.base_ns}.{arch.dir_name}.Full"
    inl_full = f"{mf.base_ns}.Inl.Full"

    pub_imports = [
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {arch.lemmas_mod}",
        f"public import {mf.src_full_mod}",
        f"public import {inl_full}",
    ]
    seg_exprs: list[str] = []
    for seg in mf.segs:
        seg_mod = f"{mf.base_ns}.{arch.dir_name}.{seg.name}"
        pub_imports.append(f"public import {seg_mod}")
        for batch in seg_heavy_batches(seg):
            pub_imports.append(f"public import {seg_mod}.{batch.mod_id}")
        runs = _split_non_heavy_runs(seg.fns, seg.heavy_fns)
        for kind, idx, info in runs:
            if kind == "seg":
                seg_exprs.append(f"{seg_mod}.cert")
            elif kind == "part":
                seg_exprs.append(f"{seg_mod}.cert.part{idx}")
            else:
                fn_id = to_lean_ident(str(info))
                seg_exprs.append(f"{seg_mod}.{fn_id}.cert")

    src_mod_ref = f"{mf.src_full_mod}.{mf.src_full_mod_sym}"

    lines = [
        "module",
        "",
        *pub_imports,
        "import LeanQbe.T.FlatLemmas",
        "",
        "/-!",
        f"# Whole-Module Subsystem-Aligned Certificate on {arch.isa_title}",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "public section",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        "",
        "/-- Plan-inlined whole module certified by `fullCert`. -/",
        "@[expose] def inlMod : Module :=",
        f"  {src_mod_ref}.inlinePlan",
        f"    {inl_full}.fullPlan",
        "",
        "/-- Ordered list of subsystem and isolated heavy-function `SegChunks`. -/",
        "@[expose] noncomputable def allSegChunks :",
        f"    List (SegChunks {arch.targ} {arch.lt} [] 0 {mf.max_bound}) := [",
    ]
    for idx, se in enumerate(seg_exprs):
        comma = "," if idx + 1 < len(seg_exprs) else ""
        lines.append(f"  {se}{comma}")
    lines.append("]")
    lines.append("")

    if mf.tree_groups > 0 and seg_exprs:
        groups = _partition_balanced_groups(seg_exprs, mf.tree_groups)
        seg_ty = f"SegChunks {arch.targ} {arch.lt} [] 0 {mf.max_bound}"
        grp_ty = f"CheckedSegGroup {arch.targ} {arch.lt} [] 0 {mf.max_bound}"
        for g_idx, g_items in enumerate(groups):
            lines.append(f"@[expose] noncomputable def group{g_idx}Seg : {seg_ty} :=")
            lines.append("  SegChunks.ofList [")
            for idx, se in enumerate(g_items):
                comma = "," if idx + 1 < len(g_items) else ""
                lines.append(f"    {se}{comma}")
            lines.append("  ]")
            lines.append("")
            if g_idx == 0:
                ext_expr = "[]"
            else:
                prev_ext = "[]" if g_idx == 1 else f"group{g_idx - 1}ExtIn"
                lines.append(f"@[expose] noncomputable def group{g_idx}ExtIn :")
                lines.append("    List (SigEntry × Nat) :=")
                lines.append(f"  chunksNextExt {prev_ext} group{g_idx - 1}Seg.chunks")
                lines.append("")
                ext_expr = f"group{g_idx}ExtIn"
            lines.append(f"private theorem group{g_idx}_ext :")
            lines.append(f"    checkChunksExt {ext_expr} group{g_idx}Seg.chunks = true := by")
            lines.append("  t_kernel_rfl")
            lines.append("")

        lines.append("/-- Two-level `CheckedSegGroup` tree over `allSegChunks`. -/")
        lines.append("@[expose] noncomputable def allSegGroups :")
        lines.append(f"    List ({grp_ty}) := [")
        for g_idx in range(len(groups)):
            ext_expr = "[]" if g_idx == 0 else f"group{g_idx}ExtIn"
            comma = "," if g_idx + 1 < len(groups) else ""
            lines.append(f"  ⟨group{g_idx}Seg, {ext_expr}, group{g_idx}_ext⟩{comma}")
        lines.append("]")
        lines.append("")
        chain_lines = wrap_line(
            "  ",
            ["And.intro rfl <|" for _ in range(len(groups))] + ["trivial"],
            indent="    ",
        )
        lines.extend(
            [
                "private theorem allSegGroups_chained :",
                "    CheckedSegGroup.chainedFrom [] allSegGroups :=",
                *chain_lines,
                "",
                "/-- Function-list alignment between `inlMod` and `allSegGroups`. -/",
                "theorem allSegs_fns_eq :",
                "    inlMod.fns = SegChunks.allFns (allSegGroups.map (·.seg)) := by",
                "  unfold inlMod",
                f"  rw [{inl_full}.inlFns_eq]",
                "  t_kernel_rfl",
                "",
                "/-- Whole-module symbol/size link metadata check across `allSegGroups`. -/",
                "theorem allSegs_meta :",
                f"    checkLinkMeta {arch.layout}",
                "      (SegChunks.allChunks (allSegGroups.map (·.seg))) = true := by",
                "  t_kernel_rfl",
                "",
                "/-- Whole-module verified `LinkedCert` assembled via `ofCheckedSegGroups`. -/",
                "@[expose] noncomputable def fullCert :",
                f"    LinkedCert {arch.targ} {arch.layout} {arch.lt} {arch.cl}",
                f"      inlMod [] [] 0 {mf.max_bound} :=",
                "  LinkedCert.ofCheckedSegGroups allSegGroups allSegs_fns_eq",
                "    allSegGroups_chained allSegs_meta",
                "",
                f"end {ns}",
                "",
            ]
        )
        return "\n".join(lines)

    lines.extend(
        [
            "/-- Function-list alignment between `inlMod` and `allSegChunks`. -/",
            "theorem allSegs_fns_eq :",
            "    inlMod.fns = SegChunks.allFns allSegChunks := by",
            "  unfold inlMod",
            f"  rw [{inl_full}.inlFns_eq]",
            "  t_kernel_rfl",
            "",
            "/-- Whole-module cross-segment link check across `allSegChunks`. -/",
            "theorem allSegs_link :",
            f"    checkLinkList {arch.layout} [] (SegChunks.allChunks allSegChunks) = true := by",
            "  t_kernel_rfl",
            "",
            "/-- Whole-module verified `LinkedCert` assembled via `LinkedCert.ofSegs`. -/",
            "@[expose] noncomputable def fullCert :",
            f"    LinkedCert {arch.targ} {arch.layout} {arch.lt} {arch.cl}",
            f"      inlMod [] [] 0 {mf.max_bound} :=",
            "  LinkedCert.ofSegs allSegChunks allSegs_fns_eq allSegs_link",
            "",
            f"end {ns}",
            "",
        ]
    )
    return "\n".join(lines)


def validate_files(files: list[tuple[str, str]]) -> None:
    """Enforce P0-5 hygiene and zero-Spill invariants on every generated file."""
    for rel, content in files:
        lines = content.splitlines()
        if not lines or lines[0] != "module":
            raise ValueError(f"{rel}: missing `module` header")
        if "set_option autoImplicit false" not in content:
            raise ValueError(f"{rel}: missing `set_option autoImplicit false`")
        if len(lines) > MAX_FILE_LINES:
            raise ValueError(f"{rel}: {len(lines)} lines > {MAX_FILE_LINES}")
        if "import all " in content:
            raise ValueError(f"{rel}: forbidden `import all`")
        if _H1_FORBIDDEN_RE.search(content):
            raise ValueError(f"{rel}: `[H1]` forbidden Spill/Live/MainHints import")
        for idx, ln in enumerate(lines, start=1):
            if len(ln) > MAX_LINE_LEN:
                raise ValueError(f"{rel}:{idx}: {len(ln)} cols > {MAX_LINE_LEN}: {ln}")


def build_plan(
    mf: BuildManifest, arches: list[str], *, heavy_and_full_only: bool = False
) -> list[tuple[str, str]]:
    """Build deterministic `(rel_path, lean_source)` pairs for the declarative `Build/` tree."""
    files: list[tuple[str, str]] = []
    if not heavy_and_full_only:
        for seg in mf.segs:
            files.append((ns_to_rel_path(f"{mf.base_ns}.Inl.{seg.name}"), render_inl_seg(mf, seg)))
        files.append((ns_to_rel_path(f"{mf.base_ns}.Inl.Full"), render_inl_full(mf)))
    for arch_key in arches:
        arch = ARCH_INFOS[arch_key]
        for seg in mf.segs:
            if not heavy_and_full_only:
                files.append(
                    (
                        ns_to_rel_path(f"{mf.base_ns}.{arch.dir_name}.{seg.name}"),
                        render_arch_seg(mf, arch, seg),
                    )
                )
            for batch in seg_heavy_batches(seg):
                files.append(
                    (
                        ns_to_rel_path(f"{mf.base_ns}.{arch.dir_name}.{seg.name}.{batch.mod_id}"),
                        render_arch_heavy_fn_batch(mf, arch, seg, batch),
                    )
                )
        files.append(
            (ns_to_rel_path(f"{mf.base_ns}.{arch.dir_name}.Full"), render_arch_full(mf, arch))
        )
    validate_files(files)
    return files


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse CLI arguments."""
    ap = argparse.ArgumentParser(
        description="Deterministic generator for subsystem-aligned declarative Build/ certs."
    )
    ap.add_argument("--root", default=".", help="Repository root (default: .).")
    ap.add_argument("--out-dir", default=".", help="Output root directory (default: .).")
    ap.add_argument(
        "--manifest",
        help="Optional JSON subsystem DAG manifest (default: parse Src/Full.lean).",
    )
    ap.add_argument(
        "--base-ns",
        default="LeanQbe.T.Examples.Kissat.Build",
        help="Target Lean namespace root for generated Build/ modules.",
    )
    ap.add_argument(
        "--src-full-mod",
        default="LeanQbe.T.Examples.Kissat.Src.Full",
        help="Source full module containing concatenated subsystem fns.",
    )
    ap.add_argument(
        "--src-full-mod-sym",
        default="kissatModule",
        help="Module identifier in --src-full-mod (default: kissatModule).",
    )
    ap.add_argument(
        "--arch",
        choices=("both", "amd64", "arm64"),
        default="both",
        help="Target architectures (default: both).",
    )
    ap.add_argument(
        "--profile",
        help="Optional per-fn size/RAM JSON profile for automatic heavy-fn isolation.",
    )
    ap.add_argument(
        "--heavy-threshold",
        type=int,
        default=DEFAULT_HEAVY_THRESHOLD,
        help=(
            "IR node-count floor for name-keyed fn_cert! isolation "
            f"(default: {DEFAULT_HEAVY_THRESHOLD})."
        ),
    )
    ap.add_argument(
        "--max-seg-nodes",
        type=int,
        default=None,
        help=(
            "Max remaining IR nodes per seg_cert! file before pulling heaviest fns into "
            f"fn_cert! leaves (0 disables; defaults to {DEFAULT_KISSAT_MAX_SEG_NODES} across "
            "all Kissat subsystems when --profile is given)."
        ),
    )
    ap.add_argument(
        "--seg-target-nodes",
        type=int,
        default=0,
        help=(
            "Target remaining IR nodes once a subsystem exceeds --max-seg-nodes "
            "(default: same as --max-seg-nodes)."
        ),
    )
    ap.add_argument(
        "--split-segs",
        action="append",
        default=None,
        help=(
            "Comma-separated subsystem allowlist for --max-seg-nodes splitting (or 'all'; "
            "defaults to all Kissat subsystems unless --legacy-tail-only is set)."
        ),
    )
    ap.add_argument(
        "--legacy-tail-only",
        action="store_true",
        help=(
            "Restrict default Kissat --max-seg-nodes sharding to the legacy 6 tail subsystems "
            f"at {LEGACY_KISSAT_MAX_SEG_NODES} nodes."
        ),
    )
    ap.add_argument(
        "--seg-heavy-threshold",
        action="append",
        default=[],
        help="Per-subsystem heavy-fn threshold override in SUB=N form (repeatable).",
    )
    ap.add_argument("--max-bound", type=int, default=DEFAULT_MAX_BOUND)
    ap.add_argument("--max-dirs", type=int, default=DEFAULT_MAX_DIRS)
    ap.add_argument("--chunk-size", type=int, default=1)
    ap.add_argument("--tree-groups", type=int, default=0)
    ap.add_argument(
        "--fn-batch-max-fns",
        type=int,
        default=DEFAULT_FN_BATCH_MAX_FNS,
        help=(
            "Max heavy fns packed into one FnG<k>.lean batch (1 disables batching; "
            f"default: {DEFAULT_FN_BATCH_MAX_FNS})."
        ),
    )
    ap.add_argument(
        "--fn-batch-max-nodes",
        type=int,
        default=DEFAULT_FN_BATCH_MAX_NODES,
        help=(
            "Target node-weight cap per FnG<k>.lean batch (0 = count-only; "
            f"default: {DEFAULT_FN_BATCH_MAX_NODES})."
        ),
    )
    ap.add_argument(
        "--from-existing-build",
        action="store_true",
        help="Re-pack heavy fn_cert! leaves and Full.lean from existing Build/<Arch>/<S>.lean.",
    )
    ap.add_argument(
        "--all-twins",
        action="store_true",
        help="Process all kind='dual_arch_twins' manifests under scripts/manifests/*.json.",
    )
    ap.add_argument("--dry-run", action="store_true", help="Validate without writing files.")
    ap.add_argument(
        "--check",
        action="store_true",
        help="Verify every planned file matches disk cleanly (exit 1 on drift).",
    )
    return ap.parse_args(argv)


def check_files_match(out_root: Path, files: list[tuple[str, str]]) -> tuple[int, list[str]]:
    """Verify every planned `(rel, content)` matches `out_root / rel` byte-for-byte."""
    mismatches: list[str] = []
    matched = 0
    for rel, content in files:
        dest = out_root / rel
        if not dest.exists():
            mismatches.append(f"{rel}: missing generated file")
            continue
        if dest.read_text(encoding="utf-8") != content:
            mismatches.append(f"{rel}: drifted from manifest (re-run gen_build_segs.py)")
            continue
        matched += 1
    return matched, mismatches


def _emit_or_check(
    mode: str,
    header: str,
    files: list[tuple[str, str]],
    *,
    dry_run: bool,
    check: bool,
    out_root: Path,
) -> int:
    print(header)
    if dry_run:
        for rel, content in files:
            print(f"  [plan] {rel} ({len(content.splitlines())}L)")
        return 0
    if check:
        matched, mismatches = check_files_match(out_root, files)
        for m in mismatches[:30]:
            print(f"  [drift] {m}", file=sys.stderr)
        print(f"gen_build_segs (check): matched={matched} drifted={len(mismatches)}")
        return 1 if mismatches else 0
    wrote = 0
    unchanged = 0
    for rel, content in files:
        dest = out_root / rel
        if dest.exists() and dest.read_text(encoding="utf-8") == content:
            unchanged += 1
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(content, encoding="utf-8")
        wrote += 1
        print(f"  [wrote] {dest}")
    print(f"gen_build_segs (summary): wrote={wrote} unchanged={unchanged}")
    return 0


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint."""
    args = parse_args(argv)
    arches = ["amd64", "arm64"] if args.arch == "both" else [args.arch]
    repo_root = Path(args.root).resolve()
    out_root = Path(args.out_dir).resolve()
    mode = "dry-run" if args.dry_run else ("check" if args.check else "write")

    try:
        if args.all_twins:
            manifests_dir = repo_root / "scripts" / "manifests"
            twin_manifests: list[Path] = []
            all_files: list[tuple[str, str]] = []
            for mp in sorted(manifests_dir.glob("*.json")):
                twin_res = gen_build_twins.load_twin_manifest_if_applicable(
                    mp, arches, ARCH_INFOS, repo_root
                )
                if twin_res is not None:
                    twin_manifests.append(mp)
                    all_files.extend(twin_res[0])
            if not twin_manifests:
                raise ValueError(f"no dual_arch_twins manifests found under {manifests_dir}")
            validate_files(all_files)
            return _emit_or_check(
                mode,
                f"gen_build_segs ({mode}): manifests={len(twin_manifests)} "
                f"arch={args.arch} files={len(all_files)}",
                all_files,
                dry_run=args.dry_run,
                check=args.check,
                out_root=out_root,
            )

        if args.manifest:
            mpath = Path(args.manifest)
            twin_res = gen_build_twins.load_twin_manifest_if_applicable(
                mpath, arches, ARCH_INFOS, repo_root
            )
            if twin_res is not None:
                files, _ = twin_res
                validate_files(files)
                return _emit_or_check(
                    mode,
                    f"gen_build_segs ({mode}): manifest={mpath.name} "
                    f"arch={args.arch} files={len(files)}",
                    files,
                    dry_run=args.dry_run,
                    check=args.check,
                    out_root=out_root,
                )

        split_segs = parse_split_segs(args.split_segs)
        seg_thr_map = parse_seg_heavy_thresholds(args.seg_heavy_threshold)
        mf = load_manifest(
            repo_root,
            Path(args.manifest) if args.manifest else None,
            base_ns=args.base_ns,
            src_full_mod=args.src_full_mod,
            src_full_mod_sym=args.src_full_mod_sym,
            heavy_threshold=args.heavy_threshold,
            profile_path=Path(args.profile) if args.profile else None,
            max_bound=args.max_bound,
            max_dirs=args.max_dirs,
            chunk_size=args.chunk_size,
            tree_groups=args.tree_groups,
            max_seg_nodes=args.max_seg_nodes,
            seg_target_nodes=args.seg_target_nodes,
            split_segs=split_segs,
            legacy_tail_only=args.legacy_tail_only,
            seg_heavy_thresholds=seg_thr_map,
            fn_batch_max_fns=args.fn_batch_max_fns,
            fn_batch_max_nodes=args.fn_batch_max_nodes,
            from_existing_build=args.from_existing_build,
        )
        files = build_plan(mf, arches, heavy_and_full_only=args.from_existing_build)
    except ValueError as err:
        print(f"error: {err}", file=sys.stderr)
        return 1

    heavy_cnt = sum(len(s.heavy_fns) for s in mf.segs)
    header = (
        f"gen_build_segs ({mode}): segs={len(mf.segs)} heavy={heavy_cnt} "
        f"max_seg_nodes={mf.max_seg_nodes} arch={args.arch} files={len(files)}"
    )
    return _emit_or_check(
        mode, header, files, dry_run=args.dry_run, check=args.check, out_root=out_root
    )


if __name__ == "__main__":
    sys.exit(main())
