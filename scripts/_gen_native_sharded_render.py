"""Lean 4.37 module template renderers for `scripts/gen_native_sharded.py`."""

from __future__ import annotations

from dataclasses import dataclass

import _gen_native_prefix as _pfx

MAX_LINE_LEN = 100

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
    hints_mode: str = "precomputed"
    legacy_hint_slices_arm64: frozenset[int] = frozenset()
    seg_batch_groups: tuple[tuple[int, ...], ...] = ()
    inline_sk_into_meta: bool = False
    x64_sort_files: int = 0
    prefix: _pfx.PrefixSpec | None = None

    def native_ns(self, arch: ArchConfig) -> str:
        """Return target namespace (`<prefix>.<Arch>.<NativeName>` or legacy `Examples`)."""
        if self.native_ns_prefix:
            return f"{self.native_ns_prefix}.{arch.dir_name}.{self.native_name}"
        return f"{arch.ns_prefix}.Examples.{self.native_name}"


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


def _gen_comment(manifest_label: str) -> str:
    return f"-- Generated by gen_native_sharded.py ({manifest_label}); do not edit."


def render_flat_single(t: TargetSpec, manifest_label: str) -> str:
    """Render arch-free single-file `<build_ns>/Flat.lean` materializing `fnSlice0..K-1`."""
    ns = t.build_ns
    flat_sym = t.prefix.tail_src_sym if t.prefix else t.src_mod_sym
    flat_cnt = (t.fn_count - t.prefix.fn_count) if t.prefix else t.fn_count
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
        f"# Materialized `TFlatFn` Slices for `{flat_sym}` (`{t.id}`)",
        "",
        "Arch-free (`0` Amd64/Arm64 imports, `0` `MainHints`/`Spill`/`Live` imports)",
        f"materialization of all `{flat_cnt}` functions of `{flat_sym}` into",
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
        f"  let srcModE := Lean.mkConst ``{flat_sym}",
        "  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE",
        "  let srcArr ← liftTermElabM <| peelListElems srcModFnsE",
        "  let tfs : List TFlatFn :=",
        f"    {flat_sym}.fns.map fun fn => ⟨fn.name, fn.as, fn.rs, reifyFunc fn.body⟩",
        "  let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn",
        "  let fnTy := Lean.mkConst ``LeanQbe.T.Fn",
        "  let listFlatTy := mkApp (Lean.mkConst ``List [.zero]) flatTy",
        "  let listFnTy := mkApp (Lean.mkConst ``List [.one]) fnTy",
        "  let modTy := Lean.mkConst ``LeanQbe.T.Module",
        "  let (flatConsts, fnConsts) ← liftCoreM <| InlineMeta.emitMatFnDefs pfx tfs false",
        "  if srcArr.size != fnConsts.length then",
        f'    throwError "Flat ({t.id}): srcArr {{srcArr.size}} != fnConsts {{fnConsts.length}}"',
        f"  if srcArr.size != {flat_cnt} then",
        f'    throwError "Flat ({t.id}): expected {flat_cnt} functions, got {{srcArr.size}}"',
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
        *(
            [f"/-- Whole-module equality between materialized `{t.stem}FlatMod` and `{flat_sym}`. -/"]
            if len(f"/-- Whole-module equality between materialized `{t.stem}FlatMod` and `{flat_sym}`. -/") <= MAX_LINE_LEN
            else [
                f"/-- Whole-module equality between materialized `{t.stem}FlatMod`",
                f"and `{flat_sym}`. -/",
            ]
        ),
        f"theorem {t.stem}FlatMod_eq : {t.stem}FlatMod = {flat_sym} :=",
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
    flat_sym = t.prefix.tail_src_sym if t.prefix else t.src_mod_sym
    flat_cnt = (t.fn_count - t.prefix.fn_count) if t.prefix else t.fn_count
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
        f"Arch-free slice materialization for `{flat_sym}` (`fnSlice{slice_idxs[0]}..`",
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
        f"  let srcModE := Lean.mkConst ``{flat_sym}",
        "  let srcModFnsE := mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) srcModE",
        "  let srcArr ← liftTermElabM <| peelListElems srcModFnsE",
        f"  if srcArr.size != {flat_cnt} then",
        f'    throwError "FlatB{batch_idx} ({t.id}): expected {flat_cnt} fns, got {{srcArr.size}}"',
        f"  let subSrc := ({flat_sym}.fns.drop {a0}).take {b1 - a0}",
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
    flat_sym = t.prefix.tail_src_sym if t.prefix else t.src_mod_sym
    flat_cnt = (t.fn_count - t.prefix.fn_count) if t.prefix else t.fn_count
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
        f"# Materialized `TFlatFn` Hub for `{flat_sym}` (`{t.id}`)",
        "",
        f"Joins `{n_batches}` arch-free `FlatB*` batches (`{len(t.slices)}` slices, `{flat_cnt}` fns)",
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
        f"  let srcModE := Lean.mkConst ``{flat_sym}",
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
        *(
            [f"/-- Whole-module equality between materialized `{t.stem}FlatMod` and `{flat_sym}`. -/"]
            if len(f"/-- Whole-module equality between materialized `{t.stem}FlatMod` and `{flat_sym}`. -/") <= MAX_LINE_LEN
            else [
                f"/-- Whole-module equality between materialized `{t.stem}FlatMod`",
                f"and `{flat_sym}`. -/",
            ]
        ),
        f"theorem {t.stem}FlatMod_eq : {t.stem}FlatMod = {flat_sym} :=",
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
    """Render per-arch `<NativeName>/Bounds.lean` computing `ext{i}` (and `hints{i}` if precomputed)."""
    ns = t.native_ns(arch)
    slice_lines = format_array_pairs(t.slices, indent="    ")
    if t.hints_mode == "live":
        legacy_slices = sorted(t.legacy_hint_slices_arm64) if arch.key == "arm64" else []
        legacy_fn_idxs: list[int] = []
        for si in legacy_slices:
            a, b = t.slices[si]
            legacy_fn_idxs.extend(range(a, b))
        spill_imp = ["meta import LeanQbe.T.Spill"] if legacy_slices else []
        doc_lines = [
            "/-!",
            f"# Sharded Callee Stack Bounds for `{t.src_mod_sym}` ({arch.isa_title})",
            "",
            f"Computes reverse-accumulated callee stack bounds (`ext0..ext{len(t.slices) - 1}`)",
            f"across all `{len(t.slices)}` slices of `{t.src_mod_sym}` (`{t.fn_count}` functions,",
            f"`maxBound = {t.max_bound}`) with zero `Targ`/`*Lemmas*` imports; hints are synthesized",
            "live via `(hints := live)` so zero `Hints` literals are serialized into `.olean.private`.",
            "-/",
        ]
        if legacy_slices:
            legacy_fn_arr = format_bracket_list(
                "  let legacyFns : Array Nat := ",
                [str(i) for i in legacy_fn_idxs],
                indent="    ",
                open_ch="#[",
                close_ch="]",
            )
            legacy_sl_arr = format_bracket_list(
                "  let legacySlices : Array Nat := ",
                [str(i) for i in legacy_slices],
                indent="    ",
                open_ch="#[",
                close_ch="]",
            )
            stage1_lines = [
                *legacy_fn_arr,
                "  let tasks := flats.mapIdx fun idx tf => Task.spawn fun () =>",
                "    let ef := earlyOptFlat tf",
                f"    let mf := midStageFlat {arch.lt} ef",
                "    let h := if legacyFns.contains idx then",
                f"        Spill.hints {arch.isa_sym} mf.toFn (cfg := Spill.Cfg.legacy)",
                "      else hintsFn mf.toFn",
                "    (mf.sig, h, TFlat.ext mf.body)",
            ]
            hints_acc_init = [f"  let mut allHints : Array {arch.isa_sym}.Hints := #[]"]
            hints_acc_push = ["      allHints := allHints.push h"]
            hints_ty_lines = [
                *legacy_sl_arr,
                f"  let listHintsTy := Lean.toTypeExpr (List {arch.isa_sym}.Hints)",
            ]
            hints_emit_lines = [
                "      if legacySlices.contains idx then",
                f"        let hs : List {arch.isa_sym}.Hints := (allHints.extract a b).toList",
                '        let hNm := ns ++ Name.mkSimple s!"hints{idx}"',
                "        addCertDef hNm listHintsTy (Lean.toExpr hs) true",
            ]
        else:
            stage1_lines = [
                "  let tasks := flats.map fun tf => Task.spawn fun () =>",
                "    let ef := earlyOptFlat tf",
                f"    let mf := midStageFlat {arch.lt} ef",
                "    let h := hintsFn mf.toFn",
                "    (mf.sig, h, TFlat.ext mf.body)",
            ]
            hints_acc_init = []
            hints_acc_push = []
            hints_ty_lines = []
            hints_emit_lines = []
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
            *spill_imp,
            "meta import LeanQbe.T.MainFlat",
            "meta import LeanQbe.T.MainCertMeta",
            f"meta import {t.src_mod}",
            "",
            *doc_lines,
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
            *stage1_lines,
            "  let stage1 := tasks.map Task.get",
            "  let mut acc : List (SigEntry × Nat) := []",
            *hints_acc_init,
            "  let mut allPairs : Array (SigEntry × Nat) := #[]",
            "  let mut i := 0",
            "  for (sig, h, ext) in stage1 do",
            f"    match checkAndBoundExt {arch.isa_sym} {arch.isa_sym}.frame.raBytes [] 0 acc h ext with",
            f'    | none => throwError "Bounds ({arch.dir_name}): bound check failed at {{i}} ({{sig.1}})"',
            "    | some b =>",
            f"      if b > {t.max_bound} then",
            f'        throwError "Bounds ({arch.dir_name}): bound {{b}} > {t.max_bound} at {{sig.1}}"',
            "      acc := (sig, b) :: acc",
            *hints_acc_push,
            "      allPairs := allPairs.push (sig, b)",
            "    i := i + 1",
            "  let slices : Array (Nat × Nat) :=",
            *slice_lines,
            *hints_ty_lines,
            "  let extElemTy := Lean.toTypeExpr (SigEntry × Nat)",
            "  let tys := mkCertTypes",
            "  liftCoreM do",
            "    let mut prevExtE := mkApp (Lean.mkConst ``List.nil [.zero]) extElemTy",
            "    for idx in [:slices.size] do",
            "      let (a, b) := slices[idx]!",
            *hints_emit_lines,
            "      let psRev : List (SigEntry × Nat) := (allPairs.extract a b).toList.reverse",
            '      let cNm := ns ++ Name.mkSimple s!"extChunk{idx}"',
            '      let eNm := ns ++ Name.mkSimple s!"ext{idx}"',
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


def _seg_uses_live_hints(t: TargetSpec, arch: ArchConfig, seg_idx: int) -> bool:
    if t.hints_mode != "live":
        return False
    return not (arch.key == "arm64" and seg_idx in t.legacy_hint_slices_arm64)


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
    use_live = _seg_uses_live_hints(t, arch, seg_idx)
    hints_opt = "(hints := live)" if use_live else f"(hints := hints{seg_idx})"
    hints_imp = ["meta import LeanQbe.T.MainHints"] if use_live else []
    opts = [
        hints_opt,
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
        *hints_imp,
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


def render_seg_batch(
    t: TargetSpec,
    arch: ArchConfig,
    batch_idx: int,
    seg_idxs: tuple[int, ...],
    flat_mod_of_slice: dict[int, str],
    manifest_label: str,
) -> str:
    """Render coalesced per-arch `<NativeName>/SBatch{batch_idx:02d}.lean`."""
    ns = t.native_ns(arch)
    batch_tag = f"{batch_idx:02d}"
    used_flat_mods: list[str] = []
    for si in seg_idxs:
        fm = flat_mod_of_slice[si]
        if fm not in used_flat_mods:
            used_flat_mods.append(fm)
    any_live = any(_seg_uses_live_hints(t, arch, si) for si in seg_idxs)
    hints_imp = ["meta import LeanQbe.T.MainHints"] if any_live else []
    a0 = t.slices[seg_idxs[0]][0]
    b1 = t.slices[seg_idxs[-1]][1]

    body: list[str] = []
    for k, si in enumerate(seg_idxs):
        if k > 0:
            body.append("")
        seg_tag = f"{si:02d}"
        use_live = _seg_uses_live_hints(t, arch, si)
        hints_opt = "(hints := live)" if use_live else f"(hints := hints{si})"
        opts = [
            hints_opt,
            f"(ext := ext{si})",
            f"(chunkSize := {t.chunk_size})",
            f"(maxDirs := {t.max_dirs})",
            f"(maxBound := {t.max_bound})",
            "(pruneExt := true)",
        ]
        if si in t.staged_segs:
            opts.append("(staged := true)")
            body.append("set_option maxRecDepth 2048 in")
        cmd_head = f"seg_cert! cert{seg_tag} {arch.targ} {arch.layout} {arch.lt} {arch.cl}"
        body.extend(wrap_tokens(f"{cmd_head} ", [f"fnSlice{si}"], indent="  "))
        body.extend(wrap_tokens("  ", opts, indent="  "))

    lines = [
        *LICENSE_HEADER,
        "module",
        _gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {arch.lemmas_mod}",
        *(f"public import {fm}" for fm in used_flat_mods),
        "import LeanQbe.T.MainCertFlat",
        "import LeanQbe.T.MainCertSegElab",
        "meta import Lean",
        f"meta import {arch.isa_mod}",
        *hints_imp,
        f"meta import {ns}.Bounds",
        "",
        "/-!",
        f"# `{t.id}` {arch.isa_title} Cert Batch `SBatch{batch_tag}`"
        f" (`{seg_idxs[0]:02d}..{seg_idxs[-1]:02d}`, `[{a0}..{b1})`, `{b1 - a0}` fns)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        f"open {t.build_ns}",
        "open scoped LeanQbe.T",
        "",
        *body,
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

    if t.seg_batch_groups:
        seg_imps = [f"public import {ns}.SBatch{bi:02d}" for bi in range(len(t.seg_batch_groups))]
    else:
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
        (
            f"over all `{t.fn_count}` functions from `{n_segs}` slices"
            f" (`{len(t.seg_batch_groups)}` `SBatch*` batches) via"
            if t.seg_batch_groups
            else f"over all `{t.fn_count}` functions from `{n_segs}` parallel `Seg*` shards via"
        ),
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

    if t.inline_sk_into_meta:
        priv_imps = [f"import {ns}.Cert"]
        meta_imps = [f"meta import {ns}.Cert"]
        sk_cmd = "x64_sketch_shard" if arch.key == "amd64" else "arm64_meta_shard"
        inline_sk_lines = [*(f"{sk_cmd} sk{j} := ds{j}" for j in range(n_shards)), ""]
        doc_hdr = (
            f"# Pass-1 Sketches & Global Image Metadata"
            f" ({arch.dir_name} `{t.native_name}`, `{n_shards}` Shards)"
            if arch.key == "amd64"
            else f"# Pass-1 Meta & Global Label Table"
            f" ({arch.dir_name} `{t.native_name}`, `{n_shards}` Shards)"
        )
    else:
        priv_imps = [f"import {ns}.Sk{i}" for i in range(n_sk_files)]
        meta_imps = [f"meta import {ns}.Sk{i}" for i in range(n_sk_files)]
        inline_sk_lines = []
        doc_hdr = f"# Image Metadata & Label Table ({arch.dir_name} `{t.native_name}`, `{n_shards}` Shards)"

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
        doc_hdr,
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck",
        "",
        *inline_sk_lines,
        *sk_lines,
        *exp_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_x64_sort_shard(
    t: TargetSpec,
    file_idx: int,
    n_files: int,
    sort_idxs: tuple[int, ...],
    n_sort: int,
    manifest_label: str,
) -> str:
    """Render Amd64 sorted-label shard `<NativeName>/Sort{file_idx}.lean`."""
    ns = t.native_ns(ARCH_CONFIGS["amd64"])
    meta_sym = f"{t.stem}Meta"
    body = [
        f"x64_sorted_shard sort{si} := {meta_sym} at {si} of {n_sort}"
        for si in sort_idxs
    ]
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
        f"# Sorted-Label Shard {file_idx}/{n_files} (Amd64 `{t.native_name}`)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        "open LeanQbe.T.Amd64.AsmV2.ImageCheck",
        "",
        *body,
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
        for fi in range(t.x64_sort_files):
            priv_imps.append(f"import {ns}.Sort{fi}")
            meta_imps.append(f"meta import {ns}.Sort{fi}")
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
        *(
            [
                f"public import {arch.ns_prefix}.Native.AbiClean",
                f"public import {arch.ns_prefix}.Native.ByteSemDecode",
            ]
            if t.inline_sk_into_meta
            else []
        ),
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        *(["import LeanQbe.T.FlatLemmas"] if t.inline_sk_into_meta else []),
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

    if t.inline_sk_into_meta:
        open_line = f"open {arch.ns_prefix}.AsmV2.ImageCheck {arch.ns_prefix}.Native"
        body: list[str] = []
        if arch.key == "amd64":
            doc_hdr_lines = [
                f"# Pass-3 Kernel Validation, `abiClean`, & `noBareRelLabelProg` Shard"
                f" {file_idx}/{n_files}",
                f"({arch.dir_name} `{t.native_name}`)",
            ]
            for k, j in enumerate(shard_idxs):
                if k > 0:
                    body.append("")
                body.append(
                    f"x64_check_shard chk{j} := ds{j} with enc{j} on {img_sym} using {meta_sym}"
                    f" at {j}"
                )
                body.append(
                    f"public theorem abiClean_ds{j} : abiClean ds{j} = true := by t_kernel_rfl"
                )
                body.append(
                    f"public theorem noBareRel_ds{j} : noBareRelLabelProg ds{j} = true :="
                    " by t_kernel_rfl"
                )
        else:
            doc_hdr_lines = [
                f"# Pass-3 Kernel Walk, `abiClean`, & `noLitAddrProg` Shard"
                f" {file_idx}/{n_files}",
                f"({arch.dir_name} `{t.native_name}`)",
            ]
            for k, j in enumerate(shard_idxs):
                if k > 0:
                    body.append("")
                body.append(f"arm64_walk_shard wk{j} := ds{j} on {img_sym} using {meta_sym} at {j}")
                body.append(
                    f"public theorem abiClean_ds{j} : abiClean ds{j} = true := by t_kernel_rfl"
                )
                body.append(
                    f"public theorem noLitAddr_ds{j} : noLitAddrProg ds{j} = true :="
                    " by t_kernel_rfl"
                )
    else:
        open_line = f"open {arch.ns_prefix}.AsmV2.ImageCheck"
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
        doc_hdr_lines = [
            f"# Pass-3 {doc_kind} Shard {file_idx}/{n_files} ({arch.dir_name} `{t.native_name}`)"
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
        *doc_hdr_lines,
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        open_line,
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

    if not t.inline_sk_into_meta:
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
        (
            f"  of `{t.unit_sym}.mod` (`{len(t.slices)}` slices in `{len(t.seg_batch_groups)}`"
            " `SBatch*` batches)."
            if t.seg_batch_groups
            else f"  of `{t.unit_sym}.mod` (`{len(t.slices)}` parallel `Seg*` shards)."
        ),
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
