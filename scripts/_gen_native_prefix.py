#!/usr/bin/env python3
"""Prefix-reuse Strategy-A+ helpers for `scripts/gen_native_sharded.py`.

Allows a larger verified QBE module (e.g., the 349-fn `NativeBRepRurNfp`) to reuse an
already-verified `Realization byteSem` prefix (e.g., `NativeFlintQqbar`'s 289 fns, 82 `Seg*`
shards, 16 `ds*` directive slices, and 8 `Sk*` Pass-1 sketch/abiClean/reloc shards) verbatim,
compiling ONLY the tail functions' `Flat`, `Bounds`, `Seg*`, and tail `Sk*` shards before
running global Pass-2/Pass-3 `Meta`/`Sort`/`Enc`/`Lit`/`Chk` image assembly.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from gen_native_sharded import ArchConfig, TargetSpec


@dataclass(frozen=True)
class PrefixSpec:
    """Already-verified sharded prefix reused verbatim by a Strategy-A+ tail target."""

    native_ns_prefix: str
    native_name: str
    stem: str
    src_mod: str
    src_mod_sym: str
    fn_count: int
    seg_count: int
    image_shards: int
    sk_files: int
    tail_src_sym: str

    def native_ns(self, arch: ArchConfig) -> str:
        if self.native_ns_prefix:
            return f"{self.native_ns_prefix}.{arch.dir_name}.{self.native_name}"
        return f"{arch.ns_prefix}.Examples.{self.native_name}"

    def open_parent_ns(self, arch: ArchConfig) -> str:
        if self.native_ns_prefix:
            return f"{self.native_ns_prefix}.{arch.dir_name}"
        return f"{arch.ns_prefix}.Examples"

    def ds_ref(self, shard_idx: int) -> str:
        return f"{self.native_name}.ds{shard_idx}" if shard_idx < self.image_shards else f"ds{shard_idx}"

    def sk_ref(self, shard_idx: int) -> str:
        return f"{self.native_name}.sk{shard_idx}" if shard_idx < self.image_shards else f"sk{shard_idx}"

    def thm_ref(self, thm_pfx: str, shard_idx: int) -> str:
        if shard_idx < self.image_shards:
            return f"{self.native_name}.{thm_pfx}_ds{shard_idx}"
        return f"{thm_pfx}_ds{shard_idx}"


def parse_prefix_spec(tid: str, raw: dict[str, Any] | None, fn_count: int) -> PrefixSpec | None:
    """Parse and validate an optional target `prefix` block from a manifest entry."""
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise ValueError(f"{tid}: `prefix` must be a JSON object")
    p_fns = int(raw["fn_count"])
    p_segs = int(raw["seg_count"])
    p_shards = int(raw["image_shards"])
    p_sk = int(raw["sk_files"])
    if p_fns <= 0 or p_fns >= fn_count:
        raise ValueError(f"{tid}: prefix.fn_count={p_fns} must satisfy 0 < p < fn_count={fn_count}")
    if p_segs <= 0 or p_shards <= 0 or p_sk < 0:
        raise ValueError(f"{tid}: prefix seg_count/image_shards must be > 0 and sk_files >= 0")
    return PrefixSpec(
        native_ns_prefix=str(raw.get("native_ns_prefix", "")),
        native_name=str(raw["native_name"]),
        stem=str(raw["stem"]),
        src_mod=str(raw["src_mod"]),
        src_mod_sym=str(raw["src_mod_sym"]),
        fn_count=p_fns,
        seg_count=p_segs,
        image_shards=p_shards,
        sk_files=p_sk,
        tail_src_sym=str(raw["tail_src_sym"]),
    )


def render_prefix_bounds(
    g: Any, t: TargetSpec, arch: ArchConfig, manifest_label: str
) -> str:
    """Render per-arch `<NativeName>/Bounds.lean` reusing prefix bounds and running ONLY tail fns."""
    pfx = t.prefix
    assert pfx is not None
    ns = t.native_ns(arch)
    pfx_ns = pfx.native_ns(arch)
    last_seg = pfx.seg_count - 1
    tail_cnt = t.fn_count - pfx.fn_count
    slice_lines = g.format_array_pairs(t.slices, indent="    ")
    lines = [
        *g.LICENSE_HEADER,
        "module",
        g._gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.Main",
        f"public import {arch.isa_mod}",
        "meta import Lean",
        f"meta import {arch.isa_mod}",
        "meta import LeanQbe.T.MainHints",
        "meta import LeanQbe.T.MainFlat",
        "meta import LeanQbe.T.MainCertMeta",
        f"meta import {t.src_mod}",
        f"meta import {pfx_ns}.Bounds",
        "",
        "/-!",
        f"# Prefix-Reuse Tail Live Hints & Stack Bounds for `{t.src_mod_sym}` ({arch.isa_title})",
        "",
        f"Reuses all `{pfx.fn_count}` verified stack bounds from `{pfx.native_name}.Bounds` and",
        f"computes live hints (`hints0..hints{len(t.slices) - 1}`) and stack bounds",
        f"(`ext0..ext{len(t.slices) - 1}`) ONLY for the `{tail_cnt}` tail functions across",
        f"`{len(t.slices)}` slices (`maxBound = {t.max_bound}`), with zero `Targ`/`*Lemmas*` imports.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        f"open {pfx.open_parent_ns(arch)}",
        "",
        "public section",
        "",
        "meta section",
        "",
        "open Lean Elab Command",
        "",
        "run_cmd do",
        "  let ns ← getCurrNamespace",
        "  let prefixAcc : List (SigEntry × Nat) :=",
        f"    {pfx.native_name}.extChunk{last_seg} ++ {pfx.native_name}.ext{last_seg}",
        f"  if prefixAcc.length != {pfx.fn_count} then",
        f'    throwError "Bounds ({arch.dir_name}): expected {pfx.fn_count} prefix bounds, '
        'got {prefixAcc.length}"',
        "  let flats : Array TFlatFn :=",
        f"    ({t.src_mod}.{pfx.tail_src_sym}.fns.map fun f =>",
        "      ⟨f.name, f.as, f.rs, reifyFunc f.body⟩).toArray",
        f"  if flats.size != {tail_cnt} then",
        f'    throwError "Bounds ({arch.dir_name}): expected {tail_cnt} tail fns, '
        'got {flats.size}"',
        f"  let hintsFn := spillHintsFn {arch.isa_sym}",
        "  let tasks := flats.map fun tf => Task.spawn fun () =>",
        "    let ef := earlyOptFlat tf",
        f"    let mf := midStageFlat {arch.lt} ef",
        "    let h := hintsFn mf.toFn",
        "    (mf.sig, h, TFlat.ext mf.body)",
        "  let stage1 := tasks.map Task.get",
        "  let mut acc : List (SigEntry × Nat) := prefixAcc",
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
        "    let pfxExtNm := ns ++ `prefixExt",
        "    addCertDef pfxExtNm tys.listExtTy (Lean.toExpr prefixAcc) true",
        "    let mut prevExtE := Lean.mkConst pfxExtNm",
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


def render_prefix_cert(
    g: Any, t: TargetSpec, arch: ArchConfig, manifest_label: str
) -> str:
    """Render `<NativeName>/Cert.lean` chaining verified prefix `Segs` + tail `Seg*` shards."""
    pfx = t.prefix
    assert pfx is not None
    ns = t.native_ns(arch)
    pfx_ns = pfx.native_ns(arch)
    n_tail_segs = len(t.slices)
    n_pfx_shards = pfx.image_shards
    n_tail_groups = len(t.image_groups)
    total_shards = n_pfx_shards + n_tail_groups
    tail_segs_sym = f"{t.stem}{arch.arch_tag}TailSegs"
    segs_sym = f"{t.stem}{arch.arch_tag}Segs"
    cert_sym = f"{t.stem}{arch.arch_tag}Cert"
    fns_thm = f"{t.stem}{arch.arch_tag}_fns_eq"
    link_thm = f"{t.stem}{arch.arch_tag}_link"
    pfx_segs_ref = f"{pfx.native_name}.{pfx.stem}{arch.arch_tag}Segs"
    pfx_cert_ref = f"{pfx.native_name}.{pfx.stem}{arch.arch_tag}Cert"
    pfx_fns_ref = f"{pfx.native_name}.{pfx.stem}{arch.arch_tag}_fns_eq"
    pfx_flat_ref = f"{pfx.native_name}.{pfx.stem}Code_eq_flatten"

    seg_imps = [f"public import {ns}.Seg{i:02d}" for i in range(n_tail_segs)]
    group_decls: list[str] = []
    tail_g_names: list[str] = []
    for k, idxs in enumerate(t.image_groups):
        gi = n_pfx_shards + k
        tail_g_names.append(f"g{gi}")
        certs_l = [f"cert{i:02d}" for i in idxs]
        group_decls.append(
            f"@[expose] public noncomputable def g{gi} :"
            f" List (SegChunks {arch.targ} {arch.lt} [] 0 {t.max_bound}) :="
        )
        group_decls.extend(g.format_bracket_list("  ", certs_l, indent="  "))
        group_decls.append("")

    tail_segs_rhs = g.wrap_tokens("  ", tail_g_names, indent="  ", sep=" ++ ")
    ds_decls = [
        f"@[expose] public noncomputable def ds{n_pfx_shards + k} : _root_.Program :="
        f" chunksCode (SegChunks.allChunks g{n_pfx_shards + k})"
        for k in range(n_tail_groups)
    ]
    all_ds_refs = [pfx.ds_ref(j) for j in range(total_shards)]
    tail_ds_names = [f"ds{n_pfx_shards + k}" for k in range(n_tail_groups)]

    ds_list_lines = [
        f"    {cert_sym}.code =",
        *g.format_bracket_list("      ", all_ds_refs, indent="      ", close_ch="].flatten := by"),
    ]
    flat_simp_items: list[str] = []
    if n_tail_groups >= 2:
        flat_simp_items.extend(["SegChunks.allChunks_append", "SegChunks.chunksCode_append"])
    flat_simp_items.extend(
        [*tail_ds_names, "List.flatten_cons", "List.flatten_nil", "List.append_nil", "List.append_assoc"]
    )
    flat_simp_lines = g.format_bracket_list("  simp only ", flat_simp_items, indent="    ")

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
        *g.LICENSE_HEADER,
        "module",
        g._gen_comment(manifest_label),
        "",
        "public import LeanQbe.T.MainCertSegApi",
        f"public import {t.build_ns}.Flat",
        f"public import {pfx_ns}.Cert",
        *seg_imps,
        "import LeanQbe.T.FlatLemmas",
        "",
        "/-!",
        f"# Prefix-Reuse Whole-Module {arch.isa_title} `LinkedCert` (`{t.native_name}.Cert`)",
        "",
        f"Reuses `{pfx.native_name}`'s verified `{pfx.fn_count}`-fn prefix (`{pfx.seg_count}` shards,",
        f"`{n_pfx_shards}` `ds*` slices) and appends `{n_tail_segs}` tail `Seg*` shards into",
        f"`{cert_sym}` over all `{t.fn_count}` functions (`{total_shards}` total image shards).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open LeanQbe.T {arch.ns_prefix}",
        f"open {t.src_mod}",
        f"open {t.build_ns}",
        f"open {pfx.open_parent_ns(arch)}",
        "",
        *group_decls,
        f"@[expose] public noncomputable def {tail_segs_sym} :",
        f"    List (SegChunks {arch.targ} {arch.lt} [] 0 {t.max_bound}) :=",
        *tail_segs_rhs,
        "",
        f"@[expose] public noncomputable def {segs_sym} :",
        f"    List (SegChunks {arch.targ} {arch.lt} [] 0 {t.max_bound}) :=",
        f"  {pfx_segs_ref} ++ {tail_segs_sym}",
        "",
        f"public theorem {fns_thm} :",
        f"    {t.src_mod_sym}.fns = SegChunks.allFns {segs_sym} := by",
        f"  change {pfx.src_mod}.{pfx.src_mod_sym}.fns ++ {pfx.tail_src_sym}.fns =",
        f"    SegChunks.allFns ({pfx_segs_ref} ++ {tail_segs_sym})",
        f"  rw [SegChunks.allFns_append, {pfx_fns_ref}, ← {t.stem}FlatMod_fns_eq]",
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
        "  change chunksCode (SegChunks.allChunks",
        f"    ({pfx_segs_ref} ++ {tail_segs_sym})) = _",
        "  rw [SegChunks.allChunks_append, SegChunks.chunksCode_append]",
        f"  change {pfx_cert_ref}.code ++",
        f"    chunksCode (SegChunks.allChunks {tail_segs_sym}) = _",
        f"  rw [{pfx_flat_ref}]",
        f"  dsimp only [{tail_segs_sym}]",
        *flat_simp_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_prefix_meta(
    g: Any, t: TargetSpec, arch: ArchConfig, n_tail_sk_files: int, manifest_label: str
) -> str:
    """Render `<NativeName>/Meta.lean` merging prefix `Sk*` and tail `Sk*` shards."""
    pfx = t.prefix
    assert pfx is not None
    ns = t.native_ns(arch)
    pfx_ns = pfx.native_ns(arch)
    total_shards = pfx.image_shards + len(t.image_groups)
    sk_names = [pfx.sk_ref(j) for j in range(total_shards)]
    exp_lits = g.format_exports_lit(t.exports)
    meta_sym = f"{t.stem}Meta"

    pfx_sk_mods = (
        [f"{pfx_ns}.Meta"]
        if pfx.sk_files == 0
        else [f"{pfx_ns}.Sk{i}" for i in range(pfx.sk_files)]
    )
    priv_imps = [
        *(f"import {m}" for m in pfx_sk_mods),
        *(f"import {ns}.Sk{i}" for i in range(n_tail_sk_files)),
    ]
    meta_imps = [
        *(f"meta import {m}" for m in pfx_sk_mods),
        *(f"meta import {ns}.Sk{i}" for i in range(n_tail_sk_files)),
    ]

    if arch.key == "amd64":
        cmd = "x64_img_meta"
        tail_flag = "deferSorted" if t.x64_sort_shards > 0 else f"(sortSlices := {t.x64_sort_slices})"
    else:
        cmd = "arm64_img_meta"
        tail_flag = "allowDup"

    sk_lines = g.format_bracket_list(f"{cmd} {meta_sym} := ", sk_names, indent="  ")
    exp_lines = g.format_bracket_list(
        "  exports ", exp_lits, indent="    ", close_ch=f"] {tail_flag}"
    )
    if len(exp_lines[-1]) > g.MAX_LINE_LEN:
        exp_lines = [
            *g.format_bracket_list("  exports ", exp_lits, indent="    "),
            f"  {tail_flag}",
        ]

    lines = [
        *g.LICENSE_HEADER,
        "module",
        g._gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        *priv_imps,
        "meta import Lean",
        f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab",
        *meta_imps,
        "",
        "/-!",
        f"# Image Metadata & Label Table ({arch.dir_name} `{t.native_name}`, `{total_shards}` Shards)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        f"open {arch.ns_prefix}.AsmV2.ImageCheck",
        f"open {pfx.open_parent_ns(arch)}",
        "",
        *sk_lines,
        *exp_lines,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_prefix_enc_shard(
    g: Any,
    t: TargetSpec,
    arch: ArchConfig,
    file_idx: int,
    n_files: int,
    shard_idxs: tuple[int, ...],
    manifest_label: str,
) -> str:
    """Render Pass-2 encode shard `<NativeName>/Enc{file_idx}.lean` with prefix `ds*` support."""
    pfx = t.prefix
    assert pfx is not None
    ns = t.native_ns(arch)
    pfx_ns = pfx.native_ns(arch)
    cmd = "x64_encode_shard" if arch.key == "amd64" else "arm64_encode_shard"
    meta_sym = f"{t.stem}Meta"
    uses_pfx = any(j < pfx.image_shards for j in shard_idxs)
    uses_tail = any(j >= pfx.image_shards for j in shard_idxs)
    priv_imps = [f"import {arch.ns_prefix}.AsmV2.ImageCheckElab"]
    meta_imps = ["meta import Lean", f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab"]
    if uses_pfx:
        priv_imps.append(f"import {pfx_ns}.Cert")
        meta_imps.append(f"meta import {pfx_ns}.Cert")
    if uses_tail:
        priv_imps.append(f"import {ns}.Cert")
        meta_imps.append(f"meta import {ns}.Cert")
    priv_imps.append(f"import {ns}.Meta")
    meta_imps.append(f"meta import {ns}.Meta")

    open_lines = [f"open {arch.ns_prefix}.AsmV2.ImageCheck"]
    if uses_pfx:
        open_lines.append(f"open {pfx.open_parent_ns(arch)}")

    body = [f"{cmd} enc{j} := {pfx.ds_ref(j)} from {meta_sym} at {j}" for j in shard_idxs]
    lines = [
        *g.LICENSE_HEADER,
        "module",
        g._gen_comment(manifest_label),
        "",
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        *priv_imps,
        *meta_imps,
        "",
        "/-!",
        f"# Pass-2 Encode Shard {file_idx}/{n_files} ({arch.dir_name} `{t.native_name}`)",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {ns}",
        "",
        *open_lines,
        "",
        *body,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def render_prefix_chk_shard(
    g: Any,
    t: TargetSpec,
    arch: ArchConfig,
    file_idx: int,
    n_files: int,
    shard_idxs: tuple[int, ...],
    enc_file_of_shard: dict[int, int],
    manifest_label: str,
) -> str:
    """Render Pass-3 kernel validation shard `<NativeName>/Chk{file_idx}.lean` with prefix `ds*`."""
    pfx = t.prefix
    assert pfx is not None
    ns = t.native_ns(arch)
    pfx_ns = pfx.native_ns(arch)
    meta_sym = f"{t.stem}Meta"
    img_sym = f"{t.stem}Img"
    uses_pfx = any(j < pfx.image_shards for j in shard_idxs)
    uses_tail = any(j >= pfx.image_shards for j in shard_idxs)

    pub_imps = [
        f"public import {arch.ns_prefix}.AsmV2.ImageCheck",
        f"import {arch.ns_prefix}.AsmV2.ImageCheckElab",
    ]
    meta_imps = ["meta import Lean", f"meta import {arch.ns_prefix}.AsmV2.ImageCheckElab"]
    if uses_pfx:
        pub_imps.append(f"public import {pfx_ns}.Cert")
        meta_imps.append(f"meta import {pfx_ns}.Cert")
    if uses_tail:
        pub_imps.append(f"public import {ns}.Cert")
        meta_imps.append(f"meta import {ns}.Cert")
    pub_imps.append(f"public import {ns}.Meta")
    meta_imps.append(f"meta import {ns}.Meta")

    if arch.key == "amd64":
        used_enc_files = sorted({enc_file_of_shard[j] for j in shard_idxs})
        for ef in used_enc_files:
            pub_imps.append(f"public import {ns}.Enc{ef}")
            meta_imps.append(f"meta import {ns}.Enc{ef}")
    pub_imps.append(f"public import {ns}.Lit")
    meta_imps.append(f"meta import {ns}.Lit")

    open_lines = [f"open {arch.ns_prefix}.AsmV2.ImageCheck"]
    if uses_pfx:
        open_lines.append(f"open {pfx.open_parent_ns(arch)}")

    if arch.key == "amd64":
        doc_kind = "Kernel Validation"
        body: list[str] = []
        for j in shard_idxs:
            body.extend(
                g.wrap_tokens(
                    f"x64_check_shard chk{j} := ",
                    [pfx.ds_ref(j), f"with enc{j}", f"on {img_sym}", f"using {meta_sym}", f"at {j}"],
                    indent="  ",
                )
            )
    else:
        doc_kind = "Kernel Walk Validation"
        body = []
        for j in shard_idxs:
            body.extend(
                g.wrap_tokens(
                    f"arm64_walk_shard wk{j} := ",
                    [pfx.ds_ref(j), f"on {img_sym}", f"using {meta_sym}", f"at {j}"],
                    indent="  ",
                )
            )

    lines = [
        *g.LICENSE_HEADER,
        "module",
        g._gen_comment(manifest_label),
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
        *open_lines,
        "",
        *body,
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)


def _render_prefix_flatten_cases(g: Any, pfx: PrefixSpec, total_shards: int, thm_pfx: str) -> list[str]:
    rfl_tokens = ["rfl" if i + 1 == total_shards else "rfl |" for i in range(total_shards)]
    rcases_lines = g.wrap_tokens("  rcases hds with ", rfl_tokens, indent="    ")
    cases = [
        "  · t_kernel_rfl"
        if (pfx.sk_files == 0 and j < pfx.image_shards)
        else f"  · exact {pfx.thm_ref(thm_pfx, j)}"
        for j in range(total_shards)
    ]
    return [
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds",
        *rcases_lines,
        *cases,
    ]


def render_prefix_native_top_sharded(
    g: Any,
    t: TargetSpec,
    arch: ArchConfig,
    n_tail_sk_files: int,
    n_chk_files: int,
    manifest_label: str,
) -> str:
    """Render top-level `<NativeName>.lean` reusing prefix `ds*`/`Sk*` shards."""
    pfx = t.prefix
    assert pfx is not None
    ns = t.native_ns(arch)
    pfx_ns = pfx.native_ns(arch)
    total_shards = pfx.image_shards + len(t.image_groups)
    cert_sym = f"{t.stem}{arch.arch_tag}Cert"
    meta_sym = f"{t.stem}Meta"
    img_sym = f"{t.stem}Img"
    real_sym = f"{t.stem}Real"
    ds_names = [pfx.ds_ref(j) for j in range(total_shards)]
    exp_lits = g.format_exports_lit(t.exports)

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

    for i in range(pfx.sk_files):
        priv_imps.append(f"import {pfx_ns}.Sk{i}")
    for i in range(n_tail_sk_files):
        priv_imps.append(f"import {ns}.Sk{i}")
    for i in range(n_chk_files):
        priv_imps.append(f"import {ns}.Chk{i}")
    priv_imps.extend(["import LeanQbe.T.FlatLemmas", "import LeanQbe.T.Native.Std3Guard"])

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
    exp_list_lines = g.format_bracket_list("    ", exp_lits, indent="    ")

    if arch.key == "amd64":
        chk_names = [f"chk{j}" for j in range(total_shards)]
        chain_lines = [
            "open LeanQbe.T.Amd64.AsmV2.ImageCheck in",
            f"x64_chain_image {img_sym} := {cert_sym}.code",
            *g.format_bracket_list("  from ", ds_names, indent="    "),
            *g.format_bracket_list("  with ", chk_names, indent="    "),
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
            *_render_prefix_flatten_cases(g, pfx, total_shards, "noBareRel"),
        ]
        ok_lines = [
            f"public theorem {img_sym}_ok : ImageOk {img_sym}",
            *g.format_bracket_list("    ", exp_lits, indent="    ", close_ch="] :="),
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
        wk_names = [f"wk{j}" for j in range(total_shards)]
        chain_lines = [
            "open LeanQbe.T.Arm64.AsmV2.ImageCheck in",
            f"arm64_chain_image {img_sym} := {cert_sym}.code",
            *g.format_bracket_list("  from ", ds_names, indent="    "),
            *g.format_bracket_list("  with ", wk_names, indent="    "),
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
            *_render_prefix_flatten_cases(g, pfx, total_shards, "noLitAddr"),
        ]
        ok_lines = [
            f"public theorem {img_sym}_ok : ImageOk {img_sym}.image",
            *g.format_bracket_list("    ", exp_lits, indent="    ", close_ch="] :="),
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
        *g.LICENSE_HEADER,
        "module",
        g._gen_comment(manifest_label),
        "",
        *pub_imps,
        *priv_imps,
        *meta_imps,
        "",
        "/-!",
        f"# Closed Host-Free {arch.isa_title} `byteSem` Realization (`{t.native_name}`)",
        "",
        f"Zero `hbuild` hypotheses, `0` {other_arch} imports, `<= std3`, `0` `sorry`, `0` `unsafe`:",
        f"* `{cert_sym}`: prefix-reuse {arch.isa_title} `LinkedCert` over all `{t.fn_count}` fns",
        f"  (reusing `{pfx.native_name}`'s `{pfx.seg_count}` prefix shards + `{len(t.slices)}` tail).",
        f"* `{img_sym}`: kernel-validated relocation-free code image assembled from `{total_shards}`",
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
        f"open {pfx.open_parent_ns(arch)}",
        f"open {arch.ns_prefix} {arch.ns_prefix}.AsmV2 {arch.ns_prefix}.AsmV2.ImageCheck",
        f"open {arch.ns_prefix}.Native",
        "",
        *chain_lines,
        "",
        f"public theorem {t.stem}_abiClean : abiClean {cert_sym}.code = true := by",
        f"  rw [{t.stem}Code_eq_flatten]",
        "  refine abiClean_flatten fun ds hds => ?_",
        *_render_prefix_flatten_cases(g, pfx, total_shards, "abiClean"),
        "",
        *rel_lines,
        "",
        *ok_lines,
        "",
        *real_lines,
        "",
        f"#assert_std3 {real_sym}",
        *g._render_lifted_specs(t, arch),
        "",
        f"end {ns}",
        "",
    ]
    return "\n".join(lines)
