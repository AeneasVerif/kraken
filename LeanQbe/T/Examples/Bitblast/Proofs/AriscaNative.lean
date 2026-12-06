/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_solve_bytes_arisca_native
public import LeanQbe.T.ModuleLink
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_solve_bytes_arisca_native

/-!
# Target-Generic Closed Host + Wasm Guest Link (`Bitblast.Proofs.AriscaNative`)

Arch-neutral (`0` `Kissat` imports, `0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports,
`<= std3`, `0` `sorry`) module-level and machine-level verification for the unified native host
`baNativeHostMod` (`baHostMod` `114` fns + `bv_solve_bytes_arisca_native` `1` fn = `115` fns)
linked with any validated binary Wasm guest `pkg : AriscaWasmGuestPkg`:
1. `baNativeHostMod_ok : ModuleOk baNativeEnv baNativeHostMod` (reuses `baHostMod_ok` via
   `baFullEnv_le_baNativeEnv`, adding only `bv_solve_bytes_arisca_native_wp`).
2. `AriscaWasmGuestPkg`, `baClosedMod pkg := pkg.topoMod.link baNativeHostMod`,
   `baClosedEnv pkg`, and `baClosedMod_ok : ModuleOk (baClosedEnv pkg) (baClosedMod pkg)`
   (`externs = []`, `exits = []`).
3. Target-generic `linked_certScc_bv_arisca_native_fnSpec` composing any `LinkedCertScc` guest
   (`bound ≤ guestBound`) with any `LinkedCert` host on `baNativeHostMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Spec.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull

/-! ## 1. `baNativeSpecTable`, `baNativeEnv`, and `baNativeHostMod_ok` -/

/-- Specification row for the C0 native-ABI wrapper `bv_solve_bytes_arisca_native`. -/
@[expose] public def bvSolveBytesAriscaNativeEntry : SpecEntry :=
  ⟨"bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64],
    bvSolveBytesAriscaNativeSpec, true⟩

/-- Complete `116`-row specification table for `baNativeHostMod` (`115` defined + `1` extern). -/
@[expose] public def baNativeSpecTable : List SpecEntry :=
  baFullSpecTable.take 114 ++
    [bvSolveBytesAriscaNativeEntry, fullSpecTable[47]'(by decide)]

/-- Closed canonical `Env` for `baNativeHostMod`. -/
@[expose] public def baNativeEnv : Env :=
  Env.ofTable baNativeSpecTable

public theorem baNativeSpecTable_length : baNativeSpecTable.length = 116 := rfl

public theorem baNativeSpecTable_nodup : (baNativeSpecTable.map SpecEntry.name).Nodup := by
  show ([ "ar_rd32", "ar_next_word", "ar_aalloc", "u64_mul128", "ar_cmul", "ar_cadd", "ar_csub",
    "ar_cneg", "ar_cfrom_small", "ar_cpow2", "ar_pnum", "ar_pch", "ar_pvarint", "ar_parse_aig",
    "ar_parse_art_header_and_tables", "ar_mcmp", "ar_mhas_from", "ar_sigbit", "ar_msig",
    "ar_mvanish", "ar_munion", "ar_compact", "ar_sort_combine", "ar_gallop", "ar_merge_products",
    "ar_apply", "ar_add_q", "ar_build_sp0", "ar_load_rule", "ar_store_rule", "ar_build_R",
    "ar_ttsim", "ar_dzero", "ar_dlit", "ar_dmul", "ar_daxpy", "ar_dcanon", "ar_install_rule",
    "ar_mask6", "ar_do_gate", "ar_do_cone", "ar_setup_dynamic", "arisca_check_aig",
    "ar_check_main", "arisca_check_bytes", "arisca_full_solve_and_check_aig",
    "arisca_full_solve_and_check_bytes",
    "bv_read_u32", "bv_count_atoms", "bv_validate_node", "bv_validate",
    "bv_hash_pair", "bv_aig_init", "bv_mk_and", "bv_aig_not", "bv_aig_or", "bv_aig_xor",
    "bv_aig_beq", "bv_aig_ite", "bv_lits_mark", "bv_lits_release", "bv_lits_alloc",
    "bv_coi_mark", "bv_dec_len", "bv_lit_bytes", "bv_write_dec", "bv_write_lit",
    "bv_write_dimacs_hdr", "bv_write_clause_end", "bv_dimacs_write",
    "bv_slice_ok", "bv_blast_extract", "bv_blast_append", "bv_blast_not",
    "bv_blast_bin_bitwise", "bv_blast_and", "bv_blast_or", "bv_blast_xor",
    "bv_full_adder_carry", "bv_blast_add", "bv_blast_eq", "bv_blast_ult", "bv_blast_get_lsb_d",
    "bv_copy_lits", "bv_blast_replicate", "bv_blast_rotl", "bv_blast_rotr",
    "bv_blast_ashrc", "bv_blast_reverse", "bv_blast_shift_var", "bv_blast_shl",
    "bv_blast_ushr", "bv_blast_ashr", "bv_blast_mul", "bv_blast_clz",
    "bv_blast_ite_into", "bv_blast_ite_slice", "bv_blast_sub_with_borrow",
    "bv_blast_udiv_umod", "bv_blast_udiv", "bv_blast_umod", "bv_blast_add_into",
    "bv_blast_cpop_layer", "bv_blast_cpop",
    "bv_eval_ops_core", "bv_eval_ops_shift_mul", "bv_eval_ops_div_cpop",
    "bv_eval_node", "bv_eval_program", "bv_init_workspace",
    "bv_check_miter_root", "bv_eval_miter_with_retry", "bv_fill_miter_olit",
    "bv_solve_bytes_arisca", "bv_solve_bytes_arisca_native",
    "arisca_wasm_solve_aig" ] : List String).Nodup
  decide

public theorem baNativeSpecTable_noExit : ∀ e ∈ baNativeSpecTable, e.noExit = true := by
  intro e he
  simp only [baNativeSpecTable, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with htake | rfl | rfl
  · exact baFullSpecTable_noExit e (List.mem_of_mem_take htake)
  · rfl
  · exact baFullSpecTable_noExit _ (List.mem_of_getElem? (i := 114) rfl)

public theorem baNativeEnv_noExit :
    ∀ f as bs xs m Q X X', baNativeEnv f as bs xs m Q X → baNativeEnv f as bs xs m Q X' :=
  Env.ofTable_noExit baNativeSpecTable_noExit

private theorem env_ofTable_sub {t1 t2 : List SpecEntry}
    (hsub : ∀ e ∈ t1, e ∈ t2) (hnd2 : (t2.map SpecEntry.name).Nodup) :
    (Env.ofTable t1).le (Env.ofTable t2) := by
  intro f as bs xs m Q X h
  induction t1 with
  | nil => exact h.elim
  | cons e es ih =>
    rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, hrest⟩
    · exact Env.ofTable_of_mem (hsub e List.mem_cons_self) hnd2 heff
    · exact ih (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hrest

private theorem baFullSpecTable_mem_baNative (e : SpecEntry) (he : e ∈ baFullSpecTable) :
    e ∈ baNativeSpecTable := by
  have hlen : baFullSpecTable.length = 115 := baFullSpecTable_length
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  by_cases hlt : i < 114
  · refine List.mem_append_left _ ?_
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
  · have hi114 : i = 114 := by omega
    subst hi114
    refine List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

public theorem baFullEnv_le_baNativeEnv : baFullEnv.le baNativeEnv :=
  env_ofTable_sub baFullSpecTable_mem_baNative baNativeSpecTable_nodup

public theorem baNativeEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : baNativeSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → baNativeEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) baNativeSpecTable_nodup (hno xs m Q X h)

private theorem env_ofTable_not_mem {tbl : List SpecEntry} {f : Sym}
    (hf : f ∉ tbl.map SpecEntry.name) {as bs xs m Q X} :
    Env.ofTable tbl f as bs xs m Q X → False := by
  induction tbl with
  | nil => exact False.elim
  | cons _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    intro h
    rcases h with ⟨h', _⟩ | ⟨_, hrest⟩
    · exact absurd h'.1.symm hf.1
    · exact ih hf.2 hrest

private theorem env_ofTable_inv {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl e.name as bs xs m Q X) :
    ∃ (ha : e.as = as) (hb : e.rs = bs), e.cast ha hb xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨⟨_, ha, hb⟩, hc⟩ | ⟨_, hrest⟩
      · exact ⟨ha, hb, hc⟩
      · exact False.elim (env_ofTable_not_mem hnd.1 hrest)
    · rcases h with ⟨⟨hn, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd (hn ▸ List.mem_map_of_mem hmem) hnd.1
      · exact ih hmem hnd.2 hrest

private theorem baNativeHostMod_fns_split :
    baNativeHostMod.fns = baHostMod.fns ++ [bvSolveBytesAriscaNativeFn] := rfl

private theorem baHostMod_names_disj :
    baHostMod.fns.all
      (fun f => f.name != "bv_solve_bytes_arisca_native" &&
        f.name != "arisca_wasm_solve_aig") = true := by
  decide

private theorem env_ofTable_append :
    ∀ {t1 t2 : List SpecEntry} {f as bs xs m Q X},
      Env.ofTable (t1 ++ t2) f as bs xs m Q X →
      Env.ofTable t1 f as bs xs m Q X ∨ Env.ofTable t2 f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => Or.inr h
  | _ :: _, _, _, _, _, _, _, _, _, Or.inl h => Or.inl (Or.inl h)
  | _ :: _, _, _, _, _, _, _, _, _, Or.inr ⟨h1, h2⟩ =>
    match env_ofTable_append h2 with
    | Or.inl h => Or.inl (Or.inr ⟨h1, h⟩)
    | Or.inr h => Or.inr h

private theorem baNativeEnv_host_to_full {fn : Fn} (hfn : fn ∈ baHostMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : baNativeEnv fn.name fn.as fn.rs xs m Q X) :
    baFullEnv fn.name fn.as fn.rs xs m Q X := by
  have hall := (List.all_eq_true.mp baHostMod_names_disj) fn hfn
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hall
  have h47 : (fullSpecTable[47]'(by decide)).name = "arisca_wasm_solve_aig" := rfl
  have hnotTail : fn.name ∉
      ([bvSolveBytesAriscaNativeEntry, fullSpecTable[47]'(by decide)] :
        List SpecEntry).map SpecEntry.name := by
    simp [bvSolveBytesAriscaNativeEntry, h47, hall.1, hall.2]
  have htake : Env.ofTable (baFullSpecTable.take 114) fn.name fn.as fn.rs xs m Q X := by
    have ha := env_ofTable_append (t1 := baFullSpecTable.take 114)
      (t2 := [bvSolveBytesAriscaNativeEntry, fullSpecTable[47]'(by decide)]) h
    rcases ha with h1 | h2
    · exact h1
    · exact False.elim (env_ofTable_not_mem hnotTail h2)
  exact env_ofTable_sub (fun e he => List.mem_of_mem_take he) baFullSpecTable_nodup
    fn.name fn.as fn.rs xs m Q X htake

/-- Closed `ModuleOk` for `baNativeHostMod` (`115` defined fns + `wasmGuestExtern`) against
`baNativeEnv`, reusing `baHostMod_ok` and adding `bv_solve_bytes_arisca_native_wp`. -/
public theorem baNativeHostMod_ok : ModuleOk baNativeEnv baNativeHostMod := by
  refine Module.moduleOk_of_checkAcyclic baNativeHostMod_checkAcyclic baNativeHostMod_wf ?_
  intro fn hfn xs m Q X hsp
  rw [baNativeHostMod_fns_split, List.mem_append] at hfn
  rcases hfn with hHost | hNat
  · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hHost
    have hfnOk := baHostMod_ok.fnsOk pre fn post hsplit
    have hwpFull := hfnOk.2.2 xs m Q X (baNativeEnv_host_to_full hHost hsp)
    exact wp_env_agree_of_callsOk
      (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hfnOk.2.1 (fun g as bs _ ys m' P' E' hg => baFullEnv_le_baNativeEnv g as bs ys m' P' E' hg)
      m hwpFull
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNat
    subst hNat
    have hsp' : Env.ofTable baNativeSpecTable bvSolveBytesAriscaNativeEntry.name
        bvSolveBytesAriscaNativeFn.as bvSolveBytesAriscaNativeFn.rs xs m Q X := hsp
    obtain ⟨ha, hb, hcast⟩ := env_ofTable_inv (e := bvSolveBytesAriscaNativeEntry)
      (List.mem_of_getElem? (i := 114) rfl) baNativeSpecTable_nodup hsp'
    have hbv_sp : bvSolveBytesAriscaNativeSpec xs m Q (fun _ _ _ _ => False) := by
      simpa [bvSolveBytesAriscaNativeEntry, SpecEntry.cast, SpecEntry.eff] using hcast
    have hBv : baNativeEnv.Has "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec :=
      fun xs' m' Q' X' h' =>
        baFullEnv_le_baNativeEnv _ _ _ xs' m' Q' X'
          (baFullEnv_row_at 113 _ rfl (fun _ _ _ _ hs => hs) xs' m' Q' X' h')
    exact wp_mono (fun _ _ h => h) (fun _ _ _ _ hx => False.elim hx) _ _
      (bv_solve_bytes_arisca_native_wp baNativeEnv hBv xs m Q (fun _ _ _ _ => False) hbv_sp)

/-! ## 2. Validated Binary Wasm Guest Package & Closed `baClosedMod` Link -/

/-- Validated binary `.wasm` guest package exporting `"arisca_wasm_solve_aig"` cleanly lowered in
an acyclic topological ordering `topoMod` whose function names are disjoint from
`baNativeHostMod`. Any materialized Wasm guest (`pr-e4a-wasm-cert` or test fixture) plugs directly
into this structure. -/
public structure AriscaWasmGuestPkg where
  wm : WModule
  qm : Module
  topoMod : Module
  val_ok : validateModule wm = true
  aux_zero : wm.auxBytes = 0
  qm_eq : qm = lowerModule wm
  sub_qm : ∀ f ∈ topoMod.fns, f ∈ qm.fns
  acyclic : topoMod.checkAcyclic = true
  externs_nil : topoMod.externs = []
  exits_nil : topoMod.exits = []
  wf : WFunc
  wf_mem : wf ∈ wm.funcs
  wf_name : wf.name = "arisca_wasm_solve_aig"
  has_mem : wm.memory.isSome = true
  wf_type : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩
  mem_topo : lowerFn wm wf ∈ topoMod.fns
  disj_host : ∀ nm ∈ baNativeHostMod.fns.map Fn.name, nm ∉ topoMod.names

/-- Construct `AriscaWasmGuestPkg` from a validated `decodeNormalizeAndLowerWasm` result. -/
public def AriscaWasmGuestPkg.ofDecoded
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module} (topoMod : Module)
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (sub_qm : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (acyclic : topoMod.checkAcyclic = true)
    (externs_nil : topoMod.externs = [])
    (exits_nil : topoMod.exits = [])
    (wf : WFunc) (wf_mem : wf ∈ wm.funcs) (wf_name : wf.name = "arisca_wasm_solve_aig")
    (has_mem : wm.memory.isSome = true)
    (wf_type : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (mem_topo : lowerFn wm wf ∈ topoMod.fns)
    (disj_host : ∀ nm ∈ baNativeHostMod.fns.map Fn.name, nm ∉ topoMod.names) :
    AriscaWasmGuestPkg where
  wm := wm
  qm := qm
  topoMod := topoMod
  val_ok := (decodeNormalizeAndLowerWasm_ok hdec).1
  aux_zero := haux
  qm_eq := (decodeNormalizeAndLowerWasm_ok hdec).2
  sub_qm := sub_qm
  acyclic := acyclic
  externs_nil := externs_nil
  exits_nil := exits_nil
  wf := wf
  wf_mem := wf_mem
  wf_name := wf_name
  has_mem := has_mem
  wf_type := wf_type
  mem_topo := mem_topo
  disj_host := disj_host

/-- Universal acyclic `ModuleOk` for `pkg.topoMod` against `WasmSandboxEnvAny pkg.wm`. -/
public theorem guestMod_moduleOk (pkg : AriscaWasmGuestPkg) :
    ModuleOk (WasmSandboxEnvAny pkg.wm) pkg.topoMod := by
  have hval : validateModule pkg.wm = true := pkg.val_ok
  have hqm : pkg.qm = lowerModule pkg.wm := pkg.qm_eq
  have hsubW : ∀ f ∈ pkg.topoMod.fns, f ∈ (lowerModule pkg.wm).fns := fun f hf =>
    hqm ▸ pkg.sub_qm f hf
  refine Module.moduleOk_of_checkAcyclic pkg.acyclic
    (fun fn hfn => lowerModule_wf pkg.wm fn (hsubW fn hfn)) ?_
  intro fn hfn xs m Q X ⟨i, hi⟩
  have hwp :=
    ((lowerModule_moduleSccOk hval pkg.aux_zero (fun _ _ _ _ _ _ _ => False)).fnsOk fn
      (hsubW fn hfn)).2.2 (0, i) xs m Q X hi
  refine wp_env_mono (fun g as' bs' xs' m' Q' X' hg => ?_) _ m hwp
  rcases hg with ⟨_, j, _, _, hG⟩ | ⟨_, hfalse⟩
  · exact ⟨j.2, hG⟩
  · exact False.elim hfalse

/-- Closed linked module concatenating `pkg.topoMod` (`externs = []`) and `baNativeHostMod`. -/
@[expose] public def baClosedMod (pkg : AriscaWasmGuestPkg) : Module :=
  pkg.topoMod.link baNativeHostMod

/-- Signature-disjoint closed linked environment for `baClosedMod pkg`. -/
@[expose] public def baClosedEnv (pkg : AriscaWasmGuestPkg) : Env :=
  Env.linkUnion pkg.topoMod (WasmSandboxEnvAny pkg.wm) baNativeHostMod baNativeEnv

public theorem baClosedMod_externs (pkg : AriscaWasmGuestPkg) :
    (baClosedMod pkg).externs = [] :=
  pkg.externs_nil

public theorem baClosedMod_exits (pkg : AriscaWasmGuestPkg) :
    (baClosedMod pkg).exits = [] :=
  rfl

private theorem wasm_tup2_ndrec {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).1 = v0) ∧
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

private theorem wasm_post_cast {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {ft : WFuncTy} (hft : ft = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel ft.results R ys m' → (hb ▸ Q) ys m' := by
  subst hft
  intro ys hwp
  exact hpost ys m' hwp

private theorem wasmSolveAigSpec_to_sandbox {wm : WModule} {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    {X : XPost} (hsp : wasmSolveAigSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnv wm xs.2.1.toNat "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, aigOff, artOff, maxArt, u⟩
  cases u
  rcases hsp with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hasEq : wasmAbiParams ((wm.types[wf.typeIdx]?).getD {}) = [i64, i64, i32, i32, i32] := by
    dsimp only [wasmAbiParams]; rw [hft]; rfl
  have hrsEq : wasmAbiResults ((wm.types[wf.typeIdx]?).getD {}) = [i32, i64, i32] := by
    dsimp only [wasmAbiResults]; rw [hft]; rfl
  have hcast := wasm_tup2_ndrec (as := [i32, i32, i32])
    (bs := ((wm.types[wf.typeIdx]?).getD {}).params.map WValTy.toTy)
    hasEq.symm vmCtx fuel (aigOff, artOff, maxArt, ())
  refine ⟨wf, hwf, hasEq.symm, hrsEq.symm, hname.symm,
    le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, hmem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, hmem] at hwp
    exact wasm_post_cast hft hrsEq.symm hpost ys hwp

private theorem wasmSolveAigSpec_to_sandboxAny {wm : WModule} {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    {X : XPost} (hsp : wasmSolveAigSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnvAny wm "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q X :=
  ⟨xs.2.1.toNat, wasmSolveAigSpec_to_sandbox hwf hname hmem hft hsp⟩

/-- Complete closed `ModuleOk` for `baClosedMod pkg` (`externs = []`, `exits = []`). -/
public theorem baClosedMod_ok (pkg : AriscaWasmGuestPkg) :
    ModuleOk (baClosedEnv pkg) (baClosedMod pkg) := by
  refine ModuleOk.link (guestMod_moduleOk pkg) baNativeHostMod_ok pkg.exits_nil rfl
    pkg.disj_host ?_ ?_
  · intro s hs
    simp only [baNativeHostMod, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    subst hs
    have hsig : wasmGuestExtern.sig = (lowerFn pkg.wm pkg.wf).sig := by
      dsimp only [wasmGuestExtern, Extern.sig, Fn.sig, lowerFn, wasmAbiParams, wasmAbiResults]
      rw [pkg.wf_name, pkg.wf_type]; rfl
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem pkg.mem_topo)
  · intro e he xs m Q X hsp
    simp only [baNativeHostMod, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    have hsp' : Env.ofTable baNativeSpecTable (fullSpecTable[47]'(by decide)).name
        wasmGuestExtern.as wasmGuestExtern.rs xs m Q X := hsp
    obtain ⟨ha, hb, hcast⟩ := env_ofTable_inv (e := fullSpecTable[47]'(by decide))
      (List.mem_of_getElem? (i := 115) rfl) baNativeSpecTable_nodup hsp'
    have hspec : wasmSolveAigSpec xs m Q (fun _ _ _ _ => False) := by
      have ha' : ha = rfl := Subsingleton.elim _ _
      have hb' : hb = rfl := Subsingleton.elim _ _
      subst ha'; subst hb'
      exact hcast
    exact wasmSolveAigSpec_to_sandboxAny pkg.wf_mem pkg.wf_name pkg.has_mem pkg.wf_type hspec

/-- Soundness entry helper for `LeanQbe.T.Examples.Native.AriscaWasm`:
`bvSolveBytesAriscaNativeSpec` embeds directly into `baClosedEnv pkg`. -/
public theorem baClosedEnv_bvSolveBytesAriscaNative_of_spec (pkg : AriscaWasmGuestPkg)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bvSolveBytesAriscaNativeSpec xs m Q X) :
    baClosedEnv pkg "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64]
      xs m Q X := by
  have hsig : ("bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      baNativeHostMod.fns.map Fn.sig := by
    have hm : bvSolveBytesAriscaNativeFn.sig ∈ baNativeHostMod.fns.map Fn.sig :=
      List.mem_map_of_mem bvSolveBytesAriscaNativeFn_mem
    simpa only [Fn.sig, bvSolveBytesAriscaNativeFn_name, bvSolveBytesAriscaNativeFn_as,
      bvSolveBytesAriscaNativeFn_rs] using hm
  exact Env.linkUnion_inr hsig (baNativeEnv_row_at 114 _ rfl (fun _ _ _ _ hs => hs) xs m Q X h)

/-! ## 3. Target-Generic `LinkedCertScc` Guest + `baNativeHostMod` Composition (`0` ISA Imports) -/

private def isBasicTy : Ty → Bool
  | .bool => true
  | .bits 8 => true
  | .bits 32 => true
  | .bits 64 => true
  | _ => false

private theorem legalSig_eq_basic {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∀ ts : List Ty, ts.all isBasicTy = true → lt.legalSig ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨ht, hts⟩
    have ih := legalSig_eq_basic h8 h32 h64 ts hts
    cases t with
    | bool => dsimp only [LegalTarget.legalSig, LegalTarget.legalTys]; rw [ih]; rfl
    | bits n =>
      have hn : n = 8 ∨ n = 32 ∨ n = 64 := by
        dsimp only [isBasicTy] at ht
        split at ht <;> simp_all
      rcases hn with rfl | rfl | rfl
      · dsimp only [LegalTarget.legalSig]; rw [h8, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h32, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h64, ih]; rfl
    | float _ => simp [isBasicTy] at ht
    | pair _ _ => simp [isBasicTy] at ht

private theorem wasmSolveAig_fnSpec_to_baNativeLegalEnv {T : Target} {lt : LegalTarget}
    {h : T.mach.Host} {guestBound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0) :
    ∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
      T.FnSpec h p.1.1
        (legalEnv lt (Env.ofModule baNativeHostMod baNativeEnv) p.1.1 p.1.2.1 p.1.2.2)
        p.2 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [wasmGuestExtern, Extern.sig]
  refine Target.FnSpec.of_spec T hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨_, hfull⟩⟩
  have h115 : baNativeSpecTable[115]? = some (fullSpecTable[47]'(by decide)) := rfl
  obtain ⟨ha_eq, hb_eq, hcast⟩ :=
    env_ofTable_inv (List.mem_of_getElem? h115) baNativeSpecTable_nodup hfull
  dsimp only [SpecEntry.cast] at hcast
  have ha_eq' : [i64, i64, i32, i32, i32] = as₀ := ha_eq
  have hb_eq' : [i32, i64, i32] = bs₀ := hb_eq
  subst ha_eq'; subst hb_eq'
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_basic h8 h32 h64 _ (by decide)
  have hc_in := encodeTup_eq_cast_of_legalSig_eq hasL xs₀
  rw [hc_in, cast_cast, cast_eq] at hxs₀
  subst hxs₀
  rcases hcast with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hwp => ?_⟩
  have hq := hQ₀ (cast (congrArg (Tup Val) hbsL.symm) ys) m' ⟨ys, ?_, hpost ys m' hwp⟩
  · simpa only [cast_cast, cast_eq] using hq
  · have hc_out := encodeTup_eq_cast_of_legalSig_eq hbsL ys
    rw [hc_out]

private theorem baNativeEnv_entry_fnSpec {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {bound : Nat} (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hf : T.FnSpec h "bv_solve_bytes_arisca_native"
      (legalEnv lt (Env.ofModule baNativeHostMod baNativeEnv)
        "bv_solve_bytes_arisca_native" (lt.legalSig [i64, i64, i64, i64, i64, i64])
        (lt.legalSig [i64])) bound 0) :
    T.FnSpec h "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec bound 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_eq_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] := legalSig_eq_basic h8 h32 h64 _ (by decide)
  have hmem : ("bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      baNativeHostMod.sigs := by
    rw [Module.sigs]
    have hsig : ("bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]) =
        bvSolveBytesAriscaNativeFn.sig := by
      simp [Fn.sig, bvSolveBytesAriscaNativeFn_name, bvSolveBytesAriscaNativeFn_as,
        bvSolveBytesAriscaNativeFn_rs]
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem bvSolveBytesAriscaNativeFn_mem)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hasL hbsL hmem
    (fun args m Q X X' hp => baNativeEnv_noExit _ _ _ args m Q X X' hp) hf
  exact Target.FnSpec.of_spec T hsrc (baNativeEnv_row_at 114 _)

private theorem env_cast_sig {Γ : LeanQbe.T.Env} {nm : Sym} {as as' bs bs' : List Ty}
    (ha : as' = as) (hb : bs' = bs) {xs : Tup Val as'} {m : Mem 64} {Q : Post bs'} {X : XPost}
    (h : Γ nm as' bs' xs m Q X) : Γ nm as bs (ha ▸ xs) m (hb ▸ Q) X := by
  subst ha; subst hb; exact h

/-- Target-generic `LinkedCertScc` guest + `baNativeHostMod` `LinkedCert` composition theorem for
`"bv_solve_bytes_arisca_native"` (`0` ISA imports, `<= std3`). -/
public theorem linked_certScc_bv_arisca_native_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    (pkg : AriscaWasmGuestPkg)
    (guestCert : LinkedCertScc T L lt hcl pkg.topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl baNativeHostMod [(wasmGuestExtern.sig, guestBound)] []
      0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "bv_solve_bytes_arisca_native" ∧
    T.FnSpec h "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec
      (hostCert.bound "bv_solve_bytes_arisca_native") 0 := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  have hmemScc : lowerFn pkg.wm pkg.wf ∈ sccChunksFns guestCert.chunks :=
    guestCert.fns_eq ▸ pkg.mem_topo
  have hex : ∃ c ∈ guestCert.chunks, lowerFn pkg.wm pkg.wf ∈ c.fns := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        lowerFn pkg.wm pkg.wf ∈ sccChunksFns cs → ∃ c ∈ cs, lowerFn pkg.wm pkg.wf ∈ c.fns := by
      intro cs hcs
      induction cs with
      | nil => simp [sccChunksFns] at hcs
      | cons c rest ih =>
        dsimp only [sccChunksFns] at hcs
        rcases List.mem_append.mp hcs with h1 | h2
        · exact ⟨c, List.mem_cons_self, h1⟩
        · obtain ⟨c', hc', hf'⟩ := ih h2
          exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
    exact aux guestCert.chunks hmemScc
  obtain ⟨cEntry, hcEntry, hfEntry⟩ := hex
  have hbeq :
      guestCert.bound "arisca_wasm_solve_aig" = cEntry.bound "arisca_wasm_solve_aig" := by
    have hnmMem : "arisca_wasm_solve_aig" ∈ cEntry.fns.map Fn.name := by
      rw [← pkg.wf_name]; exact List.mem_map_of_mem hfEntry
    exact guestCert.bound_eq_chunk hcEntry hnmMem
  rw [hbeq] at hbound
  have hval : validateModule pkg.wm = true := pkg.val_ok
  have hqm : pkg.qm = lowerModule pkg.wm := pkg.qm_eq
  have hsubW : ∀ f ∈ sccChunksFns guestCert.chunks, f ∈ (lowerModule pkg.wm).fns := fun f hf =>
    hqm ▸ pkg.sub_qm f (guestCert.fns_eq ▸ hf)
  have hwfQ : ∀ f ∈ sccChunksFns guestCert.chunks, f.Wf := fun f hf =>
    lowerModule_wf pkg.wm f (hsubW f hf)
  have hsuppQ : ∀ f ∈ sccChunksFns guestCert.chunks,
      (f.earlyOpt).body.supportsSource lt = true := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        (∀ c ∈ cs, ∃ cc, c = .acyc cc) →
        ∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true := by
      intro cs hcs f hf
      induction cs with
      | nil => simp [sccChunksFns] at hf
      | cons c rest ih =>
        obtain ⟨cc, rfl⟩ := hcs c List.mem_cons_self
        dsimp only [sccChunksFns, Chunk.fns] at hf
        rcases List.mem_append.mp hf with h1 | h2
        · exact cc.compiled.supportsSource f h1
        · exact ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) h2
    exact aux guestCert.chunks hacyc
  have hnd' :
      ((sccChunksFns guestCert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup :=
    by simpa only [List.map_nil, List.append_nil] using hnd
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False) guestCert.chunks
    k_g hc_g hu hp.1 guestCert.callsCheck hnd' hwfQ hsuppQ
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) cEntry hcEntry (lowerFn pkg.wm pkg.wf)
    hfEntry
  have hftEq : (lowerFn pkg.wm pkg.wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn pkg.wm pkg.wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [pkg.wf_type]; exact ⟨rfl, rfl⟩
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_basic h8 h32 h64 _ (by decide)
  have hle_sem := wasmSandboxEnv_le_semChunks hval pkg.aux_zero guestCert.chunks []
    (fun _ _ _ _ _ _ _ => False) hacyc guestCert.callsCheck hsubW
    (fun _ _ _ _ _ _ _ _ h0 => nomatch h0.1)
  have hguestRaw : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec
      (cEntry.bound "arisca_wasm_solve_aig") 0 := by
    have hspG := hres.2
    have hnmG : (lowerFn pkg.wm pkg.wf).name = "arisca_wasm_solve_aig" := pkg.wf_name
    rw [hnmG, hftEq.1, hftEq.2, hasL, hbsL] at hspG
    refine Target.FnSpec.of_spec T hspG ?_
    rintro xs m Q X hsp
    have hsb := wasmSolveAigSpec_to_sandbox pkg.wf_mem pkg.wf_name pkg.has_mem pkg.wf_type
      (X := fun _ _ _ _ => False)
      (by rcases hsp with ⟨mb, ml, mc, R, hi, hp'⟩; exact ⟨mb, ml, mc, R, hi, hp'⟩)
    have hsigMem : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        (sccChunksFns guestCert.chunks).map Fn.sig ++ [] := by
      rw [List.append_nil]
      have hsigEq : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) =
          (lowerFn pkg.wm pkg.wf).sig := by simp [Fn.sig, hnmG, hftEq.1, hftEq.2]
      rw [hsigEq]
      exact List.mem_map_of_mem hmemScc
    have hsem := hle_sem xs.2.1.toNat _ _ _ xs m Q (fun _ _ _ _ => False) ⟨hsigMem, hsb⟩
    refine ⟨[i64, i64, i32, i32, i32], [i32, i64, i32], hasL, hbsL, xs, Q,
      (fun _ _ _ _ => False), ?_, ?_, ?_, ?_⟩
    · have hc := encodeTup_eq_cast_of_legalSig_eq hasL xs
      rw [hc, cast_cast, cast_eq]
    · rintro ys m' ⟨xs', hxs', hq⟩
      have hc := encodeTup_eq_cast_of_legalSig_eq hbsL xs'
      rw [hc] at hxs'
      subst hxs'
      simpa only [cast_cast, cast_eq] using hq
    · rintro _ _ _ _ ⟨_, _, _, _, hx⟩
      exact False.elim hx
    · refine ⟨hnmG.symm, hftEq.1.symm, hftEq.2.symm, ?_⟩
      exact env_cast_sig hftEq.1.symm hftEq.2.symm (by rw [hnmG]; exact hsem)
  have hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0 :=
    Target.FnSpec.mono_stack T hguestRaw hbound hbound64
  have hextU :
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
        ∀ q ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 ∉ baNativeHostMod.fns.map Fn.name) := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq _; simp at hp hq; subst hp; subst hq; rfl
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only [wasmGuestExtern, Extern.sig]; decide
  have hextH := wasmSolveAig_fnSpec_to_baNativeLegalEnv h8 h32 h64 hguest
  have hwpAll : ∀ f ∈ baNativeHostMod.fns, ∀ xs m Q X,
      baNativeEnv f.name f.as f.rs xs m Q X → Func.wp baNativeEnv f.body xs m Q X := by
    intro f hf xs m Q X hsp
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
    exact (baNativeHostMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X hsp
  have hBv := hostCert.fnSpec h baNativeEnv k_h hc_h hu baNativeHostMod_checkAcyclic
    baNativeHostMod_wf hwpAll hextH hextU (fun _ hx => nomatch hx) bvSolveBytesAriscaNativeFn_mem
  rw [bvSolveBytesAriscaNativeFn_name, bvSolveBytesAriscaNativeFn_as,
    bvSolveBytesAriscaNativeFn_rs] at hBv
  exact ⟨hBv.1, baNativeEnv_entry_fnSpec h8 h32 h64 hBv.2⟩

end LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
