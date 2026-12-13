/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_solve_bytes_arisca_native
public import LeanQbe.T.ModuleLink
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.bv_solve_bytes_arisca_native
import LeanQbe.T.Wasm.GuestLinkKit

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
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink LeanQbe.T.Wasm.GuestLinkKit
open LeanQbe.T.LinkScc LeanQbe.T.ProofUtil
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

private theorem baNativeSpecTable_length : baNativeSpecTable.length = 116 := rfl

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

private theorem baNativeSpecTable_noExit : ∀ e ∈ baNativeSpecTable, e.noExit = true := by
  intro e he
  simp only [baNativeSpecTable, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with htake | rfl | rfl
  · exact baFullSpecTable_noExit e (List.mem_of_mem_take htake)
  · rfl
  · exact baFullSpecTable_noExit _ (List.mem_of_getElem? (i := 114) rfl)

public theorem baNativeEnv_noExit :
    ∀ f as bs xs m Q X X', baNativeEnv f as bs xs m Q X → baNativeEnv f as bs xs m Q X' :=
  Env.ofTable_noExit baNativeSpecTable_noExit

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

private theorem baFullEnv_le_baNativeEnv : baFullEnv.le baNativeEnv :=
  env_ofTable_sub baFullSpecTable_mem_baNative baNativeSpecTable_nodup

public theorem baNativeEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : baNativeSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → baNativeEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) baNativeSpecTable_nodup (hno xs m Q X h)

private theorem baNativeHostMod_fns_split :
    baNativeHostMod.fns = baHostMod.fns ++ [bvSolveBytesAriscaNativeFn] := rfl

private theorem baHostMod_names_disj :
    baHostMod.fns.all
      (fun f => f.name != "bv_solve_bytes_arisca_native" &&
        f.name != "arisca_wasm_solve_aig") = true := by
  decide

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
    ModuleOk (WasmSandboxEnvAny pkg.wm) pkg.topoMod :=
  wasm_guest_moduleOk_any_of_acyclic pkg.val_ok pkg.aux_zero pkg.topoMod
    (fun f hf => pkg.qm_eq ▸ pkg.sub_qm f hf) pkg.acyclic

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

private theorem baNativeEnv_wasm_row :
    ∀ xs m Q X,
      baNativeEnv "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X :=
  fun _ _ _ _ hsp =>
    let ⟨mb, ml, mc, R, hi, hp⟩ :=
      env_ofTable_elim_exact (e := fullSpecTable[47]'(by decide))
        (List.mem_of_getElem? (i := 115) rfl) baNativeSpecTable_nodup hsp
    ⟨mb, ml, mc, R, hi, hp⟩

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
    exact wasmI32x3GuestSpec_to_sandboxAny pkg.wf_mem pkg.wf_name pkg.has_mem pkg.wf_type
      (baNativeEnv_wasm_row xs m Q X hsp)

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

/-- Target-generic `LinkedCertScc` guest + `baNativeHostMod` `LinkedCert` composition theorem for
`"bv_solve_bytes_arisca_native"` (`0` ISA imports, `<= std3`). -/
private theorem linked_certScc_bv_arisca_native_fnSpec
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
      (hostCert.bound "bv_solve_bytes_arisca_native") 0 :=
  let _ := h8
  wasmHost_linkedCert_entry_fnSpec baNativeHostMod baNativeEnv "arisca_wasm_solve_aig"
    baNativeHostMod_ok rfl baNativeEnv_noExit baNativeEnv_wasm_row
    bvSolveBytesAriscaNativeFn_mem bvSolveBytesAriscaNativeSpec (baNativeEnv_row_at 114 _)
    (by rw [bvSolveBytesAriscaNativeFn_as]; simp [LegalTarget.legalSig, h64])
    (by rw [bvSolveBytesAriscaNativeFn_rs]; simp [LegalTarget.legalSig, h64])
    hostCert h k_h hc_h hu h32 h64
    (wasmGuest_certScc_fnSpec_core pkg.val_ok pkg.aux_zero
      (fun f hf => ⟨f, pkg.qm_eq ▸ pkg.sub_qm f hf, .inl rfl⟩)
      pkg.wf_mem pkg.wf_name pkg.has_mem pkg.wf_type pkg.mem_topo (.inl rfl)
      guestCert hacyc hbound hbound64 h k_g hc_g hu h32 h64)

end LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
