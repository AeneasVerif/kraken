/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertBinaryHost
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.InlinePlanSeg
public import LeanQbe.T.Wasm.BulkSafety
public import LeanQbe.T.Examples.Kissat.Build.Inl.Full
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
import LeanQbe.T.Wasm.GuestLinkKit
import LeanQbe.T.AbiLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertInlineProof
import LeanQbe.T.Wasm.Safety

/-!
# Architecture-Neutral Linked Host/Wasm-Guest Verification Bridge (`Vibesat.Link.Common`)

Connects `Vibesat.Proofs.Full.vibesatHostModule_ok`, `Kissat.Build.Inl.Full` (`Float64..Walk`),
`Wasm.Safety.wasm_preserves_host_mem`, `MainCertSeg.LinkedCert.fnSpec_inlinePlan`, and
`MainLinkScc.linkChunks_fnSpec` (`0` ISA imports, `<= std3`, `M4`-clean) into:
* `vibesatHostInlMod` & leaf/tail split aligned with `Kissat.Build.{Amd64,Arm64}.Full`,
* `vibesat_linked_fnSpec`, `vibesat_linked_scc_chunks_fnSpec`, `vibesat_linked_certScc_fnSpec`,
* `vibesat_closed_linked_fnSpec`, and generic `ArchKissatAbi` Kraken `Eventually` lifts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Link.Common

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.Wasm.GuestLinkKit
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proofs.Full

/-! ## 1. External Guest Signature, Legalization, and Plan-Inlined Host Split -/

/-- Wasm ABI signature of `vibesat_wasm_xorgauss`. -/
@[expose] public def vibesatWasmExtSig : SigEntry :=
  XorGaussWasm.vibesat_wasm_extern.sig

/-- Frozen Kissat leaf segments (`Float64..Walk`, excluding `Search.inl.seg`). -/
@[expose] public noncomputable def vibesatLeafSegs : List InlSeg :=
  allSegs.dropLast

/-- Plan-inlined `449` Kissat leaf functions matching `allSegChunks.dropLast`. -/
@[expose] public noncomputable def vibesatLeafInlFns : List Fn :=
  InlSeg.allFns vibesatLeafSegs

/-- Source tail functions (`(XorGaussWasm.fns ++ Cardinality.fns) ++ Search.fns`, `25` fns). -/
@[expose] public def vibesatTailSrcFns : List Fn :=
  (XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns

/-- Intra-tail inline plan matching `Vibesat.Link.TailInl.tailPlan`. -/
@[expose] public def vibesatTailPlan : InlPlan :=
  [("vibesat_search_m6", ["vibesat_simplify_m6"]),
   ("vibesat_solve_bytes", ["vibesat_solve_bytes_wasm"])]

/-- Combined Kissat leaf + Vibesat tail inline plan. -/
@[expose] public def vibesatPlan : InlPlan :=
  fullPlan ++ vibesatTailPlan

/-- Plan-inlined tail functions compiled by `Amd64`/`Arm64` link shards. -/
@[expose] public def vibesatTailInlFns : List Fn :=
  inlineFnsPlan vibesatTailPlan [] vibesatTailSrcFns

/-- Re-linked Kissat leaf module exposing `vibesat_wasm_xorgauss` for append linking. -/
@[expose] public noncomputable def vibesatLeafInlMod : Module :=
  { fns := vibesatLeafInlFns, externs := [XorGaussWasm.vibesat_wasm_extern], exits := [] }

/-- Tail extern list declaring the `449` leaf signatures plus `vibesat_wasm_xorgauss`. -/
@[expose] public noncomputable def vibesatTailInlExterns : List Extern :=
  (vibesatLeafInlFns.map fun f => ⟨f.name, f.as, f.rs⟩) ++ [XorGaussWasm.vibesat_wasm_extern]

/-- Standalone `25`-fn tail module compiled by `compile_linked_chunks!`. -/
@[expose] public noncomputable def vibesatTailInlMod : Module :=
  { fns := vibesatTailInlFns, externs := vibesatTailInlExterns, exits := [] }

/-- Plan-inlined full host module (`449` leaf + `25` tail functions). -/
@[expose] public def vibesatHostInlMod : Module :=
  Full.vibesatHostModule.inlinePlan vibesatPlan

/-- Plan-inlined host module satisfies `ModuleOk vibesatHostEnv`. -/
public theorem vibesatHostInlMod_ok : ModuleOk vibesatHostEnv vibesatHostInlMod :=
  Module.inlinePlan_ok vibesatPlan vibesatHostModule_ok

/-- Plan-inlined host module preserves source signatures. -/
public theorem vibesatHostInlMod_sigs :
    vibesatHostInlMod.sigs = Full.vibesatHostModule.sigs :=
  Module.inlinePlan_sigs Full.vibesatHostModule vibesatPlan

/-- Function names of `vibesatHostInlMod` match source `vibesatHostModule`. -/
public theorem vibesatHostInlMod_names_eq :
    vibesatHostInlMod.fns.map Fn.name = Full.vibesatHostModule.fns.map Fn.name :=
  inlineFnsPlan_map_name vibesatPlan [] Full.vibesatHostModule.fns

/-- `vibesat_wasm_xorgauss` does not collide with any defined function in `vibesatHostInlMod`. -/
public theorem vibesatWasmExt_not_mem_hostInlMod :
    "vibesat_wasm_xorgauss" ∉ vibesatHostInlMod.fns.map Fn.name := by
  rw [vibesatHostInlMod_names_eq]
  have hnd := vibesatHostModule_namesNodup
  intro hmem
  have hex : "vibesat_wasm_xorgauss" ∈ Full.vibesatHostModule.externs.map Extern.name :=
    List.mem_singleton.mpr rfl
  exact (List.nodup_append.mp hnd).2.2 _ hmem _ hex rfl

private theorem dropLast_append_last {α : Type _} :
    ∀ (xs : List α) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | x :: y :: ys, _ => by
      simp only [List.dropLast, List.cons_append, List.getLast_cons (List.cons_ne_nil y ys)]
      exact congrArg (x :: ·) (dropLast_append_last (y :: ys) (List.cons_ne_nil y ys))

private theorem inlSeg_allFns_append : ∀ (xs ys : List InlSeg),
    InlSeg.allFns (xs ++ ys) = InlSeg.allFns xs ++ InlSeg.allFns ys
  | [], _ => rfl
  | x :: xs, ys => by simp [InlSeg.allFns, inlSeg_allFns_append xs ys]

public theorem inlineFnsPlan_nil_plan : ∀ (cands fs : List Fn),
    inlineFnsPlan [] cands fs = fs.map (fun f => (Fn.inline [] f).renorm)
  | _, [] => rfl
  | cands, f :: fs => by
      have hsel : selectPlanCands [] cands f.name = [] := rfl
      simp only [inlineFnsPlan, List.map_cons, hsel]
      exact congrArg ((Fn.inline [] f).renorm :: ·)
        (inlineFnsPlan_nil_plan ((Fn.inline [] f).renorm :: cands) fs)

private def vibesatTailNames : List Sym :=
  ["vg_rd32", "vg_wr32", "vg_rd16", "vg_wr16", "vg_rd8", "vg_wr8", "vg_popcnt32",
   "vg_expected_mask", "vg_clear_marks", "vibesat_export_vin1", "vg_check_base_recs",
   "vg_check_clause_evs", "vg_check_bin_evs", "vg_check_deriv_steps", "vibesat_verify_vxg1",
   "vibesat_commit_vxg1", "vibesat_xorgauss_wasm_fuel", "vibesat_xorgauss_wasm",
   "vibesat_card_uf_find", "vibesat_card_refute",
   "vibesat_preprocess_m6", "vibesat_simplify_m6", "vibesat_search_m6",
   "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"]

private theorem vibesatTailSrcFns_names_eq :
    vibesatTailSrcFns.map Fn.name = vibesatTailNames := by
  simp only [vibesatTailSrcFns, XorGaussWasm.fns, XorGaussWasm.Part1.fns,
    XorGaussWasm.Part2.fns, Cardinality.fns, Vibesat.Src.Search.fns, List.map_append]
  rfl

private theorem leafPlan_agree :
    checkPlanAgree vibesatPlan fullPlan (Kissat.Proofs.Full.fullLeafFns.map Fn.name) = true := by
  t_kernel_rfl

private theorem tailPlan_agree :
    checkPlanAgree vibesatPlan vibesatTailPlan vibesatTailNames = true := by
  t_kernel_rfl

private theorem tailTargets_not_in_leaves :
    (!(Kissat.Proofs.Full.fullLeafFns.map Fn.name).contains "vibesat_simplify_m6" &&
     !(Kissat.Proofs.Full.fullLeafFns.map Fn.name).contains "vibesat_solve_bytes_wasm") =
      true := by
  t_kernel_rfl

private theorem tailTargets_mem :
    (vibesatTailNames.all fun caller =>
      (planFor vibesatTailPlan caller).all fun nm =>
        nm == "vibesat_simplify_m6" || nm == "vibesat_solve_bytes_wasm") = true := by
  t_kernel_rfl

private theorem vibesatLeafInlFns_eq :
    inlineFnsPlan vibesatPlan [] Kissat.Proofs.Full.fullLeafFns = vibesatLeafInlFns := by
  have hcongr_leaf :
      inlineFnsPlan vibesatPlan [] Kissat.Proofs.Full.fullLeafFns =
        inlineFnsPlan fullPlan [] Kissat.Proofs.Full.fullLeafFns :=
    inlineFnsPlan_congr (planFor_eq_of_checkPlanAgree leafPlan_agree) (fun _ _ _ _ => rfl)
  rw [hcongr_leaf]
  have hlen_src : Kissat.Build.Inl.Search.inl.seg.srcFns = Kissat.Src.Search.fns := rfl
  have hlen_seg : Kissat.Build.Inl.Search.inl.seg.fns.length =
      Kissat.Src.Search.fns.length := by
    rw [Kissat.Build.Inl.Search.inl.seg.inl_eq, inlineFnsPlan_length, hlen_src]
  have hk : Kissat.Src.Full.kissatModule.fns =
      Kissat.Proofs.Full.fullLeafFns ++ Kissat.Src.Search.fns := Kissat.Proofs.Full.kissatFns_split
  have hsplit : vibesatLeafSegs ++ [Kissat.Build.Inl.Search.inl.seg] = allSegs := by
    have hne : allSegs ≠ [] := by simp [allSegs]
    have hl : allSegs.getLast hne = Kissat.Build.Inl.Search.inl.seg := by simp [allSegs]
    rw [← hl]; exact dropLast_append_last allSegs hne
  have heq := inlFns_eq
  dsimp only [Module.inlinePlan, inlFns] at heq
  rw [hk, inlineFnsPlan_append, ← hsplit, inlSeg_allFns_append] at heq
  have hlen_left : (inlineFnsPlan fullPlan [] Kissat.Proofs.Full.fullLeafFns).length =
      vibesatLeafInlFns.length := by
    have hfull := congrArg List.length heq
    simp only [List.length_append, inlineFnsPlan_length, InlSeg.allFns,
      List.append_nil] at hfull
    rw [hlen_seg] at hfull
    rw [inlineFnsPlan_length]
    dsimp only [vibesatLeafInlFns]
    omega
  exact (List.append_inj heq hlen_left).1

/-- `vibesatHostInlMod.fns` decomposes into frozen Kissat leaf chunks `++` `25` tail functions. -/
public theorem vibesatHostInlMod_fns_eq :
    vibesatHostInlMod.fns = vibesatLeafInlFns ++ vibesatTailInlFns := by
  have hf : Full.vibesatHostModule.fns = Kissat.Proofs.Full.fullLeafFns ++ vibesatTailSrcFns := by
    dsimp only [Full.vibesatHostModule, vibesatTailSrcFns]
    simp only [vibesatHostFns_eq, List.append_assoc]
  dsimp only [vibesatHostInlMod, Module.inlinePlan]
  rw [hf, inlineFnsPlan_append, vibesatLeafInlFns_eq]
  refine congrArg (vibesatLeafInlFns ++ ·) ?_
  have hagree : checkPlanAgree vibesatPlan vibesatTailPlan (vibesatTailSrcFns.map Fn.name) =
      true := by
    rw [vibesatTailSrcFns_names_eq]; exact tailPlan_agree
  have hp_eq := planFor_eq_of_checkPlanAgree hagree
  refine inlineFnsPlan_congr (plan₁ := vibesatPlan) (plan₂ := vibesatTailPlan)
    (c₁ := inlineFnsPlanCands vibesatPlan [] Kissat.Proofs.Full.fullLeafFns) (c₂ := [])
    (B := vibesatTailSrcFns) hp_eq (fun fn hfn nm hnm => ?_)
  rw [hp_eq fn hfn] at hnm
  have hfn_nm : fn.name ∈ vibesatTailNames := by
    rw [← vibesatTailSrcFns_names_eq]; exact List.mem_map_of_mem hfn
  have hnm_or := List.all_eq_true.mp (List.all_eq_true.mp tailTargets_mem fn.name hfn_nm) nm hnm
  have hnot_leaf : nm ∉ Kissat.Proofs.Full.fullLeafFns.map Fn.name := by
    have hdisj := Bool.and_eq_true_iff.mp tailTargets_not_in_leaves
    rcases Bool.or_eq_true_iff.mp hnm_or with h1 | h2
    · rw [beq_iff_eq.mp h1]
      intro hc; rw [List.contains_iff_mem.mpr hc] at hdisj; cases hdisj.1
    · rw [beq_iff_eq.mp h2]
      intro hc; rw [List.contains_iff_mem.mpr hc] at hdisj; cases hdisj.2
  have hnot_c1 : nm ∉
      (inlineFnsPlanCands vibesatPlan [] Kissat.Proofs.Full.fullLeafFns).map Fn.name := by
    rw [inlineFnsPlanCands_eq, List.append_nil, List.map_reverse, List.mem_reverse,
      inlineFnsPlan_map_name]
    exact hnot_leaf
  exact lookupFnByName_eq_none_of_not_mem hnot_c1

/-- `vibesat_solve_bytes` preserves entry name/signature cleanly across `LegalTarget` when `i64`
is native. -/
public theorem legalSig_solve_bytes (lt : LegalTarget) (h64 : lt.legalTys i64 = [i64]) :
    lt.legalSig [i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64] ∧
    lt.legalSig [i64] = [i64] := by
  constructor <;> simp [LegalTarget.legalSig, h64]

/-- `vibesat_wasm_xorgauss` preserves ABI signature cleanly across `LegalTarget` when `i32`/`i64`
are native. -/
public theorem legalSig_vibesatWasmExt (lt : LegalTarget)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] ∧
    lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
  legalSig_wasmI32x3 h32 h64

/-! ## 2. Wasm Sandbox <-> `vibesatWasmExternSpec` and `ModuleOk`/`semChunks` Bridges -/

/-- Empty ambient contract environment (`False`). -/
public abbrev botEnv : Env := fun _ _ _ _ _ _ _ => False

/-- Any `vibesatWasmExternSpec` call obligation embeds directly into `WasmSandboxEnv` at
`i = fuel.toNat`. -/
public theorem vibesat_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatWasmExternSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q X :=
  wasmI32x3GuestSpec_to_sandbox hwf hnm hmem hty hspec

/-- Direct `Wasm.Safety.wasm_preserves_host_mem` bridge for `vibesatWasmExternSpec`. -/
public theorem vibesat_wasm_preserves_host_mem_extern {wm : WModule}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (Γext : Env) {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost} (hspec : vibesatWasmExternSpec xs m Q X) :
    Env.semScc (lowerModule wm) Γext "vibesat_wasm_xorgauss"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X :=
  wasmI32x3GuestSpec_preserves_host_mem hv haux hwf hnm hmem hty Γext hspec

/-- Strong-induction embedding of fuel-indexed `WasmSandboxEnv wm` into a single acyclic/cyclic
sub-module `M` whose functions are a subset of `(lowerModule wm).fns`. -/
public theorem vibesat_wasmSandboxEnv_le_semScc {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    (M : Module) (Γext : Env) (hexits : M.exits = [])
    (hsub : ∀ fn ∈ M.fns, fn ∈ (lowerModule wm).fns)
    (hcalls : ∀ fn ∈ M.fns, fn.callsOk (M.fns.map Fn.sig ++ M.externs.map Extern.sig) [])
    (hΓext : ∀ i, ((WasmSandboxEnv wm i).restrict (M.externs.map Extern.sig)).le Γext) :
    ∀ i, ((WasmSandboxEnv wm i).restrict (M.fns.map Fn.sig)).le (Env.semScc M Γext) :=
  wasmSandboxEnv_le_semScc hv haux M Γext hexits hsub hcalls hΓext

/-- Multi-chunk Wasm soundness embedding for arbitrary acyclic `guestChunks`. -/
public theorem vibesat_wasmSandboxEnv_le_semChunks {T : Target} {lt : LegalTarget} {wm : WModule}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0) :
    ∀ (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : Env),
      (∀ c ∈ chunks, ∃ cc, c = Chunk.acyc cc) →
      checkChunksCalls [] extSigs chunks = true →
      (∀ f ∈ sccChunksFns chunks, f ∈ (lowerModule wm).fns) →
      (∀ i, ((WasmSandboxEnv wm i).restrict extSigs).le Γ₀) →
      ∀ i, ((WasmSandboxEnv wm i).restrict
        ((sccChunksFns chunks).map Fn.sig ++ extSigs)).le (semChunks extSigs Γ₀ chunks) :=
  HostGuestLink.wasmSandboxEnv_le_semChunks hv haux

/-- Build `ModuleOk` over an acyclic topologically-sorted Wasm guest module `topoMod`
whose functions lie in `(lowerModule wm).fns`. -/
public theorem vibesat_wasm_moduleOk_of_acyclic {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    (topoMod : Module) (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) :
    let Γ := Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv
    ModuleOk Γ topoMod ∧
      ∀ i, ((WasmSandboxEnv wm i).restrict (topoMod.fns.map Fn.sig)).le
        (Env.ofModule topoMod Γ) :=
  wasm_guest_moduleOk_of_acyclic hv haux topoMod hsub hacyc hext hexits

/-! ## 3. Core Host Certificate Linking (`fnSpec_inlinePlan`) & Generic Guest Linking -/

/-- Lift a guest `T.FnSpec` for `"vibesat_wasm_xorgauss"` (`vibesatWasmExternSpec`) across
any `hostCert` for `vibesatHostInlMod` onto `"vibesat_solve_bytes"`. -/
public theorem vibesat_hostCert_solve_bytes_fnSpec {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {guestBound maxBH : Nat}
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h : T.mach.Host) (k_h : Nat) (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "vibesat_wasm_xorgauss" vibesatWasmExternSpec guestBound 0) :
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  have hlegSolve := legalSig_solve_bytes lt h64
  have hrow : ∀ xs m Q X,
      vibesatHostEnv "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X :=
    fun _ _ _ _ hΓ =>
      let ⟨mb, ml, mc, R, hi, hp⟩ :=
        env_ofTable_elim_exact (e := vibesatWasmExternRow) (by simp [vibesatHostTable])
          vibesatHostTable_nodup hΓ
      ⟨mb, ml, mc, R, hi, hp⟩
  have hInl := LinkedCert.fnSpec_inlinePlan
    (mod := Full.vibesatHostModule) (plan := vibesatPlan) hostCert h vibesatHostEnv k_h
    hc_h hu vibesatHostModule_ok
    (wasmGuest_fnSpec_to_legalEnv vibesatHostModule_ok rfl hrow h32 h64 hguest) ?_
    (fun _ hm => nomatch hm) vibesat_solve_bytes_mem_entry
  · refine ⟨hInl.1, fnSpec_of_legalEnv_legalSig_eq_noExit hlegSolve.1 hlegSolve.2
      (List.mem_append_left _ (List.mem_map_of_mem vibesat_solve_bytes_mem_entry))
      (fun args m Q X X' hE =>
        vibesatHostEnv_noExit _ vibesat_solve_bytes_mem_entry args m Q X X' hE) hInl.2⟩
  · refine ⟨fun _ hp _ hq _ => ?_, fun _ hp hmem => ?_⟩
    · rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl
    · rcases List.mem_singleton.mp hp with rfl
      exact (List.nodup_append.mp vibesatHostModule_namesNodup).2.2 _ hmem _
        (List.mem_singleton.mpr rfl) rfl

/-- Extract a `vibesatWasmExternSpec` `T.FnSpec` for `"vibesat_wasm_xorgauss"` from arbitrary
acyclic Wasm `guestChunks` via `MainLinkScc.linkChunks_fnSpec`. -/
public theorem vibesat_guestChunks_wasmExtern_fnSpec {T : Target} [PostPairOk T] {lt : LegalTarget}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = Chunk.acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hext : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64])
    (h : T.mach.Host) (k_g : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g) (hu : T.LabelsUnique h) :
    T.FnSpec h "vibesat_wasm_xorgauss" vibesatWasmExternSpec
      (cEntry.bound "vibesat_wasm_xorgauss") 0 := by
  obtain ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact wasmGuest_scc_chunks_fnSpec_core hv haux hwf hnm hmem hty guestChunks hacyc
    (fun f hf => ⟨f, hqm ▸ hsub f hf, .inl rfl⟩) hext hcalls hnd hcEntry hfEntry (.inl rfl)
    h32 h64 h k_g hc_g hu

/-! ## 4. Whole-Module Linking (`scc_chunks`, `certScc`, `linked`, `closed`, `Eventually`) -/

/-- Generic SCC-chunk linking composing arbitrary acyclic lowered-Wasm `guestChunks` with any
`hostCert` for `vibesatHostInlMod`. -/
public theorem vibesat_linked_scc_chunks_fnSpec {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = Chunk.acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hext : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hble : cEntry.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 :=
  vibesat_hostCert_solve_bytes_fnSpec hostCert h k_h hc_h hu h32 h64
    (Target.FnSpec.mono_stack T
      (vibesat_guestChunks_wasmExtern_fnSpec hdec haux hwf hnm hmem hty guestChunks
        hacyc hsub hext hcalls hnd hcEntry hfEntry h32 h64 h k_g hc_g hu)
      hble hmax)

/-- Generic `LinkedCertScc` linking. -/
public theorem vibesat_linked_certScc_fnSpec {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  obtain ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact vibesat_hostCert_solve_bytes_fnSpec hostCert h k_h hc_h hu h32 h64
    (wasmGuest_certScc_fnSpec_core hv haux (fun f hf => ⟨f, hqm ▸ hsub f hf, .inl rfl⟩)
      hwf hnm hmem hty hfEntry (.inl rfl) guestCert hacyc hble hmax h k_g hc_g hu h32 h64)

/-- Acyclic `LinkedCert` composition linking any `guestCert` for `topoMod` (`[]` externs) with
`hostCert` (`vibesatHostInlMod`) over any host `h` containing both code streams. -/
public theorem vibesat_linked_fnSpec {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  obtain ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact vibesat_hostCert_solve_bytes_fnSpec hostCert h k_h hc_h hu h32 h64
    (wasmGuest_linkedCert_fnSpec_of_validate hv haux (fun f hf => hqm ▸ hsub f hf)
      hacyc hext hexits hwf hnm hmem hty hfEntry guestCert hble hmax h k_g hc_g hu h32 h64)

/-- Construct a closed concrete `T.mach.Host` concatenating `guestCert.code ++ hostCert.code`. -/
@[expose] public noncomputable def vibesatClosedHost {T : Target} (L : TargetLayout T)
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {topoMod : Module}
    {maxBG maxBH guestBound : Nat}
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (hsmall : L.progSmall (guestCert.code ++ hostCert.code) = true) : T.mach.Host :=
  L.layoutOf (guestCert.code ++ hostCert.code) hsmall

public theorem vibesatClosedHost_labelsUnique {T : Target} (L : TargetLayout T)
    {lt : LegalTarget} (hcl : Rega.LabelClean T.toIsa) {topoMod : Module}
    {maxBG maxBH guestBound : Nat}
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (hsmall : L.progSmall (guestCert.code ++ hostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name) :
    T.LabelsUnique (vibesatClosedHost L guestCert hostCert hsmall) :=
  wasmClosedHost_labelsUnique L hcl guestCert hostCert hsmall hndG hokG hdisj

/-- Closed concrete-binary linking combining `guestCert` and `hostCert` onto `vibesatClosedHost`. -/
public theorem vibesat_closed_linked_fnSpec {T : Target} [PostPairOk T] (L : TargetLayout T)
    {lt : LegalTarget} (hcl : Rega.LabelClean T.toIsa) {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (hsmall : L.progSmall (guestCert.code ++ hostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    let h := vibesatClosedHost L guestCert hostCert hsmall
    T.Defined h "vibesat_solve_bytes" ∧
      T.FnSpec h "vibesat_solve_bytes"
        (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  let h := vibesatClosedHost L guestCert hostCert hsmall
  have hc_g : guestCert.code.IsInfixAt (T.mach.prog h) 0 := by
    rw [show T.mach.prog h = guestCert.code ++ hostCert.code from L.prog_layoutOf _ hsmall]
    exact ⟨hostCert.code, rfl⟩
  have hc_h : hostCert.code.IsInfixAt (T.mach.prog h) guestCert.code.length := by
    rw [show T.mach.prog h = guestCert.code ++ hostCert.code from L.prog_layoutOf _ hsmall]
    exact ⟨[], by simp⟩
  exact vibesat_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry guestCert
    hble hmax hostCert h 0 guestCert.code.length hc_g hc_h
    (vibesatClosedHost_labelsUnique L hcl guestCert hostCert hsmall hndG hokG hdisj) h32 h64

/-- Architecture-neutral Kraken `Eventually` dual SAT+UNSAT soundness + framing for ANY verified
host satisfying `vibesatHostEnv "vibesat_solve_bytes"`. -/
public theorem vibesat_solve_bytes_unsat_of_fnspec (A : ArchKissatAbi) (hh : A.T.mach.Host)
    {b : Nat}
    (hfn : A.T.FnSpec hh "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]) b 0)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 0#64 ∨ A.retGpr (A.T.mach.data st) = 10#64 ∨
          A.retGpr (A.T.mach.data st) = 20#64) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (A.retGpr (A.T.mach.data st) = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        A.calleeSpOk s (A.T.mach.data st) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          A.exitFrame s b ⋆ R) (A.T.mach.mem (A.T.mach.data st)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "vibesat_solve_bytes")) :=
  solve_bytes_dual_of_fnspec A vibesatDualPkg hh hfn cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hargs hsp hmem

/-- Architecture-neutral answer-only Kraken `Eventually` dual SAT+UNSAT soundness. -/
public theorem vibesat_unsat_correct_of_fnspec (A : ArchKissatAbi) (hh : A.T.mach.Host)
    {b : Nat}
    (hfn : A.T.FnSpec hh "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]) b 0)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s cnf_ptr (BitVec.ofNat 64 cnfBytes.length) work_ptr
      (BitVec.ofNat 64 wlen) fuel)
    (hsp : A.stackPre s ra)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      A.entryFrame s ra b ⋆ R) (A.T.mach.mem s)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        (A.retGpr (A.T.mach.data st) = 0#64 ∨ A.retGpr (A.T.mach.data st) = 10#64 ∨
          A.retGpr (A.T.mach.data st) = 20#64) ∧
        (A.retGpr (A.T.mach.data st) = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (A.retGpr (A.T.mach.data st) = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "vibesat_solve_bytes")) :=
  dual_correct_of_fnspec A vibesatDualPkg hh hfn cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hargs hsp hmem

/-- Architecture-neutral closed-host concrete UNSAT execution witness (`b ≤ A.maxStack`). -/
public theorem vibesat_run_unsat_of_fnspec (A : ArchKissatAbi) (hh : A.T.mach.Host)
    {b : Nat}
    (hfn : A.T.FnSpec hh "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]) b 0)
    (hble : b ≤ A.maxStack) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.T.mach.getGpr (A.T.mach.data st) A.init.ret0 = 20#64 ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
              region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          A.T.Exit A.init.sp0 b ⋆ emp))
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64, i64, i64]) b
          (m6NvPayload nvM6UnsatBytes)
          (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
            nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (A.T.mach.labelAddr hh "vibesat_solve_bytes")) := by
  have ⟨locs, hlocs, _⟩ := A.argsIn_of_args5 (A.init_args5 0 [] 0#64 0#64 0#64 0#64 0#64)
  have hassign : (A.T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨locs, hlocs⟩
  have hcb_len : nvM6UnsatBytes.length ≤ 2048 := by decide
  have hbs_len : (m6NvPayload nvM6UnsatBytes).length ≤ 8192 := by
    rw [m6NvPayload_length, m6NvWorkLen_eq]
    exact Nat.add_le_add_right hcb_len 6144
  refine run_ret1_sep_i64_at A.init hh hfn hble
    (m6NvPayload nvM6UnsatBytes)
    (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
      nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ())
    20#64
    (fun m' => nvM6UnsatCnf.Unsat ∧
      (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
        region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m')
    (Nat.le_trans hbs_len A.maxMem_ge)
    hassign
    (Q := fun r m' => r = (20#64, ()) ∧ nvM6UnsatCnf.Unsat ∧
      (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
        region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m')
    ?_ (fun _ _ h => h)
  refine vibesatDualPkg.solve_intro (R := emp) (by decide) (by decide) ?_ ?_
  · rw [sep_emp, nvM6UnsatWorkPtr_eq_fullNvWorkPtr]
    exact m6NvPayload_sep nvM6UnsatBytes hcb_len
  · intro _ m' _ _ htr hm'
    exact ⟨congrArg (·, ()) (htr 1 2 9 (by decide) (by decide) (by decide) m6Nv_unsat_bound
      (by decide) nvM6Unsat_header nvM6Unsat_unitTrace), nvM6UnsatCnf_unsat, hm'⟩

end LeanQbe.T.Examples.Vibesat.Link.Common
