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
import LeanQbe.T.AbiLemmas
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

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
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

/-- Empty-plan normalized tail functions compiled by `Amd64`/`Arm64` link shards. -/
@[expose] public def vibesatTailInlFns : List Fn :=
  vibesatTailSrcFns.map (fun f => (Fn.inline [] f).renorm)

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
  Full.vibesatHostModule.inlinePlan fullPlan

/-- Plan-inlined host module satisfies `ModuleOk vibesatHostEnv`. -/
public theorem vibesatHostInlMod_ok : ModuleOk vibesatHostEnv vibesatHostInlMod :=
  Module.inlinePlan_ok fullPlan vibesatHostModule_ok

/-- Plan-inlined host module preserves source signatures. -/
public theorem vibesatHostInlMod_sigs :
    vibesatHostInlMod.sigs = Full.vibesatHostModule.sigs :=
  Module.inlinePlan_sigs Full.vibesatHostModule fullPlan

/-- Function names of `vibesatHostInlMod` match source `vibesatHostModule`. -/
public theorem vibesatHostInlMod_names_eq :
    vibesatHostInlMod.fns.map Fn.name = Full.vibesatHostModule.fns.map Fn.name :=
  inlineFnsPlan_map_name fullPlan [] Full.vibesatHostModule.fns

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
      have hsel : selectPlanCands [] cands f.name = [] := by
        simp [selectPlanCands, planFor]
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

private theorem planFor_eq_nil_of_all_ne {nm : Sym} :
    ∀ {p : InlPlan}, p.all (fun e => !(e.1 == nm)) = true → planFor p nm = []
  | [], _ => rfl
  | (k, v) :: ps, h => by
      rw [List.all_cons, Bool.and_eq_true] at h
      have hne : (k == nm) = false := by simpa using h.1
      simp only [planFor, hne, Bool.false_eq_true, ↓reduceIte]
      exact planFor_eq_nil_of_all_ne h.2

private theorem fullPlan_tail_disj :
    fullPlan.all (fun e => !vibesatTailNames.contains e.1) = true := by
  simp only [fullPlan, List.all_append, Bool.and_eq_true]
  repeat' constructor <;> decide

private theorem vibesatTail_planFor_empty :
    ∀ fn ∈ vibesatTailSrcFns, planFor fullPlan fn.name = [] := by
  intro fn hfn
  have hmem : fn.name ∈ vibesatTailNames := by
    rw [← vibesatTailSrcFns_names_eq]; exact List.mem_map_of_mem hfn
  refine planFor_eq_nil_of_all_ne ?_
  rw [List.all_eq_true]
  intro e he
  have hne := List.all_eq_true.mp fullPlan_tail_disj e he
  simp only [Bool.not_eq_true'] at hne ⊢
  cases hbeq : e.1 == fn.name with
  | false => rfl
  | true =>
      have heq : e.1 = fn.name := beq_iff_eq.mp hbeq
      have hcon : vibesatTailNames.contains e.1 = true := by simpa [heq] using hmem
      rw [hcon] at hne; cases hne

private theorem vibesatLeafInlFns_eq :
    inlineFnsPlan fullPlan [] Kissat.Proofs.Full.fullLeafFns = vibesatLeafInlFns := by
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
  have hcongr := inlineFnsPlan_congr (plan₁ := fullPlan) (plan₂ := [])
    (c₁ := inlineFnsPlanCands fullPlan [] Kissat.Proofs.Full.fullLeafFns) (c₂ := [])
    (B := vibesatTailSrcFns)
    (fun fn hfn => by simp [vibesatTail_planFor_empty fn hfn, planFor])
    (fun fn hfn nm hnm => by rw [vibesatTail_planFor_empty fn hfn] at hnm; cases hnm)
  exact hcongr.trans (inlineFnsPlan_nil_plan [] vibesatTailSrcFns)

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
    lt.legalSig [i32, i64, i32] = [i32, i64, i32] := by
  constructor <;> simp [LegalTarget.legalSig, h32, h64]

/-! ## 2. Wasm Sandbox <-> `vibesatWasmExternSpec` and `ModuleOk`/`semChunks` Bridges -/

/-- Empty ambient contract environment (`False`). -/
public abbrev botEnv : Env := fun _ _ _ _ _ _ _ => False

private theorem wasmMemInv_bool_eq {b₁ b₂ : Bool} (h : b₁ = b₂)
    {a c d e R m} : WasmMemInv b₁ a c d e R m → WasmMemInv b₂ a c d e R m := by
  subst h; exact id

private theorem wasmPost_eq {b₁ b₂ : Bool} (hb : b₁ = b₂)
    {rs₁ rs₂ : List WValTy} (hrs : rs₁ = rs₂) {a c d e f R}
    {ys₁ : Tup Val (wasmRetSig rs₁)} {ys₂ : Tup Val (wasmRetSig rs₂)} (hys : HEq ys₁ ys₂)
    {m'} : WasmPost b₁ a c d e f rs₁ R ys₁ m' → WasmPost b₂ a c d e f rs₂ R ys₂ m' := by
  subst hb hrs; cases eq_of_heq hys; exact id

private theorem semScc_eq_transfer {M : Module} {Γ : Env} {f₁ f₂ : Sym}
    {as₁ as₂ bs₁ bs₂ : List Ty} (hf : f₁ = f₂) (ha : as₁ = as₂) (hb : bs₁ = bs₂)
    {xs₁ : Tup Val as₁} {xs₂ : Tup Val as₂} (hx : HEq xs₁ xs₂)
    {m : Mem 64} {Q₁ : Post bs₁} {Q₂ : Post bs₂} (hQ : HEq Q₁ Q₂) {X : XPost}
    (h : Env.semScc M Γ f₁ as₁ bs₁ xs₁ m Q₁ X) : Env.semScc M Γ f₂ as₂ bs₂ xs₂ m Q₂ X := by
  subst hf ha hb; cases eq_of_heq hx; cases eq_of_heq hQ; exact h

private theorem fnSpec_cast_sig {T : Target} {h : T.mach.Host} {sym₁ sym₂ : Sym}
    {as₁ as₂ bs₁ bs₂ : List Ty} {Γ₁ : Spec as₁ bs₁} {Γ₂ : Spec as₂ bs₂} {b₁ b₂ nX : Nat}
    (hs : sym₁ = sym₂) (ha : as₁ = as₂) (hb : bs₁ = bs₂) (hbd : b₁ = b₂) (hΓ : HEq Γ₁ Γ₂)
    (hf : T.FnSpec h sym₁ Γ₁ b₁ nX) : T.FnSpec h sym₂ Γ₂ b₂ nX := by
  subst hs ha hb hbd; cases eq_of_heq hΓ; exact hf

private theorem fn_eq_of_mem_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f₁ f₂ : Fn} (h1 : f₁ ∈ fs) (h2 : f₂ ∈ fs) (heq : f₁.name = f₂.name) : f₁ = f₂ := by
  induction fs with
  | nil => nomatch h1
  | cons _ _ ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd heq.symm (hnd.1 f₂ h2')
      · exact absurd heq (hnd.1 f₁ h1')
      · exact ih hnd.2 h1' h2'

private theorem env_ofTable_elim_of_nodup :
    ∀ {tbl : List SpecEntry} {e : SpecEntry} {as bs xs m Q X},
      (tbl.map SpecEntry.name).Nodup → e ∈ tbl →
      Env.ofTable tbl e.name as bs xs m Q X →
      ∃ (ha : e.as = as) (hr : e.rs = bs),
        e.eff (ha ▸ xs) m (hr ▸ Q) X
  | [], _, _, _, _, _, _, _, _, he, _ => nomatch he
  | row :: rest, e, as, bs, xs, m, Q, X, hnd, he, htab => by
      rw [List.map_cons, List.nodup_cons] at hnd
      dsimp only [Env.ofTable, Env.ofTable._f] at htab
      rcases List.mem_cons.mp he with rfl | hrest
      · rcases htab with ⟨⟨_, rfl, rfl⟩, hcast⟩ | ⟨_, htail⟩
        · exact ⟨rfl, rfl, hcast⟩
        · exfalso
          have hmem_name : ∀ {t : List SpecEntry} {nm as' bs' xs' m' Q' X'},
              Env.ofTable t nm as' bs' xs' m' Q' X' → nm ∈ t.map SpecEntry.name := by
            intro t
            induction t with
            | nil => intro _ _ _ _ _ _ _ h; cases h
            | cons r rs ih =>
                intro nm as' bs' xs' m' Q' X' h
                dsimp only [Env.ofTable, Env.ofTable._f] at h
                rcases h with ⟨⟨rfl, _, _⟩, _⟩ | ⟨_, hr⟩
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ih hr)
          exact hnd.1 (hmem_name htail)
      · rcases htab with ⟨⟨hnm, _, _⟩, _⟩ | ⟨_, htail⟩
        · exact absurd (hnm ▸ List.mem_map_of_mem hrest) hnd.1
        · exact env_ofTable_elim_of_nodup hnd.2 hrest htail

private theorem vibesatHostEnv_wasm_elim {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
    {Q : Post bs} {X : XPost}
    (h : vibesatHostEnv "vibesat_wasm_xorgauss" as bs xs m Q X) :
    ∃ (ha : [i64, i64, i32, i32, i32] = as) (hr : [i32, i64, i32] = bs),
      vibesatWasmExternSpec (ha ▸ xs) m (hr ▸ Q) X := by
  have hmem : vibesatWasmExternRow ∈ vibesatHostTable := by
    simp [vibesatHostTable]
  exact env_ofTable_elim_of_nodup vibesatHostTable_nodup hmem h

private theorem wasmFnSpec_of_eq {hasMem : Bool} {ft : WFuncTy}
    (hm : hasMem = true)
    (ht : ft = { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (ha : [i64, i64, i32, i32, i32] = wasmAbiParams ft)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatWasmExternSpec (vmCtx, fuel, a, b, c, ()) m Q X) :
    WasmFnSpec hasMem ft fuel.toNat
      (ha ▸ ((vmCtx, fuel, a, b, c, ()) : Tup Val [i64, i64, i32, i32, i32]))
      m (hb ▸ Q) X := by
  subst hm ht
  have ha' : ha = rfl := rfl
  have hb' : hb = rfl := rfl
  subst ha' hb'
  rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  exact ⟨Nat.le_refl _, memBase, memLen, memCap, R, hinv, hpost⟩

private theorem wasmSandboxEnv_of_eq {wm : WModule} (hmem : wm.memory.isSome = true) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatWasmExternSpec (vmCtx, fuel, a, b, c, ()) m Q X) :
    WasmSandboxEnv wm fuel.toNat "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32]
      [i32, i64, i32] (vmCtx, fuel, a, b, c, ()) m Q X := by
  have ha : [i64, i64, i32, i32, i32] = wasmAbiParams (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiParams, hty]
  have hb : [i32, i64, i32] = wasmAbiResults (wm.types[wf.typeIdx]?.getD {}) := by
    simp [wasmAbiResults, wasmRetSig, hty]
  exact ⟨wf, hwf, ha, hb, hnm.symm, wasmFnSpec_of_eq hmem hty ha hb vmCtx fuel a b c hspec⟩

/-- Any `vibesatWasmExternSpec` call obligation embeds directly into `WasmSandboxEnv` at
`i = fuel.toNat`. -/
public theorem vibesat_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : vibesatWasmExternSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a, b, c, ⟨⟩⟩
  exact wasmSandboxEnv_of_eq hmem hwf hnm hty vmCtx fuel a b c hspec

private theorem heq_post_cast {rs₁ rs₂ : List Ty} (h : rs₁ = rs₂) (Q : Post rs₂)
    {ys₁ : Tup Val rs₁} {ys₂ : Tup Val rs₂} (hys : HEq ys₁ ys₂) (m' : Mem 64)
    (hq : Q ys₂ m') : (cast (congrArg Post h.symm) Q) ys₁ m' := by
  subst h; cases eq_of_heq hys; exact hq

private theorem heq_wasm_args {ps₁ : List WValTy}
    (h : ps₁ = [WValTy.i32, WValTy.i32, WValTy.i32])
    (vmCtx fuel : BitVec 64) (a b c : BitVec 32) :
    HEq ((vmCtx, fuel, cast (congrArg (fun ps => Tup Val (ps.map WValTy.toTy)) h.symm)
            ((a, b, c, ()) : Tup Val [i32, i32, i32])) :
          Tup Val (i64 :: i64 :: ps₁.map WValTy.toTy))
        ((vmCtx, fuel, a, b, c, ()) : Tup Val [i64, i64, i32, i32, i32]) := by
  subst h; exact HEq.rfl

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
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X := by
  rcases xs with ⟨vmCtx, fuel, a, b, c, ⟨⟩⟩
  rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hps : (wm.types[wf.typeIdx]?.getD {}).params = [WValTy.i32, WValTy.i32, WValTy.i32] :=
    congrArg WFuncTy.params hty
  have hrs : (wm.types[wf.typeIdx]?.getD {}).results = [WValTy.i32] :=
    congrArg WFuncTy.results hty
  have ha : wasmAbiParams (wm.types[wf.typeIdx]?.getD {}) = [i64, i64, i32, i32, i32] := by
    simp [wasmAbiParams, hty]
  have hb : wasmAbiResults (wm.types[wf.typeIdx]?.getD {}) = [i32, i64, i32] := by
    simp [wasmAbiResults, wasmRetSig, hty]
  let args0 : Tup Val ((wm.types[wf.typeIdx]?.getD {}).params.map WValTy.toTy) :=
    cast (congrArg (fun ps => Tup Val (ps.map WValTy.toTy)) hps.symm)
      ((a, b, c, ()) : Tup Val [i32, i32, i32])
  let Q0 : Post (wasmAbiResults (wm.types[wf.typeIdx]?.getD {})) :=
    cast (congrArg Post hb.symm) Q
  have hmem' : WasmMemInv wm.memory.isSome vmCtx memBase memLen memCap R m :=
    wasmMemInv_bool_eq hmem.symm hinv
  have hpost0 : ∀ (ys : Tup Val (wasmRetSig (wm.types[wf.typeIdx]?.getD {}).results)) (m' : Mem 64),
      WasmPost wm.memory.isSome vmCtx memBase memLen memCap fuel
        (wm.types[wf.typeIdx]?.getD {}).results R ys m' → Q0 ys m' := by
    intro ys m' hp
    let ys' : Tup Val [i32, i64, i32] := cast (congrArg (Tup Val ∘ wasmRetSig) hrs) ys
    have hp' := wasmPost_eq hmem hrs
      (HEq.symm (cast_heq (congrArg (Tup Val ∘ wasmRetSig) hrs) ys)) hp
    exact heq_post_cast hb Q (HEq.symm (cast_heq (congrArg (Tup Val ∘ wasmRetSig) hrs) ys)) m'
      (hpost ys' m' hp')
  have hsem := wasm_preserves_host_mem hv haux Γext hwf vmCtx memBase memLen memCap fuel
    args0 hmem' Q0 X hpost0
  exact semScc_eq_transfer hnm ha hb (heq_wasm_args hps vmCtx fuel a b c)
    (cast_heq (congrArg Post hb.symm) Q) hsem

private theorem sccOp_mono_calls {M : Module} {fn : Fn} {extSigs : List SigEntry}
    (hcalls : fn.callsOk (M.fns.map Fn.sig ++ extSigs) M.exits) (hwf : fn.Wf)
    {Γ₁ Γ₂ : Env} (hle : ∀ sig ∈ M.fns.map Fn.sig ++ extSigs, ∀ xs m Q X,
      Γ₁ sig.1 sig.2.1 sig.2.2 xs m Q X → Γ₂ sig.1 sig.2.1 sig.2.2 xs m Q X)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hwp : Func.wp Γ₁ fn.body xs m Q X) : Func.wp Γ₂ fn.body xs m Q X :=
  wp_env_agree_of_callsOk (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs hsig => hle (f, as, bs) hsig) m hwp

/-- Strong-induction embedding of fuel-indexed `WasmSandboxEnv wm` into a single acyclic/cyclic
sub-module `M` whose functions are a subset of `(lowerModule wm).fns`. -/
public theorem vibesat_wasmSandboxEnv_le_semScc {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    (M : Module) (Γext : Env) (hexits : M.exits = [])
    (hsub : ∀ fn ∈ M.fns, fn ∈ (lowerModule wm).fns)
    (hcalls : ∀ fn ∈ M.fns, fn.callsOk (M.fns.map Fn.sig ++ M.externs.map Extern.sig) [])
    (hΓext : ∀ i, ((WasmSandboxEnv wm i).restrict (M.externs.map Extern.sig)).le Γext) :
    ∀ i, ((WasmSandboxEnv wm i).restrict (M.fns.map Fn.sig)).le (Env.semScc M Γext) := by
  have hSccOk := lowerModule_moduleSccOk hv haux botEnv
  have hLex : ∀ k : Nat × Nat,
      ((WasmSandboxEnv wm k.2).restrict (M.fns.map Fn.sig)).le (Env.semScc M Γext) := by
    intro k
    induction k using wasmLexRecIdx.wf.induction with
    | h k ih =>
        intro f as bs xs m Q X ⟨hsig, hspec⟩
        obtain ⟨fn, hfn, hfnSig⟩ := List.mem_map.mp hsig
        cases hfnSig
        have hfnLower := hSccOk.fnsOk fn (hsub fn hfn)
        have hwpRec := hfnLower.2.2 k xs m Q X hspec
        have hstep : ∀ sig ∈ M.fns.map Fn.sig ++ M.externs.map Extern.sig,
            ∀ xs' m' Q' X',
              LinkScc.Env.stepIdx wasmLexRecIdx ((lowerModule wm).fns.map Fn.sig)
                ((lowerModule wm).externs.map Extern.sig)
                (WasmSandboxLexEnv wm) botEnv false k sig.1 sig.2.1 sig.2.2 xs' m' Q' X' →
              Env.sccStep M (Env.semScc M Γext) Γext sig.1 sig.2.1 sig.2.2 xs' m' Q' X' := by
          intro sig hmem xs' m' Q' X' hrec
          rcases hrec with ⟨_, j, hj, _, hws⟩ | ⟨hmemE, hbot⟩
          · rcases List.mem_append.mp hmem with hM | hE
            · exact Or.inl ⟨hM, ih j hj sig.1 sig.2.1 sig.2.2 xs' m' Q' X' ⟨hM, hws⟩⟩
            · exact Or.inr ⟨hE, hΓext j.2 sig.1 sig.2.1 sig.2.2 xs' m' Q' X' ⟨hE, hws⟩⟩
          · exact hbot.elim
        have hwpM := sccOp_mono_calls (hexits ▸ hcalls fn hfn) hfnLower.1 hstep hwpRec
        exact Env.lfp_pre (sccOp_mono M Γext) fn.name fn.as fn.rs xs m Q X
          ⟨hsig, fn, hfn, rfl, rfl, rfl, hwpM⟩
  exact fun i => hLex (0, i)

/-- Multi-chunk Wasm soundness embedding (`Arisca.WasmFull.wasmSandboxEnv_le_semChunks` analog)
for arbitrary acyclic `guestChunks : List (Chunk T lt [] 0)`. -/
public theorem vibesat_wasmSandboxEnv_le_semChunks {T : Target} {lt : LegalTarget} {wm : WModule}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0) :
    ∀ (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : Env),
      (∀ c ∈ chunks, ∃ cc, c = Chunk.acyc cc) →
      checkChunksCalls [] extSigs chunks = true →
      (∀ f ∈ sccChunksFns chunks, f ∈ (lowerModule wm).fns) →
      (∀ i, ((WasmSandboxEnv wm i).restrict extSigs).le Γ₀) →
      ∀ i, ((WasmSandboxEnv wm i).restrict
        ((sccChunksFns chunks).map Fn.sig ++ extSigs)).le (semChunks extSigs Γ₀ chunks)
  | [], extSigs, Γ₀, _, _, _, hΓ₀, i => by simpa [sccChunksFns, semChunks] using hΓ₀ i
  | c :: cs, extSigs, Γ₀, hacyc, hchk, hsub, hΓ₀, i => by
      obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
      dsimp only [checkChunksCalls] at hchk
      rw [Bool.and_eq_true] at hchk
      dsimp only [Chunk.callsOk] at hchk
      let M : Module := ⟨cc.fs, externsOfSigs extSigs, []⟩
      have hAcyc : M.checkAcyclic = true := hchk.1
      have hMcalls :
          ∀ fn ∈ M.fns, fn.callsOk (M.fns.map Fn.sig ++ M.externs.map Extern.sig) [] := by
        intro fn hfn
        obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
        have hc := Module.checkFnsCallsOk_ok [] extSigs [] M.fns pre fn post
          (by simpa [M, externsOfSigs_map_sig] using (Bool.and_eq_true_iff.mp hAcyc).2) hsplit
        simp only [List.nil_append] at hc
        refine Fn.callsOk_mono (fun s hg => ?_) hc
        rcases List.mem_append.mp hg with h1 | h2
        · have hpre : s ∈ M.fns.map Fn.sig := by
            rw [show M.fns = pre ++ fn :: post from hsplit, List.map_append]
            exact List.mem_append_left _ h1
          exact List.mem_append_left _ hpre
        · exact List.mem_append_right _ (by simpa [M, externsOfSigs_map_sig] using h2)
      have hExtSub : ∀ j, ((WasmSandboxEnv wm j).restrict (M.externs.map Extern.sig)).le Γ₀ := by
        intro j; simpa [M, externsOfSigs_map_sig] using hΓ₀ j
      have hSemScc := vibesat_wasmSandboxEnv_le_semScc hv haux M Γ₀ rfl
        (fun f hf => hsub f (List.mem_append_left _ hf)) hMcalls hExtSub
      have hStep : ∀ j, ((WasmSandboxEnv wm j).restrict (cc.fs.map Fn.sig ++ extSigs)).le
          (Chunk.sem extSigs (.acyc cc) Γ₀) := by
        intro j f as bs xs m Q X ⟨hsig, hws⟩
        rcases List.mem_append.mp hsig with hM | hE
        · exact Or.inl ⟨hM, hSemScc j f as bs xs m Q X ⟨hM, hws⟩⟩
        · exact Or.inr ⟨by simpa [M, externsOfSigs_map_sig] using hE,
            hΓ₀ j f as bs xs m Q X ⟨hE, hws⟩⟩
      have hcs := vibesat_wasmSandboxEnv_le_semChunks hv haux cs (cc.fs.map Fn.sig ++ extSigs)
        (Chunk.sem extSigs (.acyc cc) Γ₀)
        (fun c' hc' => hacyc c' (List.mem_cons_of_mem _ hc')) hchk.2
        (fun f hf => hsub f (List.mem_append_right _ hf)) hStep i
      intro f as bs xs m Q X ⟨hsig, hws⟩
      dsimp only [semChunks]
      refine hcs f as bs xs m Q X ⟨?_, hws⟩
      dsimp only [sccChunksFns, Chunk.fns] at hsig ⊢
      simp only [List.map_append, List.append_assoc, List.mem_append] at hsig ⊢
      rcases hsig with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)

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
        (Env.ofModule topoMod Γ) := by
  have hnd : topoMod.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (Bool.and_eq_true_iff.mp hacyc).1
  have hcalls : ∀ fn ∈ topoMod.fns,
      fn.callsOk (topoMod.fns.map Fn.sig ++ topoMod.externs.map Extern.sig) [] := by
    intro fn hfn
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
    have hc := Module.checkFnsCallsOk_ok topoMod.exits (topoMod.externs.map Extern.sig) []
      topoMod.fns pre fn post (Bool.and_eq_true_iff.mp hacyc).2 hsplit
    rw [hexits] at hc
    refine Fn.callsOk_mono (fun s hg => ?_) hc
    rcases List.mem_append.mp hg with h1 | h2
    · have hpre : s ∈ topoMod.fns.map Fn.sig := by
        rw [hsplit, List.map_append]; exact List.mem_append_left _ h1
      exact List.mem_append_left _ hpre
    · exact List.mem_append_right _ h2
  have hSemScc := vibesat_wasmSandboxEnv_le_semScc hv haux topoMod botEnv hexits hsub hcalls
    (fun i _ _ _ _ _ _ _ ⟨hm, _⟩ => by simp [hext] at hm)
  let Γ := Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv
  have hModOk : ModuleOk Γ topoMod := by
    refine Module.moduleOk_of_checkAcyclic hacyc
      (fun fn hfn => lowerModule_wf wm fn (hsub fn hfn)) ?_
    intro fn hfn xs m Q X hΓ
    rcases hΓ with ⟨_, hsem⟩ | ⟨hmemE, _⟩
    · rcases Env.lfp_post (sccOp_mono topoMod botEnv)
          fn.name fn.as fn.rs xs m Q X hsem with ⟨_, fn', hfn', hnm, ha, hr, hwp⟩
      have heq := fn_eq_of_mem_nodup (List.nodup_append.mp hnd).1 hfn hfn' hnm.symm
      subst heq; exact hwp
    · simp [hext] at hmemE
  refine ⟨hModOk, fun i f as bs xs m Q X ⟨hsig, hws⟩ => ?_⟩
  refine ⟨List.mem_append_left _ hsig, Or.inl ⟨hsig, hSemScc i f as bs xs m Q X ⟨hsig, hws⟩⟩⟩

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
  have hlegWasm := legalSig_vibesatWasmExt lt h32 h64
  have hlegSolve := legalSig_solve_bytes lt h64
  have hInl := LinkedCert.fnSpec_inlinePlan
    (mod := Full.vibesatHostModule) (plan := fullPlan) hostCert h vibesatHostEnv k_h
    hc_h hu vibesatHostModule_ok ?_ ?_ (fun _ hm => nomatch hm) vibesat_solve_bytes_mem_entry
  · rcases hInl with ⟨hdef, hfn⟩
    have hSigMem : ("vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
        Full.vibesatHostModule.sigs :=
      List.mem_append_left _ (List.mem_map_of_mem vibesat_solve_bytes_mem_entry)
    refine ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit hlegSolve.1 hlegSolve.2 hSigMem
      (fun args m Q X X' hE =>
        vibesatHostEnv_noExit _ vibesat_solve_bytes_mem_entry args m Q X X' hE)
      hfn⟩
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    dsimp only [vibesatWasmExtSig, XorGaussWasm.vibesat_wasm_extern, Extern.sig]
    refine Target.FnSpec.of_spec T (spec := vibesatWasmExternSpec)
      (spec' := legalEnv lt (Env.ofModule Full.vibesatHostModule vibesatHostEnv)
        "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32])
      hguest ?_
    rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, hX₀, hmemS, hΓ⟩
    rcases vibesatHostEnv_wasm_elim hΓ with ⟨rfl, rfl, hExt⟩
    rcases hExt with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
    have hargEq : args = xs₀ := eq_of_heq
      (HEq.trans (HEq.symm (heq_of_eq hxs₀))
        (HEq.trans
          (cast_heq (congrArg (Tup Val) has₀) (encodeTup lt [i64, i64, i32, i32, i32] xs₀))
          (encodeTup_heq_of_legalSig_eq lt hlegWasm.1 xs₀)))
    subst hargEq
    refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hp => ?_⟩
    have hretEq : cast (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys) = ys :=
      eq_of_heq (HEq.trans (cast_heq (congrArg (Tup Val) hbs₀) (encodeTup lt [i32, i64, i32] ys))
        (encodeTup_heq_of_legalSig_eq lt hlegWasm.2 ys))
    exact hretEq ▸ hQ₀ (encodeTup lt [i32, i64, i32] ys) m' ⟨ys, rfl, hpost ys m' hp⟩
  · constructor
    · intro p hp q hq _; rcases List.mem_singleton.mp hp with rfl
      rcases List.mem_singleton.mp hq with rfl; rfl
    · intro p hp hmem; rcases List.mem_singleton.mp hp with rfl
      have hnd := vibesatHostModule_namesNodup
      have hex : "vibesat_wasm_xorgauss" ∈ Full.vibesatHostModule.externs.map Extern.name :=
        List.mem_singleton.mpr rfl
      exact (List.nodup_append.mp hnd).2.2 _ hmem _ hex rfl

private theorem mem_sccChunksFns_of_mem_chunk {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {c : Chunk T lt exits nX} {f : Fn} :
    ∀ {cs : List (Chunk T lt exits nX)}, c ∈ cs → f ∈ c.fns → f ∈ sccChunksFns cs
  | [], hc, _ => nomatch hc
  | _ :: _, hc, hf => by
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact List.mem_append_left _ hf
      · exact List.mem_append_right _ (mem_sccChunksFns_of_mem_chunk hcs hf)

private theorem lowerFn_wasm_sig {wm : WModule} {wf : WFunc}
    (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] }) :
    (lowerFn wm wf).name = "vibesat_wasm_xorgauss" ∧
    (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
    (lowerFn wm wf).rs = [i32, i64, i32] := by
  simp [lowerFn, hnm, hty, wasmAbiResults, wasmRetSig]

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
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hsub' : ∀ f ∈ sccChunksFns guestChunks, f ∈ (lowerModule wm).fns := fun f hf =>
    hqm ▸ hsub f hf
  have hwfAll : ∀ f ∈ sccChunksFns guestChunks, f.Wf := fun f hf => lowerModule_wf wm f (hsub' f hf)
  have hsuppAll : ∀ f ∈ sccChunksFns guestChunks, f.earlyOpt.body.supportsSource lt = true := by
    intro f hf
    have hmemChunk : ∀ {cs : List (Chunk T lt [] 0)},
        (∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc) →
        f ∈ sccChunksFns cs →
        ∃ cc : CompiledChunk T lt [] 0, Chunk.acyc cc ∈ cs ∧ f ∈ cc.fs := by
      intro cs hc hmem'
      induction cs with
      | nil => nomatch hmem'
      | cons c cs ih =>
          obtain ⟨cc, rfl⟩ := hc c List.mem_cons_self
          dsimp only [sccChunksFns, Chunk.fns] at hmem'
          rcases List.mem_append.mp hmem' with hhd | htl
          · exact ⟨cc, List.mem_cons_self, hhd⟩
          · obtain ⟨cc', hmem'', hf'⟩ :=
              ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) htl
            exact ⟨cc', List.mem_cons_of_mem _ hmem'', hf'⟩
    obtain ⟨cc, _, hfc⟩ := hmemChunk hacyc hf
    exact cc.compiled.supportsSource f hfc
  have hlink := linkChunks_fnSpec h [] [] botEnv guestChunks k_g hc_g hu
    hext hcalls (by simpa using hnd) hwfAll hsuppAll (fun _ hm => nomatch hm)
    (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) (fun _ hm => nomatch hm)
    cEntry hcEntry (lowerFn wm wf) hfEntry
  have hwfSig := lowerFn_wasm_sig hnm hty
  have hleg := legalSig_vibesatWasmExt lt h32 h64
  have hSemLe := vibesat_wasmSandboxEnv_le_semChunks hv haux guestChunks [] botEnv
    hacyc hcalls hsub' (fun _ _ _ _ _ _ _ _ ⟨hm, _⟩ => nomatch hm)
  have hfn' : T.FnSpec h "vibesat_wasm_xorgauss"
      (fun args m Q X =>
        semChunks [] botEnv guestChunks
          "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32] [i32, i64, i32] args m Q
          fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      (cEntry.bound "vibesat_wasm_xorgauss") 0 := by
    have ha' : lt.legalSig (lowerFn wm wf).as = (lowerFn wm wf).as := by
      rw [hwfSig.2.1]; exact hleg.1
    have hb' : lt.legalSig (lowerFn wm wf).rs = (lowerFn wm wf).rs := by
      rw [hwfSig.2.2]; exact hleg.2
    have hlo := LinkRec.fnSpec_of_legalEnv_onlyFn ha' hb' hlink.2
    have hΓeq : HEq
        (fun (args : Tup Val (lowerFn wm wf).as) (m : Mem 64)
            (Q : Post (lowerFn wm wf).rs) (X : XPost) =>
          semChunks [] botEnv guestChunks (lowerFn wm wf).name (lowerFn wm wf).as
            (lowerFn wm wf).rs args m Q
            fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
        (fun (args : Tup Val [i64, i64, i32, i32, i32]) (m : Mem 64)
            (Q : Post [i32, i64, i32]) (X : XPost) =>
          semChunks [] botEnv guestChunks "vibesat_wasm_xorgauss" [i64, i64, i32, i32, i32]
            [i32, i64, i32] args m Q
            fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m') := by
      rcases hwfSig with ⟨h1, h2, h3⟩
      clear hlink hlo hSemLe hwfAll hsuppAll
      generalize hwf1 : (lowerFn wm wf).name = nm' at *
      generalize hwf2 : (lowerFn wm wf).as = as' at *
      generalize hwf3 : (lowerFn wm wf).rs = rs' at *
      subst h1 h2 h3; exact HEq.rfl
    exact fnSpec_cast_sig hwfSig.1 hwfSig.2.1 hwfSig.2.2 (congrArg cEntry.bound hwfSig.1) hΓeq hlo
  refine Target.FnSpec.of_spec T hfn' ?_
  intro xs m Q X hspec
  have hws := vibesat_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty hspec
  have hsigMem : ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      (sccChunksFns guestChunks).map Fn.sig ++ [] := by
    have hmemFn := mem_sccChunksFns_of_mem_chunk hcEntry hfEntry
    have hsigEq : (lowerFn wm wf).sig =
        ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) := by
      simp only [Fn.sig, hwfSig.1, hwfSig.2.1, hwfSig.2.2]
    exact hsigEq ▸ List.mem_append_left _ (List.mem_map_of_mem hmemFn)
  exact hSemLe xs.2.1.toNat "vibesat_wasm_xorgauss"
    [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q _ ⟨hsigMem, hws⟩

/-! ## 4. Whole-Module Linking (`scc_chunks`, `certScc`, `linked`, `closed`, `Eventually`) -/

/-- Generic SCC-chunk linking (`Arisca.WasmFull.linked_scc_chunks_full_fnSpec` analog): composes
arbitrary acyclic lowered-Wasm `guestChunks` (bounded by `guestBound`) with any `hostCert` for
`vibesatHostInlMod` via `linkChunks_fnSpec`, `mono_stack`, and `fnSpec_inlinePlan`. -/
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
        (hostCert.bound "vibesat_solve_bytes") 0 := by
  have hguest := vibesat_guestChunks_wasmExtern_fnSpec hdec haux hwf hnm hmem hty guestChunks
    hacyc hsub hext hcalls hnd hcEntry hfEntry h32 h64 h k_g hc_g hu
  exact vibesat_hostCert_solve_bytes_fnSpec hostCert h k_h hc_h hu h32 h64
    (Target.FnSpec.mono_stack T hguest hble hmax)

/-- Generic `LinkedCertScc` linking (`Arisca.WasmFull.linked_certScc_full_fnSpec` analog). -/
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
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  have hmemAll : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hfEntry
  have hfind : ∀ {cs : List (Chunk T lt [] 0)} {f : Fn},
      f ∈ sccChunksFns cs → ∃ c ∈ cs, f ∈ c.fns := by
    intro cs f hf
    induction cs with
    | nil => nomatch hf
    | cons c cs ih =>
        dsimp only [sccChunksFns] at hf
        rcases List.mem_append.mp hf with hhd | htl
        · exact ⟨c, List.mem_cons_self, hhd⟩
        · obtain ⟨c', hc', hf'⟩ := ih htl
          exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
  obtain ⟨cEntry, hcEntry, hfInC⟩ := hfind hmemAll
  have hwfnm : (lowerFn wm wf).name = "vibesat_wasm_xorgauss" := (lowerFn_wasm_sig hnm hty).1
  have hbdEq : guestCert.bound "vibesat_wasm_xorgauss" = cEntry.bound "vibesat_wasm_xorgauss" := by
    dsimp only [LinkedCertScc.bound]
    exact sccBound_eq_chunk guestCert.chunks hnd cEntry hcEntry
      (hwfnm ▸ List.mem_map_of_mem hfInC)
  exact vibesat_linked_scc_chunks_fnSpec hdec haux hwf hnm hmem hty guestCert.chunks hacyc
    (fun f hf => hsub f (guestCert.fns_eq ▸ hf)) hp.1 guestCert.callsCheck hnd
    hcEntry hfInC (hbdEq ▸ hble) hmax hostCert h k_g k_h hc_g hc_h hu h32 h64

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
  have ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have ⟨hModOk, hLe⟩ := vibesat_wasm_moduleOk_of_acyclic hv haux topoMod
    (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
  have hModOkParts := moduleOk_parts hModOk
  have hGSpec := LinkedCert.fnSpec guestCert h _ k_g hc_g hu
    hModOkParts.1 hModOkParts.2.1 hModOkParts.2.2
    (fun _ hm => nomatch hm)
    ⟨fun _ hm _ _ _ => (nomatch hm), fun _ hm => (nomatch hm)⟩
    (fun _ hm => nomatch hm) hfEntry
  have hwfSig := lowerFn_wasm_sig hnm hty
  have hleg := legalSig_vibesatWasmExt lt h32 h64
  have hGNoExit : T.FnSpec h "vibesat_wasm_xorgauss" vibesatWasmExternSpec
      (guestCert.bound "vibesat_wasm_xorgauss") 0 := by
    have hSigMem : ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        topoMod.sigs := by
      have hsig : (lowerFn wm wf).sig =
          ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) := by
        simp [Fn.sig, hwfSig.1, hwfSig.2.1, hwfSig.2.2]
      exact hsig ▸ List.mem_append_left _ (List.mem_map_of_mem hfEntry)
    have hSpecCast : T.FnSpec h "vibesat_wasm_xorgauss"
        (legalEnv lt (Env.ofModule topoMod (Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv))
          "vibesat_wasm_xorgauss" (lt.legalSig [i64, i64, i32, i32, i32])
          (lt.legalSig [i32, i64, i32]))
        (guestCert.bound "vibesat_wasm_xorgauss") 0 := by
      have hΓeq : HEq
          (legalEnv lt
            (Env.ofModule topoMod (Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv))
            (lowerFn wm wf).name (lt.legalSig (lowerFn wm wf).as) (lt.legalSig (lowerFn wm wf).rs))
          (legalEnv lt
            (Env.ofModule topoMod (Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv))
            "vibesat_wasm_xorgauss" (lt.legalSig [i64, i64, i32, i32, i32])
            (lt.legalSig [i32, i64, i32])) := by
        rcases hwfSig with ⟨h1, h2, h3⟩
        clear hModOk hLe hModOkParts hGSpec hSigMem
        generalize hwf1 : (lowerFn wm wf).name = nm' at *
        generalize hwf2 : (lowerFn wm wf).as = as' at *
        generalize hwf3 : (lowerFn wm wf).rs = rs' at *
        subst h1 h2 h3; exact HEq.rfl
      exact fnSpec_cast_sig hwfSig.1 (congrArg lt.legalSig hwfSig.2.1)
        (congrArg lt.legalSig hwfSig.2.2) (congrArg guestCert.bound hwfSig.1) hΓeq hGSpec.2
    have hTrans := fnSpec_of_legalEnv_legalSig_eq (M := topoMod)
      (Γ := Env.sccStep topoMod (Env.semScc topoMod botEnv) botEnv)
      hleg.1 hleg.2 hSigMem hSpecCast
    refine Target.FnSpec.of_spec T hTrans ?_
    intro xs m Q X hspec
    rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
    have hws := vibesat_wasmSandboxEnv_satisfies_extern wm hwf hnm hmem hty
      (X := fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')
      ⟨memBase, memLen, memCap, R, hinv, hpost⟩
    have hSigFn : ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        topoMod.fns.map Fn.sig := by
      have hsig : (lowerFn wm wf).sig =
          ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) := by
        simp [Fn.sig, hwfSig.1, hwfSig.2.1, hwfSig.2.2]
      exact hsig ▸ List.mem_map_of_mem hfEntry
    rcases hLe xs.2.1.toNat "vibesat_wasm_xorgauss"
        [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q
        (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m') ⟨hSigFn, hws⟩ with
      ⟨_, hstep⟩
    exact hstep
  exact vibesat_hostCert_solve_bytes_fnSpec hostCert h k_h hc_h hu h32 h64
    (Target.FnSpec.mono_stack T hGNoExit hble hmax)

/-- Construct a closed concrete `T.mach.Host` concatenating `guestCert.code ++ hostCert.code` and
prove `T.LabelsUnique` whenever guest names are `fnNameOk`, `Nodup`, and disjoint from host. -/
public noncomputable def vibesatClosedHost {T : Target} (L : TargetLayout T)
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
    T.LabelsUnique (vibesatClosedHost L guestCert hostCert hsmall) := by
  have hHostParts := checkLinkList_parts hostCert.linkCheck
  have hndH : (vibesatHostInlMod.fns.map Fn.name).Nodup :=
    hostCert.fns_eq ▸ (List.nodup_append.mp hHostParts.2.2.2.1).1
  have hokH : vibesatHostInlMod.fns.all (fun f => fnNameOk f.name) = true := by
    rw [List.all_eq_true]
    intro f hf
    exact List.all_eq_true.mp hHostParts.2.1 f.name (by
      rw [← hostCert.fns_eq]; exact List.mem_map_of_mem hf)
  have ⟨hmemG, huniqG⟩ := compileWith_code_labels hcl lt guestCert.compiled.compile_eq
    (guestCert.fns_eq ▸ hndG) (guestCert.fns_eq ▸ hokG)
  have ⟨hmemH, huniqH⟩ := compileWith_code_labels hcl lt hostCert.compiled.compile_eq
    (hostCert.fns_eq ▸ hndH) (hostCert.fns_eq ▸ hokH)
  have hmemG' : ∀ (i : Nat) (l : Sym), guestCert.code[i]? = some (T.frame.label l) →
      ∃ f ∈ topoMod.fns, l = f.name ∨ ∃ a, l = Rega.lname f.name a := by
    intro i l hi; obtain ⟨f, hf, hl⟩ := hmemG i l hi; exact ⟨f, guestCert.fns_eq ▸ hf, hl⟩
  have hmemH' : ∀ (i : Nat) (l : Sym), hostCert.code[i]? = some (T.frame.label l) →
      ∃ f ∈ vibesatHostInlMod.fns, l = f.name ∨ ∃ a, l = Rega.lname f.name a := by
    intro i l hi; obtain ⟨f, hf, hl⟩ := hmemH i l hi; exact ⟨f, hostCert.fns_eq ▸ hf, hl⟩
  have hdisjCross : ∀ {i j : Nat} {l : Sym},
      guestCert.code[i]? = some (T.frame.label l) →
      hostCert.code[j]? = some (T.frame.label l) → False := by
    intro i j l hi hj
    obtain ⟨f₁, hf₁, h₁⟩ := hmemG' i l hi
    obtain ⟨f₂, hf₂, h₂⟩ := hmemH' j l hj
    have hok₁ := List.all_eq_true.mp hokG f₁ hf₁
    have hok₂ := List.all_eq_true.mp hokH f₂ hf₂
    rcases h₁ with rfl | ⟨a, rfl⟩ <;> rcases h₂ with hnm | ⟨b, hnm⟩
    · exact hdisj f₁.name (List.mem_map_of_mem hf₁) (hnm ▸ List.mem_map_of_mem hf₂)
    · exact lname_ne_cross hok₁ hnm.symm
    · exact lname_ne_cross hok₂ hnm
    · have heq := (lname_inj_cross hok₁ hok₂ hnm).1
      exact hdisj f₁.name (List.mem_map_of_mem hf₁) (heq ▸ List.mem_map_of_mem hf₂)
  intro i j l hi hj
  rw [vibesatClosedHost, L.prog_layoutOf] at hi hj
  by_cases hic : i < guestCert.code.length <;> by_cases hjc : j < guestCert.code.length
  · rw [List.getElem?_append_left hic] at hi; rw [List.getElem?_append_left hjc] at hj
    exact huniqG i j l hi hj
  · rw [List.getElem?_append_left hic] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
    exact absurd hj (fun h' => hdisjCross hi h')
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
    rw [List.getElem?_append_left hjc] at hj
    exact absurd hi (fun h' => hdisjCross hj h')
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
    have heq := huniqH (i - guestCert.code.length) (j - guestCert.code.length) l hi hj
    omega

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
