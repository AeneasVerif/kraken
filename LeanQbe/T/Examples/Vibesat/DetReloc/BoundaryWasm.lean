/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.BoundaryLift
public import LeanQbe.T.Examples.Vibesat.DetReloc.DetEnv
public import LeanQbe.T.Examples.Kissat.DetReloc.Boundary
import LeanQbe.T.Examples.Vibesat.DetReloc.DetWasmWP
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.Search.CarveStages
import LeanQbe.T.Examples.Vibesat.Proofs.Search.vibesat_solve_bytes
import LeanQbe.T.Examples.Vibesat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.C0StepRules

/-!
# Vibesat Wasm-Level Boundary & Callee Relocatable Determinism (`Vibesat.DetReloc.BoundaryWasm`)

Covers:
- Section 0: Partition helpers, early exit (`vibesat_solve_bytes_early_eq`),
  `vibesatLinkedMod_opsDet`, and `runEnv` stepping combinators (`runEnv_vibesat_moduleOk`,
  `runEnv_vibesat_call_intro`).
- Section 1: `tblVibesatWasm` (all `6` callees of `vibesat_solve_bytes_wasm`, lifting
  `kissat_init_workspace` directly via `cal_tbl_solveBytes` + `memRel_vibesat_project012` +
  `interpFlat_frame` + `memRel_vibesat_unproject`) and `vibesat_solve_bytes_wasm_reloc_canon`.
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full

/-! ## 0. Partition, Early Exit (`fuel = 0` / `wlen < 3456`) & `runEnv` Helpers -/

private theorem mem_filter_iff_vb {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    a ∈ (m.filter fun k _ => pred k) ↔ a ∈ m ∧ pred a = true := by
  simp only [Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.getElem?_filter,
    Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some v => cases pred a <;> simp

private theorem get?_filter_eq_vb {m : Mem 64} {pred : BitVec 64 → Bool} {a : BitVec 64} :
    (m.filter fun k _ => pred k).get? a = if pred a then m.get? a else none := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_filter,
    Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some v => cases pred a <;> simp

private theorem partition012_union_vb {m : Mem 64} {pred : BitVec 64 → Bool} :
    (m.filter fun p _ => pred p).union (m.filter fun p _ => !pred p) = m := by
  apply Std.ExtHashMap.ext_getElem?; intro a
  simp only [union_eq, getElem?_union, Std.ExtHashMap.getElem?_filter, Std.ExtHashMap.getKey_eq]
  cases m[a]? with
  | none => simp
  | some v => cases pred a <;> simp

private theorem partition012_inter_vb {m : Mem 64} {pred : BitVec 64 → Bool} :
    (m.filter fun p _ => pred p).inter (m.filter fun p _ => !pred p) = ∅ := by
  rw [eq_empty_iff_forall_not_mem]; intro a ha
  rw [inter_eq, mem_inter_iff] at ha
  have h1 := (mem_filter_iff_vb.mp ha.1).2
  have h2 := (mem_filter_iff_vb.mp ha.2).2
  simp [h1] at h2

private theorem sep_filter_inDom012B {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hP_dom : ∀ mp, P mp → ∀ a ∈ mp, inDom kissatRelocCfg ρ a)
    (h1 : (P ⋆ R) m) :
    (P ⋆ fun x => ∃ mr, R mr ∧ x = mr.filter fun p _ => inDom012B ρ p)
      (m.filter fun p _ => inDom012B ρ p) := by
  rcases sep_iff.mp h1 with ⟨mp, mr, hu, hdj, hmp, hmr⟩
  have hmp_012 : ∀ a ∈ mp, inDom012B ρ a = true := fun a ha =>
    (inDom012B_iff hV a).mpr (hP_dom mp hmp a ha)
  have hm_eq : m.filter (fun p _ => inDom012B ρ p) =
      mp.union (mr.filter fun p _ => inDom012B ρ p) := by
    apply Std.ExtHashMap.ext_getElem?; intro a
    change (m.filter fun p _ => inDom012B ρ p).get? a =
      (mp.union (mr.filter fun p _ => inDom012B ρ p)).get? a
    rw [get?_filter_eq_vb, ← hu, Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      Std.ExtHashMap.get?_eq_getElem?, union_eq, getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,
      ← Std.ExtHashMap.get?_eq_getElem?, get?_filter_eq_vb]
    by_cases ha : a ∈ mp
    · have ht := hmp_012 a ha
      have hnot : a ∉ mr := fun hm =>
        eq_empty_iff_forall_not_mem.mp hdj a (by rw [inter_eq, mem_inter_iff]; exact ⟨ha, hm⟩)
      simp [ht, Std.ExtHashMap.getElem?_eq_none hnot]
    · have hmp_none : mp.get? a = none := by
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none ha]
      rw [hmp_none]; cases inDom012B ρ a <;> rfl
  have hdj' : mp.inter (mr.filter fun p _ => inDom012B ρ p) = ∅ := by
    rw [eq_empty_iff_forall_not_mem]; intro a ha
    rw [inter_eq, mem_inter_iff] at ha
    exact eq_empty_iff_forall_not_mem.mp hdj a
      (by rw [inter_eq, mem_inter_iff]; exact ⟨ha.1, (mem_filter_iff_vb.mp ha.2).1⟩)
  exact sep_iff.mpr ⟨mp, mr.filter fun p _ => inDom012B ρ p, hm_eq.symm, hdj', hmp, ⟨mr, hmr, rfl⟩⟩

private theorem dom_bytes_0 {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {p : BitVec 64} {bs : List UInt8}
    (hlo : (ρ.base 0).toNat ≤ p.toNat) (hhi : p.toNat + bs.length ≤ (ρ.base 0).toNat + ρ.size 0)
    {mp : Mem 64} (hmp : bytes p bs mp) : ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha; subst hmp; rw [mem_At_iff] at ha; rcases ha with ⟨i, hi, rfl⟩
  have hfit := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits 0 (by decide))
  have hplt := p.isLt; have hblt := (ρ.base 0).isLt
  refine ⟨0, by decide, p.toNat - (ρ.base 0).toNat + i, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dom_bytes_region012 {ρ : Placement} (hV : ValidPlacement vibesatRelocCfg ρ)
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {avail : Nat}
    (hlo : (ρ.base 0).toNat ≤ cnf_ptr.toNat)
    (hhi : cnf_ptr.toNat + cnfBytes.length ≤ (ρ.base 0).toNat + ρ.size 0)
    (hsz1 : ρ.size 1 = 3456) (hcarve : ρ.base 2 = ρ.base 1 + 3456#64)
    (hav : avail ≤ 3456 + ρ.size 2) {mp : Mem 64}
    (hmp : (bytes cnf_ptr cnfBytes ⋆ region (ρ.base 1) avail) mp) :
    ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha
  rcases sep_iff.mp hmp with ⟨mc, mw, hu, _, hmc, ⟨ws, hwl, rfl⟩⟩
  rw [← hu, union_eq, mem_union_iff] at ha
  rcases ha with ha_c | ha_w
  · exact dom_bytes_0 hV hlo hhi hmc a ha_c
  · rw [mem_At_iff] at ha_w
    rcases ha_w with ⟨i, hi, rfl⟩
    by_cases hi1 : i < 3456
    · exact ⟨1, by decide, i, by omega, rfl⟩
    · refine ⟨2, by decide, i - 3456, by omega, ?_⟩
      rw [hcarve, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, show 3456 + (i - 3456) = i by omega]

private theorem vibesat_totalRegionSize_v {carve : Bool} (inPtr workPtr : BitVec 64)
    {inLen wlen : Nat} (hsh : VibesatCarveShape carve wlen) :
    totalRegionSize vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) =
      if carve then inLen + wlen else inLen + wlen + 24 := by
  have hrange : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
  simp only [totalRegionSize, hrange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases carve
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change inLen + (3456 + ((wlen - 3456) + (0 + (24 + 0)))) = inLen + wlen + 24
    have := hsh.1; omega
  · simp only [↓reduceIte]
    have hs := hsh.2 rfl
    have hvm := vibesatVmBaseOff_bounds hs.1
    change inLen + (3456 + ((vibesatWasmMemOff wlen - 3456) +
      ((vibesatVmBaseOff wlen - vibesatWasmMemOff wlen) + ((wlen - vibesatVmBaseOff wlen) + 0)))) =
      inLen + wlen
    omega

private theorem relocMidFit_vibesat_to_kissat {ρ : Placement}
    (hfit : RelocMidFit vibesatRelocCfg ρ) : RelocMidFit kissatRelocCfg ρ := by
  have hT : totalRegionSize kissatRelocCfg ρ ≤ totalRegionSize vibesatRelocCfg ρ := by
    have hk : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
    have hv : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
    simp only [totalRegionSize, hk, hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hAk : 2 ^ kissatRelocCfg.maxAlignLog2 = 64 := by decide
  have hAv : 2 ^ vibesatRelocCfg.maxAlignLog2 = 64 := by decide
  have hNk : kissatRelocCfg.numRegions = 3 := rfl
  have hNv : vibesatRelocCfg.numRegions = 5 := rfl
  dsimp only [RelocMidFit] at hfit ⊢
  rw [hAk, hNk]; rw [hAv, hNv] at hfit
  have hk_le : (2 ^ 64 - totalRegionSize vibesatRelocCfg ρ - relocSlack - 1) / 64 ≤
      (2 ^ 64 - totalRegionSize kissatRelocCfg ρ - relocSlack - 1) / 64 :=
    Nat.div_le_div_right (by omega)
  have ht_div : totalRegionSize kissatRelocCfg ρ / 64 ≤ totalRegionSize vibesatRelocCfg ρ / 64 :=
    Nat.div_le_div_right hT
  have hprod : (4 * 3 * 3 + 3 * 3) * (2 * (totalRegionSize kissatRelocCfg ρ / 64 + 2)) ≤
      (4 * 5 * 5 + 3 * 5) * (2 * (totalRegionSize vibesatRelocCfg ρ / 64 + 2)) :=
    Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ht_div 2))
  exact ⟨by omega, by omega⟩

public theorem fnVibesatSolveBytes_mem {topoMod : Module} :
    fnVibesatSolveBytes ∈ (vibesatLinkedMod topoMod).fns := by
  refine List.mem_append_right _ ?_
  rw [vibesatHostFns_split]
  exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem (by decide)))

public theorem fnVibesatSolveBytesWasm_mem {topoMod : Module} :
    fnVibesatSolveBytesWasm ∈ (vibesatLinkedMod topoMod).fns := by
  refine List.mem_append_right _ ?_
  rw [vibesatHostFns_split]
  exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem (by decide)))

private theorem fnVibesatPreprocess_mem {topoMod : Module} :
    Vibesat.Src.Search.fns[0] ∈ (vibesatLinkedMod topoMod).fns := by
  refine List.mem_append_right _ ?_
  rw [vibesatHostFns_split]
  exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem (by decide)))

private theorem fnVibesatSearch_mem {topoMod : Module} :
    Vibesat.Src.Search.fns[2] ∈ (vibesatLinkedMod topoMod).fns := by
  refine List.mem_append_right _ ?_
  rw [vibesatHostFns_split]
  exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem (by decide)))

private def earlyExitSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (_, _, w, wl, fl, ()) m Q _ =>
    (fl = 0#64 ∨ (w.toNat % 8 = 0 ∧ wl.toNat < 3456)) ∧ Q (0#64, ()) m

private theorem vibesat_earlyExit_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) :
    ModuleOk (Env.ofTable
        [⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64], earlyExitSpec, true⟩])
      (vibesatLinkedMod topoMod) := by
  have hFull := vibesatFullModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  refine ⟨hFull.nodup, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf_fn, hcalls_fn, _⟩ := hFull.fnsOk pre fn post hsplit
  refine ⟨hwf_fn, hcalls_fn, fun xs m Q X hspec => ?_⟩
  rcases hspec with ⟨⟨hnm', has, hrs⟩, hc⟩ | hfalse
  · have hfnd := (List.nodup_append.mp hFull.nodup).1
    have hfn : fn ∈ (vibesatLinkedMod topoMod).fns := by rw [hsplit]; simp
    have heq : fn = fnVibesatSolveBytes :=
      fn_eq_of_name_eq hfnd hfn (fnVibesatSolveBytes_mem (topoMod := topoMod)) hnm'.symm
    subst heq
    have hee := ofTable_extract
      (tbl := [⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64], earlyExitSpec, true⟩])
      (e := ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64], earlyExitSpec, true⟩)
      List.mem_cons_self (by decide) rfl (by unfold earlyExitSpec; xfree)
      (Or.inl ⟨⟨hnm', has, hrs⟩, hc⟩)
    rcases xs with ⟨c, cl, w, wl, fl, ⟨⟩⟩
    rcases hee with ⟨hcond, hQ⟩
    rw [show fnVibesatSolveBytes.body = vibesat_solve_bytes_body from rfl]
    unfold Func.wp vibesat_solve_bytes_body
    c0_hstraight
    refine wp_jnz_iff (fl = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun _ => by c0_hstraight; exact hQ) fun hfl_ne => ?_
    have hwl_lt : w.toNat % 8 = 0 ∧ wl.toNat < 3456 :=
      hcond.resolve_left (fun hf => hfl_ne hf)
    c0_hstraight
    refine wp_jnz_iff (c = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (w = 0#64) (by simp [Arg.val, beq_iff_eq])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (~~~(0 : BitVec 64) - c < cl)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, BitVec.lt_def])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    refine wp_jnz_iff (~~~(0 : BitVec 64) - w < wl)
      (by dsimp only [Arg.val, BitVec.ult]; rw [decide_eq_true_eq, BitVec.lt_def])
      (fun _ => by c0_hstraight; exact hQ) fun _ => ?_
    c0_hstraight
    rw [bv64_mod8_0 hwl_lt.1, show (0 : BitVec 64) + 3456 = 3456 from rfl]
    have hlt' : wl < 3456 := by rw [BitVec.lt_def]; change wl.toNat < 3456; exact hwl_lt.2
    exact wp_jnz_true (by dsimp only [Arg.val, BitVec.ult]; exact decide_eq_true hlt')
      (by c0_hstraight; exact hQ)
  · exact nomatch hfalse.2

private theorem vibesatTailOpsDet :
    (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all Fn.exprOpsDet) =
      true := by
  t_kernel_rfl

public theorem vibesatLinkedMod_opsDet {topoMod : Module} (hops_g : topoMod.opsDet = true) :
    (vibesatLinkedMod topoMod).opsDet = true := by
  rw [Module.opsDet, List.all_eq_true]
  intro fn hfn
  change fn ∈ topoMod.fns ++ vibesatHostFns at hfn
  rcases List.mem_append.mp hfn with hg | hh
  · exact List.all_eq_true.mp hops_g fn hg
  · rw [vibesatHostFns_split] at hh
    rcases List.mem_append.mp hh with h40 | htl
    · exact List.all_eq_true.mp kissatModule_opsDet fn (kissat40Fns_sub_kissat h40)
    · exact Fn.opsDet_of_exprOpsDet
        (vibesatHostModule_wf fn (by
          dsimp only [vibesatHostModule]; rw [vibesatHostFns_split]
          exact List.mem_append_right _ htl))
        (List.all_eq_true.mp vibesatTailOpsDet fn htl)

public theorem vibesat_solve_bytes_early_eq {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true)
    {cnfPtr workPtr fuel : BitVec 64} {cnfLen wlen : Nat} {m : Mem 64}
    (hcond : fuel = 0#64 ∨ (workPtr.toNat % 8 = 0 ∧ wlen < 3456)) :
    detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
      ((0#64, ()), m) := by
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  have hModOk :=
    vibesat_earlyExit_moduleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hsig_mem : ("vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      (vibesatLinkedMod topoMod).sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (fnVibesatSolveBytes_mem (topoMod := topoMod)))
  have hspec : Env.ofModule (vibesatLinkedMod topoMod)
      (Env.ofTable [⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        earlyExitSpec, true⟩])
      "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
    refine ⟨hsig_mem, Or.inl ⟨⟨rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl⟩⟩⟩
    rcases hcond with rfl | ⟨hal, hlt⟩
    · exact .inl rfl
    · refine .inr ⟨hal, ?_⟩
      rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt
  have hwp := hModOk.ofModule.wp_mem (fnVibesatSolveBytes_mem (topoMod := topoMod)) hspec
  obtain ⟨_, res, m', hrun, hok⟩ :=
    interpFn_terminates_of_wp hModOk rfl (fnVibesatSolveBytes_mem (topoMod := topoMod)) hwp
  rw [detOutcome_eq_of_interpFn hrun, hok.1, hok.2]; rfl

public theorem runEnv_vibesat_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hops_g : topoMod.opsDet = true) :
    ModuleOk (runEnv (vibesatLinkedMod topoMod)) (vibesatLinkedMod topoMod) := by
  have hFull := vibesatFullModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hops := vibesatLinkedMod_opsDet hops_g
  refine ⟨hFull.nodup, fun pre fn post hsplit => ?_⟩
  have ⟨hwf_fn, hcalls_fn, _⟩ := hFull.fnsOk pre fn post hsplit
  have hfn : fn ∈ (vibesatLinkedMod topoMod).fns := by rw [hsplit]; simp
  exact ⟨hwf_fn, hcalls_fn, fun xs m Q X h =>
    runEnv_wp_of_mem hFull.nodup hops (fun _ _ _ _ _ _ _ hr => hr) hfn hwf_fn xs m Q X h⟩

public theorem runEnv_vibesat_call_intro {M : Module} (hnd : M.namesNodup)
    {fn : Fn} (hfn : fn ∈ M.fns) {args : Tup Val fn.as} {m : Mem 64}
    {P : Post fn.rs} {X : XPost} {f0 : Nat} {r0 : Tup Val fn.rs} {m0 : Mem 64}
    (hdet0 : interpFn M f0 fn args m = .ok r0 m0) (hp : P r0 m0) :
    (Env.ofModule M (runEnv M)) fn.name fn.as fn.rs args m P X :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
   ⟨fn.body, f0, .ok r0 m0, lookupFn_of_mem hnd hfn, hdet0, (fun h => by cases h), hp⟩⟩

/-! ## 1. `tblVibesatWasm` Callees & `vibesat_solve_bytes_wasm_reloc_canon` -/

@[expose] public def tblVibesatWasm : SigTable :=
  [ ("kissat_init_workspace",
      mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304])
  , ("kissat_parse_dimacs_body", mkSig [kHdr, kInPtr] [kScal])
  , ("vibesat_preprocess_m6", mkSig [kHdr, kOptVmCtx] [kScal])
  , ("vibesat_search_m6", hdrScalSig 1 1)
  , ("kissat_extend", hdrScalSig 1 0)
  , ("kissat_check_model", mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) ]

private theorem bnd_vibesat_solve_bytes_wasm_chk :
    fnVibesatSolveBytesWasm.relocCheckEntry vibesatRelocCfg tblVibesatWasm.lookup .empty
      vibesatSolveBytesWasmSig = true := by
  t_kernel_rfl

private theorem vibesat_fnRelocLockstep {topoMod : Module} {guestTbl : SigTable}
    {guestHints : Sym → BlockHints}
    (hnd_k : kissatModule.namesNodup)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    {fn : Fn} (hfn : fn ∈ (vibesatLinkedMod topoMod).fns) {sig : RelocSig}
    (hsig : vibesatHostPhaseTbl.lookup fn.name = some sig) :
    FnRelocLockstep vibesatRelocCfg (vibesatLinkedMod topoMod) fn sig := by
  have hcal := vibesat_calleeRelocChecked hnd_k hnd hg_tbl_dom hg_disj_tbl hGuestChk
  have hnd_full := vibesatLinkedMod_namesNodup hnd
  have hsig_full : vibesatFullSigs guestTbl fn.name = some sig := by
    simp only [vibesatFullSigs, hsig, Option.some_or]
  obtain ⟨hints, hchk⟩ :=
    hcal fn.name fn.as fn.rs fn.body sig (lookupFn_of_mem hnd_full hfn) hsig_full
  exact Fn.relocCheck_lockstep hcal hchk

private theorem vibesat_boundary_callee {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement vibesatRelocCfg ρ₁)
    (hV₂ : ValidPlacement vibesatRelocCfg ρ₂)
    (hsz : ∀ r < vibesatRelocCfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hfit : RelocMidFit vibesatRelocCfg ρ₁)
    {fn : Fn} (hfn : fn ∈ (vibesatLinkedMod topoMod).fns) {sig : RelocSig}
    (hsig : vibesatHostPhaseTbl.lookup fn.name = some sig)
    (htr_arg : sig.argKinds.all RKind.isTransitive = true)
    (htr_ret : sig.retKinds.all RKind.isTransitive = true)
    (hmove : ∀ xs₁ m₁ Q₁,
      vibesatDetEnv topoMod ρ₁ fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      ∀ ρ xs m, ValidPlacement vibesatRelocCfg ρ →
        (∀ r < vibesatRelocCfg.numRegions, ρ₁.size r = ρ.size r) →
        TupValRel vibesatRelocCfg ρ₁ ρ sig.argKinds fn.as xs₁ xs →
        MemRel vibesatRelocCfg ρ₁ ρ m₁ m →
        ∃ Q, vibesatDetEnv topoMod ρ fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod) (fun g => if g == fn.name then some sig else none) := by
  have hnd_full := vibesatLinkedMod_namesNodup hnd
  refine calleeBoundary_of_fn hnd_full hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  have hlock := vibesat_fnRelocLockstep full_moduleOk.nodup hnd hg_tbl_dom hg_disj_tbl
    hGuestChk hfn hsig
  obtain ⟨r₂, m₂', h2, _, _, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hV₁ hV₂ hsz hfit vibesatRelocCfg_fieldRangesScalar
      htr_arg htr_ret hargs hm h1
      (fun ρ xs m hV hsz' ha' hm' => by
        obtain ⟨Q, hQ⟩ := hmove xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' ha' hm'
        have hOk := vibesatDetModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd ρ
        exact hOk.interpFn_not_ub rfl hfn hQ fuel₁)
  exact ⟨fuel₁, r₂, m₂', h2, hret, hm'⟩

private theorem kHdr_eq_v {ρ₁ ρ₂ : Placement} {x₁ x₂ : BitVec 64}
    (h : ValRel vibesatRelocCfg ρ₁ ρ₂ kHdr i64 x₁ x₂) :
    x₁ = ρ₁.base 1 + 2304#64 ∧ x₂ = ρ₂.base 1 + 2304#64 := by
  dsimp only [kHdr, ValRel] at h
  rcases h with ⟨_, o, hlo, hhi, _, _, rfl, rfl⟩
  have ho : o = 2304 := by omega
  subst ho; exact ⟨rfl, rfl⟩

private theorem kInPtr_rel_v {ρ₁ ρ₂ : Placement}
    (hV₁ : ValidPlacement vibesatRelocCfg ρ₁) (hV₂ : ValidPlacement vibesatRelocCfg ρ₂)
    (hsz0 : ρ₁.size 0 = ρ₂.size 0) {c₁ e₁ c₂ e₂ : BitVec 64} {len : Nat}
    (hc : ValRel vibesatRelocCfg ρ₁ ρ₂ kInPtr i64 c₁ c₂)
    (he : ValRel vibesatRelocCfg ρ₁ ρ₂ kInPtr i64 e₁ e₂)
    (he_eq : e₁ = c₁ + BitVec.ofNat 64 len) (hfit₁ : c₁.toNat + len < 2 ^ 64) :
    InRIn ρ₁ c₁ len ∧ c₂ = c₁ + ρ₁.delta ρ₂ 0 ∧
      e₂ = c₂ + BitVec.ofNat 64 len ∧ c₂.toNat + len < 2 ^ 64 := by
  dsimp only [kInPtr, ValRel, PtrBndRel] at hc he
  rcases hc with ⟨_, _, o1, _, ho1, rfl, rfl⟩
  rcases he with ⟨_, _, o2, _, ho2, rfl, he2⟩
  have hf₁ := hV₁.fits 0 (by decide)
  have hf₂ := hV₂.fits 0 (by decide)
  have hb0₁ : (ρ₁.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₁.base 0).toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hb0₂ : (ρ₁.base 0 + BitVec.ofNat 64 o2).toNat = (ρ₁.base 0).toNat + o2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have he_nat := congrArg BitVec.toNat he_eq
  rw [hb0₂, BitVec.toNat_add, hb0₁, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he_nat
  have hle : o1 + len ≤ ρ₁.size 0 := by omega
  have ho2_eq : o2 = o1 + len := by omega
  have hshift : ρ₂.base 0 + BitVec.ofNat 64 o1 =
      (ρ₁.base 0 + BitVec.ofNat 64 o1) + ρ₁.delta ρ₂ 0 := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 o1), ← BitVec.add_assoc,
      Placement.base_add_delta]
  have h2_nat : (ρ₂.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₂.base 0).toNat + o1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨by omega, by omega⟩, hshift, ?_, by omega⟩
  rw [he2, ho2_eq, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]

private theorem sep_eq_subst_v {P Q : Mem 64 → Prop} {r m : Mem 64}
    (h1 : (P ⋆ Eq r) m) (h2 : Q r) : (P ⋆ Q) m :=
  sep_mono_r (fun _ hx => Eq.subst hx h2) h1

private theorem strip_arr_tag_v {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) {m₁ m₂ : Mem 64}
    (hm : MemRel vibesatRelocCfg ρ₁ ρ₂ m₁ m₂) {h : FullHdr} (a : ArrayFieldTag)
    (ha_in : DataArrInRData ρ₁ h a) {t : Ty} (ht : t = a.elemTy) (xs : List (Val t))
    (hxlen : t.bytes * xs.length = a.elemTy.bytes * expectedArrLen h a)
    {Q_rem : Mem 64 → Prop} (h1 : (array (t := t) (a.ptr h) xs ⋆ Q_rem) m₁) :
    let h' := relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
    ∃ rf₁ rf₂ : Mem 64,
      Q_rem rf₁ ∧ (array (t := t) (a.ptr h') xs ⋆ Eq rf₂) m₂ ∧
      MemRel vibesatRelocCfg ρ₁ ρ₂ rf₁ rf₂ := by
  subst ht
  have hin : InRData ρ₁ (a.ptr h) (a.elemTy.bytes * xs.length) := by
    rw [hxlen, Nat.mul_comm]; exact ha_in
  have hr2 := hvp.valid₁.fits 2 (by decide)
  have hlo := hin.1; have hhi := hin.2
  have hplt := (a.ptr h).isLt; have hb2lt := (ρ₁.base 2).isLt
  obtain ⟨off, hoff, hp_eq⟩ :
      ∃ off, off + a.elemTy.bytes * xs.length ≤ ρ₁.size 2 ∧
        a.ptr h = ρ₁.base 2 + BitVec.ofNat 64 off :=
    ⟨(a.ptr h).toNat - (ρ₁.base 2).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega⟩
  have hbytes : ∀ m, array (t := a.elemTy) (a.ptr h) xs m ↔
      bytes (a.ptr h) (bytesOf xs) m := fun m => by
    have hfit : a.elemTy.bytes * xs.length ≤ 2 ^ 64 := by omega
    exact ⟨fun hx => (@array_eq_bytesOf a.elemTy (a.ptr h) xs hfit m hx).symm,
      fun hx => hx ▸ @array_bytes a.elemTy (a.ptr h) xs hfit⟩
  let h' := relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
  have hptr_eq : a.ptr h' = a.ptr h + ρ₁.delta ρ₂ 2 :=
    ArrayFieldTag.ptr_relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) a
  have hin_bs : InRData ρ₁ (a.ptr h) (bytesOf xs).length := by
    rw [bytesOf_length]; exact hin
  obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ :=
    memRel_vibesat_bytes_rdata_strip hvp hm hin_bs
      (sep_mono (fun _ hx => (hbytes _).mp hx) h1)
  have hbytes2 : ∀ m, bytes (a.ptr h') (bytesOf xs) m ↔
      array (t := a.elemTy) (a.ptr h') xs m := fun m => by
    have hs2 := hvp.sameSize 2 (by decide)
    have hfit2 := hvp.valid₂.fits 2 (by decide)
    have hfit' : a.elemTy.bytes * xs.length ≤ 2 ^ 64 := by
      have ha1 := hin.1; have ha2 := hin.2
      change (ρ₁.base 2).toNat ≤ (a.ptr h).toNat at ha1
      change (a.ptr h).toNat + a.elemTy.bytes * xs.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2 at ha2
      have hnat' : (a.ptr h').toNat = (ρ₂.base 2).toNat + off := by
        rw [hptr_eq, hp_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off),
          ← BitVec.add_assoc, Placement.base_add_delta, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨fun hx => hx ▸ @array_bytes a.elemTy (a.ptr h') xs hfit',
      fun hx => (@array_eq_bytesOf a.elemTy (a.ptr h') xs hfit' m hx).symm⟩
  rw [← hptr_eq] at hm2
  exact ⟨rf1, rf2, hrem, sep_mono (fun _ hx => (hbytes2 _).mp hx) hm2, hmrel⟩

private theorem cal_vibesat_lift_kissat40 {topoMod : Module}
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    (hfit_k : RelocMidFit kissatRelocCfg ρ₁)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {fn : Fn} (hfn : fn ∈ kissat40Fns) {sig : RelocSig}
    (hsig_tbl : tblSolveBytes.lookup fn.name = some sig)
    (hargs_k : ∀ xs₁ xs₂,
      TupValRel vibesatRelocCfg ρ₁ ρ₂ sig.argKinds fn.as xs₁ xs₂ →
      ∀ m₁ Q₁, (vibesatDetEnv topoMod ρ₁) fn.name fn.as fn.rs xs₁ m₁ Q₁ (fun _ _ _ _ => False) →
      TupValRel kissatRelocCfg ρ₁ ρ₂ sig.argKinds fn.as xs₁ xs₂ ∧
      ∃ Q₀, detEnv ρ₁ fn.name fn.as fn.rs xs₁ (m₁.filter fun p _ => inDom012B ρ₁ p) Q₀
        (fun _ _ _ _ => False))
    (hret_v : ∀ r₁ r₂,
      TupValRel kissatRelocCfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ →
      TupValRel vibesatRelocCfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod) (fun g => if g == fn.name then some sig else none) := by
  have hnd_full := vibesatLinkedMod_namesNodup hnd
  have hfn_v : fn ∈ (vibesatLinkedMod topoMod).fns := kissat40Fns_sub_vibesat hfn
  have hfn_k : fn ∈ kissatModule.fns := kissat40Fns_sub_kissat hfn
  have hcal_k := cal_tbl_solveBytes (validPlacement_vibesat_to_kissat hvp.valid₁)
    (validPlacement_vibesat_to_kissat hvp.valid₂)
    (fun r hr => hvp.sameSize r (by change r < 3 at hr; change r < 5; omega))
    hfit_k hcarve₁ hcarve₂
  refine calleeBoundary_of_fn hnd_full hfn_v fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  obtain ⟨hargs', Q₀, hdet₀⟩ := hargs_k xs₁ xs₂ hargs m₁ Q₁ hΓ
  let m1_0 := m₁.filter fun p _ => inDom012B ρ₁ p
  let m1_34 := m₁.filter fun p _ => !inDom012B ρ₁ p
  let m2_0 := m₂.filter fun p _ => inDom012B ρ₂ p
  let m2_34 := m₂.filter fun p _ => !inDom012B ρ₂ p
  have hm0 := memRel_vibesat_project012 hvp hm
  have hmod_k : Env.ofModule kissatModule (detEnv ρ₁) fn.name fn.as fn.rs xs₁ m1_0 Q₀
      (fun _ _ _ _ => False) :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn_k), hdet₀⟩
  obtain ⟨body, hlook_k, hrel_k⟩ :=
    hcal_k fn.name fn.as fn.rs sig hsig_tbl xs₁ xs₂ m1_0 m2_0 Q₀ hmod_k hargs' hm0
  have hbody_eq : body = fn.body := by
    have hl := lookupFn_of_mem full_moduleOk.nodup hfn_k
    rw [hl] at hlook_k; exact (Option.some.inj hlook_k).symm
  subst hbody_eq
  obtain ⟨_, fk, hrun_k1⟩ := detOutcome_spec (kissatDetModuleOk ρ₁) rfl hfn_k hdet₀
  have hrun_k1' : interpFunc kissatModule fk fn.body xs₁ m1_0 =
      .ok (detOutcome kissatModule fn xs₁ m1_0).1 (detOutcome kissatModule fn xs₁ m1_0).2 :=
    hrun_k1
  obtain ⟨f2, r2, m2_k', hrun_k2, htv_k, hm'_k⟩ := hrel_k fk _ _ hrun_k1'
  have hm1_u : m1_0.union m1_34 = m₁ := partition012_union_vb
  have hm1_dj : m1_0.inter m1_34 = ∅ := partition012_inter_vb
  obtain ⟨_, hframe1⟩ := interpFlat_frame hm1_dj hrun_k1'
  rw [hm1_u] at hframe1
  have hv_run1 : interpFn (vibesatLinkedMod topoMod) fk fn xs₁ m₁ =
      .ok (detOutcome kissatModule fn xs₁ m1_0).1
        ((detOutcome kissatModule fn xs₁ m1_0).2.union m1_34) :=
    interpFn_kissat40_to_vibesat hnd hfn hframe1
  have heq1 := interpFn_det_result h1 (by intro hc; cases hc) hv_run1 (by intro hc; cases hc)
  have hm2_u : m2_0.union m2_34 = m₂ := partition012_union_vb
  have hm2_dj : m2_0.inter m2_34 = ∅ := partition012_inter_vb
  obtain ⟨_, hframe2⟩ := interpFlat_frame hm2_dj hrun_k2
  rw [hm2_u] at hframe2
  have hv_run2 : interpFn (vibesatLinkedMod topoMod) f2 fn xs₂ m₂ = .ok r2 (m2_k'.union m2_34) :=
    interpFn_kissat40_to_vibesat hnd hfn hframe2
  refine ⟨f2, r2, m2_k'.union m2_34, hv_run2, ?_, ?_⟩
  · have hr1_eq : r₁ = (detOutcome kissatModule fn xs₁ m1_0).1 := by cases heq1; rfl
    rw [hr1_eq]; exact hret_v _ _ htv_k
  · have hm1'_eq : m₁' = (detOutcome kissatModule fn xs₁ m1_0).2.union m1_34 := by cases heq1; rfl
    rw [hm1'_eq]; exact memRel_vibesat_unproject hvp hm hm'_k

private theorem fnMem_internal11_v : Kissat.Src.Internal.fns[11] ∈ kissat40Fns := by
  unfold kissat40Fns; simp [List.getElem_mem]

private theorem fnMem_parse4_v {topoMod : Module} :
    Kissat.Src.Parse.fns[4] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [List.getElem_mem])

private theorem fnMem_extend4_v {topoMod : Module} :
    Kissat.Src.Extend.fns[4] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [List.getElem_mem])

private theorem fnMem_dimacs7_v {topoMod : Module} :
    Kissat.Src.Dimacs.fns[7] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat (by unfold kissat40Fns; simp [List.getElem_mem])

private theorem detNewSpecs_nodup_vb (ρ₁ : Placement) :
    ((detNewSpecs ρ₁).map SpecEntry.name).Nodup := by
  change overridden12Names.Nodup; decide

private theorem cal_vibesat_init_workspace {topoMod : Module}
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂)
    (hfit_k : RelocMidFit kissatRelocCfg ρ₁)
    (hsz1 : ρ₁.size 1 = 3456)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_init_workspace" then
        some (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304])
        else none) := by
  have hfn : Kissat.Src.Internal.fns[11] ∈ kissat40Fns := fnMem_internal11_v
  refine cal_vibesat_lift_kissat40 hnd hvp hfit_k hcarve₁ hcarve₂ hfn
    (sig := mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304])
    (by t_kernel_rfl) ?_ ?_
  · rintro ⟨c₁, ce₁, w₁, wl₁, fl₁, ⟨⟩⟩ ⟨c₂, ce₂, w₂, wl₂, fl₂, ⟨⟩⟩
      ⟨hc, hce, hw, hwl, hfl, _⟩ m₁ Q₁ hΓ
    have hdet : detEnv ρ₁ "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
        (c₁, ce₁, w₁, wl₁, fl₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
      (Env.override_pos (by decide : "kissat_init_workspace" ∈ vibesatKissat7Names)).mp hΓ
    have hsp := ofTable_extract
      (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        detInitWorkspaceSpec ρ₁, true⟩)
      (by simp [detNewSpecs]) (detNewSpecs_nodup_vb ρ₁) rfl
      (by unfold detInitWorkspaceSpec; xfree) hdet
    rcases hsp with ⟨cbs, R, hcw, hav_rd, hce_eq, hcfit, hwfit, hm1, _⟩
    have hwork_eq : w₁ = ρ₁.base 1 := by
      dsimp only [kWork, ValRel] at hw
      rcases hw with ⟨_, o, hlo, hhi, _, _, rfl, _⟩
      have : o = 0 := by omega
      subst this; exact BitVec.add_zero _
    subst hwork_eq
    obtain ⟨hin, _, _, _⟩ := kInPtr_rel_v hvp.valid₁ hvp.valid₂
      (hvp.sameSize 0 (by decide)) hc hce hce_eq hcfit
    have hk_tot : totalRegionSize kissatRelocCfg ρ₁ = ρ₁.size 0 + (3456 + (ρ₁.size 2 + 0)) := by
      have hr : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
      simp only [totalRegionSize, hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hsz1]
    have hwl_k : ValRel kissatRelocCfg ρ₁ ρ₂ (.scal (.baseCap 1 0)) i64 wl₁ wl₂ := by
      dsimp only [ValRel, ScalRel] at hwl ⊢
      rcases hwl with ⟨rfl, hsc⟩
      exact ⟨rfl, by
        simp only [hk_tot]
        exact ⟨by decide, hsc.2.1, Nat.le_trans hav_rd (by omega), hsc.2.2.2.1, hsc.2.2.2.2⟩⟩
    refine ⟨⟨⟨by decide, hc.2⟩, ⟨by decide, hce.2⟩, ⟨by decide, hw.2⟩, hwl_k, hfl, trivial⟩,
      fun _ _ => True, detEnv_has_init_workspace ρ₁ _ _ _ _
        ⟨cbs, fun x => ∃ mr, R mr ∧ x = mr.filter fun p _ => inDom012B ρ₁ p,
         hcw, hav_rd, hce_eq, hcfit, hwfit, ?_, fun _ _ _ => trivial,
         fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩
    exact sep_filter_inDom012B hvp.valid₁ (fun _ hm' a ha =>
      dom_bytes_region012 hvp.valid₁ hin.1 hin.2 hsz1 hcarve₁ hav_rd hm' a ha)
      (sep_cast hm1 (by ac_rfl))
  · rintro ⟨r₁, ⟨⟩⟩ ⟨r₂, ⟨⟩⟩ ⟨hr, _⟩
    exact ⟨⟨Nat.lt_of_lt_of_le hr.1 (by decide), hr.2⟩, trivial⟩

private theorem cal_vibesat_parse_dimacs_body {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints} {ρ₁ ρ₂ : Placement}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_parse_dimacs_body" then some (mkSig [kHdr, kInPtr] [kScal])
        else none) := by
  refine vibesat_boundary_callee hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hg_tbl_dom hg_disj_tbl hGuestChk hvp.valid₁ hvp.valid₂ hvp.sameSize hfit
    (fnMem_parse4_v (topoMod := topoMod)) (sig := mkSig [kHdr, kInPtr] [kScal])
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_parse_dimacs_body", [i64, i64], [i64], detParseDimacsBodySpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup_vb ρ₁) rfl
    (by unfold detParseDimacsBodySpec; xfree)
    ((Env.override_pos (f := "kissat_parse_dimacs_body") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ce₁, ⟨⟩⟩; rcases xs with ⟨hp, ce, ⟨⟩⟩
  rcases hargs with ⟨hhp, hce, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hhp
  rcases hdet with ⟨cp₁, cbs, i0, h, ext, vs, R, hInCnf, hAll, hpre, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  have hs0 := hsz' 0 (by decide)
  have hcp_rel : ValRel vibesatRelocCfg ρ₁ ρ kInPtr i64 cp₁ (cp₁ + ρ₁.delta ρ 0) := by
    have hfit0 := hvp.valid₁.fits 0 (by decide)
    have hcplt := cp₁.isLt; have hb0lt := (ρ₁.base 0).isLt
    have hcnf1 := hInCnf.1; have hcnf2 := hInCnf.2
    obtain ⟨off, hoff, hcp_eq⟩ :
        ∃ off, off + cbs.length ≤ ρ₁.size 0 ∧ cp₁ = ρ₁.base 0 + BitVec.ofNat 64 off :=
      ⟨cp₁.toNat - (ρ₁.base 0).toNat, by omega, by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega⟩
    have hsh :
        ρ.base 0 + BitVec.ofNat 64 off = (ρ₁.base 0 + BitVec.ofNat 64 off) + ρ₁.delta ρ 0 := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
        Placement.base_add_delta]
    refine ⟨Nat.zero_lt_succ _, by decide, off, Nat.zero_le _, by omega, hcp_eq, ?_⟩
    rw [← hcp_eq] at hsh; exact hsh.symm
  obtain ⟨_, _, hce_eq, hc_fit2⟩ :=
    kInPtr_rel_v hvp.valid₁ hV hs0 hcp_rel hce hpre.cend_eq hpre.cnf_fit
  have hm1' : (bytes cp₁ cbs ⋆ (ParseM6Mem (ρ₁.base 1 + 2304#64) h ext vs ⋆ R)) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨r_a, rf2a, hr_a, hm2a, hrel_a⟩ :=
    memRel_vibesat_bytes_in_strip hvp' hm hInCnf.1 hInCnf.2 hm1'
  have hm1_m6 : ((Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆
      array64 ((ρ₁.base 1 + 2304#64) - 2304#64) ext ⋆
      ArrSet h Spec.Parse.parseArrs vs) ⋆ R) r_a := by
    dsimp only [ParseM6Mem] at hr_a; exact hr_a
  obtain ⟨_, rf2b, _, hm2b, _⟩ := memRel_vibesat_m6Mem_strip hvp' hrel_a hpre.m6.2
    hpre.lens (fun a _ => hAll a) hm1_m6
  let δ₀ := ρ₁.delta ρ 0
  let δ₂ := ρ₁.delta ρ 2
  let h' := relocateFullHdr h δ₀ δ₂
  have hm_m6' : (ParseM6Mem (ρ.base 1 + 2304#64) h' ext vs ⋆ Eq rf2b) rf2a := hm2b
  have hm_full : (bytes (cp₁ + δ₀) cbs ⋆ ParseM6Mem (ρ.base 1 + 2304#64) h' ext vs ⋆ Eq rf2b) m :=
    sep_cast (sep_eq_subst_v hm2a hm_m6') (by ac_rfl)
  have hpre' : ParseBodyPre (ρ.base 1 + 2304#64) ce (cp₁ + δ₀) cbs i0 h' ext vs :=
    { m6 := m6Geom_relocate (validPlacement_vibesat_to_kissat hV) rfl hpre.m6.2
      bounds := parseHdrBounds_relocate h δ₀ δ₂ hpre.bounds
      lens := arrLensOk_relocate h δ₀ δ₂ hpre.lens
      cend_eq := hce_eq
      cnf_fit := hc_fit2
      i0_le := hpre.i0_le
      header_ok := hpre.header_ok
      cur_vars_eq := hpre.cur_vars_eq
      d_cur_eq := by
        change h.d.cur + δ₀ = (cp₁ + δ₀) + BitVec.ofNat 64 i0
        rw [hpre.d_cur_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i0),
          ← BitVec.add_assoc]
      cur_level_zero := hpre.cur_level_zero
      trail_end_zero := hpre.trail_end_zero
      propagated_zero := hpre.propagated_zero
      arena_len_zero := hpre.arena_len_zero
      oom_zero := hpre.oom_zero
      probing_zero := hpre.probing_zero
      inconsistent_zero := hpre.inconsistent_zero
      values_zero := hpre.values_zero
      wvec_zero := hpre.wvec_zero
      sparse := parseSparseInv_relocate h δ₀ δ₂ hpre.sparse }
  have hInCnf' : InRIn ρ (cp₁ + δ₀) cbs.length := by
    have hfit0_1 := hvp.valid₁.fits 0 (by decide)
    have hfit0_2 := hV.fits 0 (by decide)
    have hcplt := cp₁.isLt; have hb0lt := (ρ₁.base 0).isLt
    have hc1 := hInCnf.1; have hc2 := hInCnf.2
    obtain ⟨off, hoff, hcp_eq⟩ : ∃ off, off + cbs.length ≤ ρ₁.size 0 ∧
        cp₁ = ρ₁.base 0 + BitVec.ofNat 64 off :=
      ⟨cp₁.toNat - (ρ₁.base 0).toNat, by omega, by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega⟩
    have hsh : ρ.base 0 + BitVec.ofNat 64 off = cp₁ + δ₀ := by
      rw [hcp_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off),
        ← BitVec.add_assoc, Placement.base_add_delta]
    rw [← hsh]
    have hnat : (ρ.base 0 + BitVec.ofNat 64 off).toNat = (ρ.base 0).toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  exact ⟨fun _ _ => True, vibesatDetEnv_has_kissat7 (by decide) (detEnv_has_parse_dimacs_body ρ)
    _ _ _ _ ⟨cp₁ + δ₀, cbs, i0, h', ext, vs, Eq rf2b, hInCnf',
      fun a => DataArrInRData.relocate (validPair_vibesat_to_kissat hvp') (hAll a),
      hpre', hm_full, fun _ _ _ _ _ _ _ => trivial⟩⟩

private theorem wasmMemInv_mono {b : Bool} {vmCtx memBase memLen memCap : BitVec 64}
    {P₁ P₂ : Mem 64 → Prop} {m : Mem 64} (hle : ∀ hm, P₁ hm → P₂ hm)
    (h : WasmMemInv b vmCtx memBase memLen memCap P₁ m) :
    WasmMemInv b vmCtx memBase memLen memCap P₂ m := by
  cases b
  · dsimp only [WasmMemInv] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hle m h
  · dsimp only [WasmMemInv] at h ⊢; simp only [↓reduceIte] at h ⊢
    exact ⟨h.1, sep_mono_r hle h.2⟩

private theorem cal_vibesat_preprocess_m6 {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints} {ρ₁ ρ₂ : Placement}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "vibesat_preprocess_m6" then some (mkSig [kHdr, kOptVmCtx] [kScal])
        else none) := by
  refine vibesat_boundary_callee hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hg_tbl_dom hg_disj_tbl hGuestChk hvp.valid₁ hvp.valid₂ hvp.sameSize hfit
    (fnVibesatPreprocess_mem (topoMod := topoMod)) (sig := mkSig [kHdr, kOptVmCtx] [kScal])
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨hp₁, vm₁, ⟨⟩⟩; rcases xs with ⟨hp, vm, ⟨⟩⟩
  have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "vibesat_preprocess_m6" [i64, i64] [i64]
      (hp₁, vm₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
    (Env.override_pos (by decide : "vibesat_preprocess_m6" ∈ _)).mp
      ((Env.override_neg (by decide : "vibesat_preprocess_m6" ∉ vibesatKissat7Names)).mp hΓ)
  have hdet := ofTable_extract
    (e := ⟨"vibesat_preprocess_m6", [i64, i64], [i64], detVibesatPreprocessSpec ρ₁, true⟩)
    (by unfold vibesatDetSpecs; simp) (vibesatDetSpecs_nodup ρ₁) rfl
    (by unfold detVibesatPreprocessSpec; xfree) h1
  rcases hargs with ⟨hhp, hvm, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hhp
  rcases hdet with ⟨F0, h, ext, vs, memBase₁, memLen, memCap, R, hAll, hSwp, hmb, hm6, hb, hl,
    hsp, hcl, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  have hvp3 : ValidPair kissatRelocCfg ρ₁ ρ := validPair_vibesat_to_kissat hvp'
  obtain ⟨rf1, rf2, hrem1, hwm2, hmrel1⟩ :=
    memRel_wasmMemInv_strip hvp' hm hvm hmb hm1
  obtain ⟨_, rf2', _, hm2', _⟩ :=
    memRel_vibesat_m6SwpMem_strip hvp' hmrel1 hm6.2 hl (fun a _ => hAll a) hSwp hrem1
  have hvm_ne : vm ≠ 0#64 → vm₁ ≠ 0#64 := by
    intro hne h0
    dsimp only [kOptVmCtx, ValRel] at hvm
    rcases hvm with ⟨_, ⟨_, h0b⟩ | hvm_r⟩
    · exact hne h0b
    · have hvm1 : vm₁ = ρ₁.base 4 + 0#64 := hvm_r.2.1
      rw [h0, BitVec.add_zero] at hvm1; exact absurd hvm1.symm (hvp.valid₁.nonnull 4 (by decide))
  refine ⟨fun _ _ => True, vibesatDetEnv_has_preprocess topoMod ρ _ _ _ _
    ⟨F0, _, ext, vs, if vm₁ = 0#64 then memBase₁ else ρ.base 3, memLen, memCap, Eq rf2',
     fun a => DataArrInRData.relocate hvp3 (hAll a),
     SwpSchedInRData.relocate hvp3 hSwp,
     fun hne => ⟨by simp [hvm_ne hne], by rw [← hsz' 3 (by decide)]; exact (hmb (hvm_ne hne)).2⟩,
     m6Geom_relocate (validPlacement_vibesat_to_kissat hV) rfl hm6.2,
     searchHdrBounds_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hb,
     arrLensOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hl,
     searchSparseInv_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hsp, hcl,
     wasmMemInv_mono (fun _ hx => Eq.subst hx hm2') hwm2,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

private theorem cal_vibesat_search_m6 {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints} {ρ₁ ρ₂ : Placement}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "vibesat_search_m6" then some (hdrScalSig 1 1) else none) := by
  refine vibesat_boundary_callee hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hg_tbl_dom hg_disj_tbl hGuestChk hvp.valid₁ hvp.valid₂ hvp.sameSize hfit
    (fnVibesatSearch_mem (topoMod := topoMod)) (sig := hdrScalSig 1 1)
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "vibesat_search_m6" [i64] [i64]
      (hp₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
    (Env.override_pos (by decide : "vibesat_search_m6" ∈ _)).mp
      ((Env.override_neg (by decide : "vibesat_search_m6" ∉ vibesatKissat7Names)).mp hΓ)
  have hdet := ofTable_extract
    (e := ⟨"vibesat_search_m6", [i64], [i64], detSearchSpec ρ₁, true⟩)
    (by unfold vibesatDetSpecs; simp) (vibesatDetSpecs_nodup ρ₁) rfl
    (by unfold detSearchSpec; xfree) h1
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hhp
  rcases hdet with ⟨F0, h, ext, vs, R, hAll, hSwp, hm6, hb, hl, hsp, hcl, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  have hvp3 : ValidPair kissatRelocCfg ρ₁ ρ := validPair_vibesat_to_kissat hvp'
  obtain ⟨_, rf2, _, hm2, _⟩ :=
    memRel_vibesat_m6SwpMem_strip hvp' hm hm6.2 hl (fun a _ => hAll a) hSwp hm1
  exact ⟨fun _ _ => True, vibesatDetEnv_has_search topoMod ρ _ _ _ _
    ⟨F0, _, ext, vs, Eq rf2,
      fun a => DataArrInRData.relocate hvp3 (hAll a),
      SwpSchedInRData.relocate hvp3 hSwp,
      m6Geom_relocate (validPlacement_vibesat_to_kissat hV) rfl hm6.2,
      searchHdrBounds_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hb,
      arrLensOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hl,
      searchSparseInv_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hsp, hcl, hm2,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

private theorem cal_vibesat_extend {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints} {ρ₁ ρ₂ : Placement}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_extend" then some (hdrScalSig 1 0) else none) := by
  refine vibesat_boundary_callee hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hg_tbl_dom hg_disj_tbl hGuestChk hvp.valid₁ hvp.valid₂ hvp.sameSize hfit
    (fnMem_extend4_v (topoMod := topoMod)) (sig := hdrScalSig 1 0)
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := ⟨"kissat_extend", [i64], [], detExtendSpec ρ₁, true⟩)
    (by simp [detNewSpecs]) (detNewSpecs_nodup_vb ρ₁) rfl
    (by unfold detExtendSpec; xfree)
    ((Env.override_pos (f := "kissat_extend") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hhp
  rcases hdet with ⟨h, vals, fl, ext, R, hAll, hok, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  have hm1' : (Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.extend_stk ext ⋆ R)))) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨_, r1, s0, hr1, hm2_0, hrel0⟩ := memRel_vibesat_fullHdr_strip hvp' hm (hd₁ := h) hm1'
  let h' := relocateFullHdr h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2)
  have hlen_vals : i8.bytes * vals.length = ArrayFieldTag.values.elemTy.bytes *
      expectedArrLen h .values := by
    dsimp only [expectedArrLen, ArrayFieldTag.elemTy]; rw [hok.vals_len]
  have hlen_fl : i32.bytes * fl.length = ArrayFieldTag.flags.elemTy.bytes *
      expectedArrLen h .flags := by
    dsimp only [expectedArrLen, ArrayFieldTag.elemTy]; rw [hok.fl_len]
  have hlen_ext : i32.bytes * ext.length = ArrayFieldTag.extend_stk.elemTy.bytes *
      expectedArrLen h .extend_stk := by
    dsimp only [expectedArrLen, ArrayFieldTag.elemTy]; rw [hok.ext_len]
  obtain ⟨r2, s1, hr2, hm2_1, hrel1⟩ :=
    strip_arr_tag_v hvp' hrel0 .values (hAll .values) rfl vals hlen_vals hr1
  obtain ⟨r3, s2, hr3, hm2_2, hrel2⟩ :=
    strip_arr_tag_v hvp' hrel1 .flags (hAll .flags) rfl fl hlen_fl hr2
  obtain ⟨_, s3, _, hm2_3, _⟩ :=
    strip_arr_tag_v hvp' hrel2 .extend_stk (hAll .extend_stk) rfl ext hlen_ext hr3
  have hm_out : (Eq (h'.At (ρ.base 1 + 2304#64)) ⋆ array (t := i8) h'.values vals ⋆
      array (t := i32) h'.flags fl ⋆ array (t := i32) h'.extend_stk ext ⋆ Eq s3) m := by
    have k2 := sep_eq_subst_v hm2_2 hm2_3
    have k1 := sep_eq_subst_v hm2_1 k2
    exact sep_cast (sep_eq_subst_v hm2_0 k1) (by ac_rfl)
  exact ⟨fun _ _ => True, vibesatDetEnv_has_kissat7 (by decide) (detEnv_has_extend ρ) _ _ _ _
    ⟨h', vals, fl, ext, Eq s3,
      fun a => DataArrInRData.relocate (validPair_vibesat_to_kissat hvp') (hAll a),
      extendStackOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hok,
      hm_out, fun _ _ _ _ => trivial⟩⟩

private theorem cal_vibesat_check_model {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints} {ρ₁ ρ₂ : Placement}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_check_model" then
        some (mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) else none) := by
  refine vibesat_boundary_callee hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hg_tbl_dom hg_disj_tbl hGuestChk hvp.valid₁ hvp.valid₂ hvp.sameSize hfit
    (fnMem_dimacs7_v (topoMod := topoMod))
    (sig := mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal])
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨c₁, e₁, d₁, v₁, mv₁, ⟨⟩⟩; rcases xs with ⟨c, e, d, v, mv, ⟨⟩⟩
  have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "kissat_check_model" [i64, i64, i64, i64, i64] [i64]
      (c₁, e₁, d₁, v₁, mv₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
    (Env.override_pos (by decide : "kissat_check_model" ∈ _)).mp
      ((Env.override_neg (by decide : "kissat_check_model" ∉ vibesatKissat7Names)).mp hΓ)
  have hdet := ofTable_extract
    (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64],
      detVibesatCheckModelSpec ρ₁, true⟩)
    (by unfold vibesatDetSpecs; simp) (vibesatDetSpecs_nodup ρ₁) rfl
    (by unfold detVibesatCheckModelSpec; xfree) h1
  rcases hargs with ⟨hc, he, hd, hv_r, ⟨rfl, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hd
  rcases hdet with ⟨dm, cbs, vbs, R, hInV, he_eq, hc_fit, hmv_le, hv_le, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  obtain ⟨hin, hc_sh, he_sh, hc_fit2⟩ :=
    kInPtr_rel_v hvp.valid₁ hV (hsz' 0 (by decide)) hc he he_eq hc_fit
  dsimp only [kDataPtr, ValRel] at hv_r
  rcases hv_r with ⟨_, hv_sh⟩
  have hm1' : (bytes c₁ cbs ⋆ (Eq (dm.At (ρ₁.base 1 + 2304#64)) ⋆ (bytes v₁ vbs ⋆ R))) m₁ :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨r1, _, hr1, hm2_0, hrel0⟩ :=
    memRel_vibesat_bytes_in_strip hvp' hm hin.1 hin.2 hm1'
  rw [← hc_sh] at hm2_0
  obtain ⟨_, _, _, hr2, hm2_1, hrel1⟩ := memRel_vibesat_dimacs_strip hvp' hrel0 (d₁ := dm) hr1
  obtain ⟨_, s2, _, hm2_2, _⟩ := memRel_vibesat_bytes_rdata_strip hvp' hrel1 hInV hr2
  rw [← hv_sh] at hm2_2
  have hInV' : InRData ρ v vbs.length := by
    have hfit2_1 := hvp.valid₁.fits 2 (by decide)
    have hfit2_2 := hV.fits 2 (by decide)
    have hvlt := v₁.isLt; have hb1 := (ρ₁.base 2).isLt
    have hiv1 := hInV.1; have hiv2 := hInV.2
    change (ρ₁.base 2).toNat ≤ v₁.toNat at hiv1
    change v₁.toNat + vbs.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2 at hiv2
    obtain ⟨off, hoff, hp_eq⟩ : ∃ off, off + vbs.length ≤ ρ₁.size 2 ∧
        v₁ = ρ₁.base 2 + BitVec.ofNat 64 off :=
      ⟨v₁.toNat - (ρ₁.base 2).toNat, by omega, by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega⟩
    rw [hv_sh, hp_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off),
      ← BitVec.add_assoc, Placement.base_add_delta]
    have hsz2 := hsz' 2 (by decide)
    have hnat : (ρ.base 2 + BitVec.ofNat 64 off).toNat = (ρ.base 2).toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  have hm_out : (bytes c cbs ⋆ Eq ({ dm with cur := dm.cur + ρ₁.delta ρ 0 }.At
      (ρ.base 1 + 2304#64)) ⋆ bytes v vbs ⋆ Eq s2) m :=
    sep_cast (sep_eq_subst_v hm2_0 (sep_eq_subst_v hm2_1 hm2_2)) (by ac_rfl)
  exact ⟨fun _ _ => True, vibesatDetEnv_has_check_model topoMod ρ _ _ _ _
    ⟨_, cbs, vbs, Eq s2, hInV', he_sh, hc_fit2, hmv_le, hv_le, hm_out,
      fun _ _ _ _ _ _ => trivial⟩⟩

private theorem cal_cons_vb {c : RelocCfg} {ρ₁ ρ₂ : Placement} {Γ : Env} {M : Module}
    {name : Sym} {sig : RelocSig} {rest : SigTable}
    (hhead : CalleeBoundaryReloc c ρ₁ ρ₂ Γ M (fun g => if g == name then some sig else none))
    (htail : CalleeBoundaryReloc c ρ₁ ρ₂ Γ M (SigTable.lookup rest)) :
    CalleeBoundaryReloc c ρ₁ ρ₂ Γ M (SigTable.lookup ((name, sig) :: rest)) := by
  have heq : SigTable.lookup ((name, sig) :: rest) =
      (fun g => (if g == name then some sig else none).or (SigTable.lookup rest g)) := by
    funext g
    dsimp only [SigTable.lookup]
    by_cases h : name = g
    · subst h; simp
    · have h1 : (name == g) = false := beq_false_of_ne h
      have h2 : (g == name) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]
      rcases rest with _ | ⟨⟨nm, sig'⟩, _⟩
      · rfl
      · by_cases h' : nm = g
        · subst h'; simp [List.lookup]
        · have h3 : (nm == g) = false := beq_false_of_ne h'
          have h4 : (g == nm) = false := beq_false_of_ne (Ne.symm h')
          simp [List.lookup, h3, h4]
  rw [heq]; exact hhead.union htail

private theorem cal_tbl_vibesat_wasm {wm : WModule} {topoMod : Module} {wf : WFunc}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints} {ρ₁ ρ₂ : Placement}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁)
    (hsz1 : ρ₁.size 1 = 3456)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod) (SigTable.lookup tblVibesatWasm) := by
  have hnil : CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod) (SigTable.lookup ([] : SigTable)) := CalleeBoundaryReloc.empty
  let c6 := cal_cons_vb (cal_vibesat_check_model hv haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hvp hfit) hnil
  let c5 := cal_cons_vb (cal_vibesat_extend hv haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hvp hfit) c6
  let c4 := cal_cons_vb (cal_vibesat_search_m6 hv haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hvp hfit) c5
  let c3 := cal_cons_vb (cal_vibesat_preprocess_m6 hv haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hvp hfit) c4
  let c2 := cal_cons_vb (cal_vibesat_parse_dimacs_body hv haux hsub hacyc hext hexits hwf hnm hmem
    hty hfEntry hnd hg_tbl_dom hg_disj_tbl hGuestChk hvp hfit) c3
  exact cal_cons_vb (cal_vibesat_init_workspace hnd hvp (relocMidFit_vibesat_to_kissat hfit)
    hsz1 hcarve₁ hcarve₂) c2

private theorem wasmMemInv_recombine_region {carve : Bool} {inPtr workPtr memLen' : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hfit_w : workPtr.toNat + wlen < 2 ^ 64) (hsh : VibesatCarveShape carve wlen)
    (hinv : if carve then
      WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen)) memLen'
        (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wlen) ⋆
          (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wlen ⋆ emp) hm) m) :
    ∃ wOut : List UInt8, wOut.length = wlen ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
  cases hcarve : carve <;> rw [hcarve] at hinv
  · simp only [Bool.false_eq_true, ↓reduceIte, WasmMemInv, sep_emp, Solver.solveBytesMem] at hinv
    have hrev : (region workPtr wlen ⋆ bytes inPtr cnfBytes) m := by
      rw [sep_comm]; exact hinv
    obtain ⟨wOut, hwlen, hm⟩ := region_sep_elim hrev
    have hm' : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
      change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) m at hm
      rw [sep_comm]; exact hm
    exact ⟨wOut, hwlen, hm'⟩
  · simp only [↓reduceIte, WasmMemInv] at hinv
    rcases hinv with ⟨_, hm_cells⟩
    have hs := hsh.2 hcarve
    have hvm := vibesatVmBaseOff_bounds hs.1
    have hwb_b := vibesatWasmBytes_bounds wlen
    let off_w := vibesatWasmMemOff wlen
    let wbytes := vibesatWasmBytes wlen
    let off_v := vibesatVmBaseOff wlen
    let b2 := workPtr + BitVec.ofNat 64 off_w
    let b3 := b2 + BitVec.ofNat 64 wbytes
    let gap1 := off_v - (off_w + wbytes)
    let vm := workPtr + BitVec.ofNat 64 off_v
    let tailRem := wlen - (off_v + 24)
    have hwb_le_v : wbytes ≤ off_v := by dsimp only [wbytes, vibesatWasmBytes]; omega
    have hwo_le : off_w + wbytes ≤ off_v := by dsimp only [off_w, vibesatWasmMemOff]; omega
    have hwb_lt : wbytes < 2 ^ 64 := by omega
    have hwb_toNat : (BitVec.ofNat 64 wbytes).toNat = wbytes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwb_lt]
    have hsum : off_w + (wbytes + (gap1 + (24 + tailRem))) = wlen := by omega
    have hm_cells' : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
          cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m := by
      rw [hwb_toNat] at hm_cells
      have hm_c0 : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
            cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆ region b2 wbytes ⋆
          (solveBytesMem inPtr workPtr cnfBytes off_w ⋆
            (region b3 gap1 ⋆ region (vm + 24#64) tailRem))) m := hm_cells
      dsimp only [Solver.solveBytesMem] at hm_c0
      framecalc using hm_c0
    have hm_r24 : (region vm 24 ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m :=
      sep_mono (fun _ h => cells3_to_region24 h) hm_cells'
    have h1 := region_split (a := vm) (n1 := 24) (n2 := tailRem) (by
      have hvm_nat : vm.toNat = workPtr.toNat + off_v := by
        dsimp only [vm, off_v]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega)
    have h2 := region_split (a := b3) (n1 := gap1) (n2 := 24 + tailRem) (by
      have hb3_nat : b3.toNat = workPtr.toNat + off_w + wbytes := by
        dsimp only [b3, b2, off_w, wbytes]
        rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      omega)
    have h3 := region_split (a := b2) (n1 := wbytes) (n2 := gap1 + (24 + tailRem)) (by
      have hb2_nat : b2.toNat = workPtr.toNat + off_w := by
        dsimp only [b2, off_w]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega)
    have h4 := region_split (a := workPtr) (n1 := off_w)
      (n2 := wbytes + (gap1 + (24 + tailRem))) (by omega)
    have hvm_eq : b3 + BitVec.ofNat 64 gap1 = vm := by
      dsimp only [b3, b2, vm, gap1]
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        show off_w + (wbytes + (off_v - (off_w + wbytes))) = off_v by omega]
    have ht : (bytes inPtr cnfBytes ⋆
        (region workPtr off_w ⋆ (region b2 wbytes ⋆
          (region b3 gap1 ⋆ (region vm 24 ⋆ region (vm + 24#64) tailRem))))) m := by
      framecalc using hm_r24
    rw [← h1, ← hvm_eq, ← h2, ← show b2 + BitVec.ofNat 64 wbytes = b3 from rfl, ← h3,
      ← show workPtr + BitVec.ofNat 64 off_w = b2 from rfl, ← h4, hsum] at ht
    have hrev : (region workPtr wlen ⋆ bytes inPtr cnfBytes) m := by
      rw [sep_comm]; exact ht
    obtain ⟨wOut, hwlen, hm⟩ := region_sep_elim hrev
    have hm' : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
      change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) m at hm
      rw [sep_comm]; exact hm
    exact ⟨wOut, hwlen, hm'⟩

public theorem vibesat_solve_bytes_wasm_reloc_canon {wm : WModule} {topoMod : Module}
    {wf : WFunc} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    {carve : Bool} {inPtr₁ workPtr₁ inPtr₂ workPtr₂ fuel : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat} {m₁ m₂ : Mem 64}
    (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = []) (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hg_tbl_dom : ∀ g, (guestTbl.lookup g).isSome = true → g ∈ topoMod.fns.map Fn.name)
    (hg_disj_tbl : ∀ g, (guestTbl.lookup g).isSome = true →
      g ∉ Vibesat.Src.Full.vibesatHostFns.map Fn.name ∧
      (g = "vibesat_wasm_xorgauss" → guestTbl.lookup g = some wasmExtRelocSig))
    (hGuestChk : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hbuf₁ : DetBuffersFit inPtr₁ workPtr₁ cnfBytes.length wlen)
    (hdj₁ : DisjointBytes inPtr₁ cnfBytes.length workPtr₁ wlen)
    (hbuf₂ : DetBuffersFit inPtr₂ workPtr₂ cnfBytes.length wlen)
    (hdj₂ : DisjointBytes inPtr₂ cnfBytes.length workPtr₂ wlen)
    (hsh : VibesatCarveShape carve wlen)
    (hm_rel : MemRel vibesatRelocCfg
      (vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ cnfBytes.length wlen)
      (vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ cnfBytes.length wlen) m₁ m₂)
    (hm₁_inv : if carve then
      WasmMemInv true (workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr₁ + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
        (BitVec.ofNat 64 (vibesatWasmBytes wlen)) (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (fun hm => (solveBytesMem inPtr₁ workPtr₁ cnfBytes (vibesatWasmMemOff wlen) ⋆
          (region (workPtr₁ + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr₁ + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m₁
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr₁ workPtr₁ cnfBytes wlen ⋆ emp) hm) m₁)
    (hm₂_inv : if carve then
      WasmMemInv true (workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
        (workPtr₂ + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
        (BitVec.ofNat 64 (vibesatWasmBytes wlen)) (BitVec.ofNat 64 (vibesatWasmBytes wlen))
        (fun hm => (solveBytesMem inPtr₂ workPtr₂ cnfBytes (vibesatWasmMemOff wlen) ⋆
          (region (workPtr₂ + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr₂ + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m₂
    else
      WasmMemInv false 0#64 0#64 0#64 0#64
        (fun hm => (solveBytesMem inPtr₂ workPtr₂ cnfBytes wlen ⋆ emp) hm) m₂) :
    let ρ₁ := vibesatPlacementOfBuffers carve inPtr₁ workPtr₁ cnfBytes.length wlen
    let ρ₂ := vibesatPlacementOfBuffers carve inPtr₂ workPtr₂ cnfBytes.length wlen
    let ka := if carve then vibesatWasmMemOff wlen else wlen
    let vm₁ := if carve then ρ₁.base 4 else 0#64
    let vm₂ := if carve then ρ₂.base 4 else 0#64
    let res₁ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 ka, fuel, vm₁, ()) m₁
    let res₂ := detOutcome (vibesatLinkedMod topoMod) fnVibesatSolveBytesWasm
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 ka, fuel, vm₂, ()) m₂
    res₁.1 = res₂.1 ∧
    MemRel vibesatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 ∧
    ∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wlen ∧ wOut₂.length = wlen ∧
      (bytes inPtr₁ cnfBytes ⋆ bytes workPtr₁ wOut₁) res₁.2 ∧
      (bytes inPtr₂ cnfBytes ⋆ bytes workPtr₂ wOut₂) res₂.2 ∧
      vibesatScalarBytesEq wOut₁ wOut₂ ∧
      (res₁.1.1 = 10#64 →
        extractSolverModel workPtr₁ wOut₁ = extractSolverModel workPtr₂ wOut₂) := by
  intro ρ₁ ρ₂ ka vm₁ vm₂ res₁ res₂
  have hV₁ := vibesatPlacementOfBuffers_valid hbuf₁ hdj₁ hsh
  have hV₂ := vibesatPlacementOfBuffers_valid hbuf₂ hdj₂ hsh
  have hsz := vibesatPlacementOfBuffers_sameSize carve inPtr₁ workPtr₁ inPtr₂ workPtr₂
    cnfBytes.length wlen
  have hfit := vibesatPlacementOfBuffers_relocMidFit hbuf₁ hsh
  have hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64 := rfl
  have hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64 := rfl
  have hcal := cal_tbl_vibesat_wasm hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
    hg_tbl_dom hg_disj_tbl hGuestChk ⟨hV₁, hV₂, hsz⟩ hfit rfl hcarve₁ hcarve₂
  have hka_le : ka ≤ wlen := by
    cases hcarve : carve <;> simp only [ka, hcarve, Bool.false_eq_true, ↓reduceIte]
    · exact Nat.le_refl _
    · have hs := hsh.2 hcarve
      have hvm := vibesatVmBaseOff_bounds hs.1
      omega
  have hka_sz : ka = 3456 + ρ₁.size 2 := by
    cases hcarve : carve <;> simp only [ka, ρ₁, vibesatPlacementOfBuffers, hcarve,
      Bool.false_eq_true, ↓reduceIte]
    · have := hsh.1; omega
    · have := (hsh.2 hcarve).2.1; omega
  have hka_sz₂ : ka = 3456 + ρ₂.size 2 := by
    rw [← hsz 2 (by decide)]; exact hka_sz
  have mk_spec : ∀ (inPtr workPtr : BitVec 64)
      (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
      (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
      {m : Mem 64}
      (hm_inv : if carve then
        WasmMemInv true (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen))
          (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen))
          (BitVec.ofNat 64 (vibesatWasmBytes wlen)) (BitVec.ofNat 64 (vibesatWasmBytes wlen))
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes (vibesatWasmMemOff wlen) ⋆
            (region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
              BitVec.ofNat 64 (vibesatWasmBytes wlen))
              (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
            region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
              (wlen - (vibesatVmBaseOff wlen + 24)))) hm) m
      else
        WasmMemInv false 0#64 0#64 0#64 0#64
          (fun hm => (solveBytesMem inPtr workPtr cnfBytes wlen ⋆ emp) hm) m),
      let ρ := vibesatPlacementOfBuffers carve inPtr workPtr cnfBytes.length wlen
      let vm := if carve then ρ.base 4 else 0#64
      vibesatDetEnv topoMod ρ "vibesat_solve_bytes_wasm" [i64, i64, i64, i64, i64, i64] [i64]
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 ka, fuel, vm, ()) m
        (fun rs m' =>
          (rs.1 = 10#64 → ∃ vp mv_w : BitVec 64,
            loadVal m' i64 (workPtr + 2368#64) = some vp ∧
            loadVal m' i64 (workPtr + 2304#64) = some mv_w ∧
            3456 ≤ (vp - workPtr).toNat ∧
            (vp - workPtr).toNat + 2 * mv_w.toNat ≤ ka) ∧
          ∃ wOut : List UInt8, wOut.length = wlen ∧ (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m')
        (fun _ _ _ _ => False) := by
    intro inPtr workPtr hbuf hdj m hm_inv ρ vm
    have hV := vibesatPlacementOfBuffers_valid hbuf hdj hsh
    have hInCnf : InRIn ρ inPtr cnfBytes.length := ⟨Nat.le_refl _, by
      change inPtr.toNat + cnfBytes.length ≤ inPtr.toNat + cnfBytes.length; omega⟩
    have hka_sz_ρ : ka = 3456 + ρ.size 2 := by
      cases hcarve : carve <;> simp only [ka, ρ, vibesatPlacementOfBuffers, hcarve,
        Bool.false_eq_true, ↓reduceIte]
      · have := hsh.1; omega
      · have := (hsh.2 hcarve).2.1; omega
    have hPre : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr (BitVec.ofNat 64 ka)
        cnfBytes ka :=
      ⟨rfl, rfl, hbuf.in_fit, by have := hbuf.work_fit; omega⟩
    cases hcarve : carve
    · simp only [hcarve, Bool.false_eq_true, ↓reduceIte] at hm_inv ka vm ⊢
      have hvm0 : vm = 0#64 := by simp [vm, hcarve]
      have hka_w : ka = wlen := by simp [ka, hcarve]
      have hPre' : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr
          (BitVec.ofNat 64 wlen) cnfBytes wlen := by
        simpa [hka_w] using hPre
      rw [hvm0, hka_w]
      exact vibesatDetEnv_has_solve_bytes_wasm topoMod ρ _ _ _ _
        ⟨cnfBytes, wlen, 0#64, 0#64, 0#64, emp, hV, hInCnf, rfl,
          by simp [ρ, hcarve, vibesatPlacementOfBuffers]; have := hsh.1; omega, rfl,
          Or.inl rfl, hPre', hm_inv, fun r memLen' m' _ _ h10 hm' =>
          ⟨fun hr => by simpa [hka_w] using h10 hr,
            wasmMemInv_recombine_region (carve := false) (memLen' := 0#64) hbuf.work_fit
              (hcarve ▸ hsh)
              (by dsimp only [WasmMemInv] at hm' ⊢
                  simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢; exact hm')⟩⟩
    · simp only [hcarve, ↓reduceIte] at hm_inv ka vm ⊢
      have hs := hsh.2 hcarve
      have hvm := vibesatVmBaseOff_bounds hs.1
      have hwb_b := vibesatWasmBytes_bounds wlen
      have hvm4 : vm = workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) := by
        simp [vm, hcarve, ρ, vibesatPlacementOfBuffers]
      have hka_o : ka = vibesatWasmMemOff wlen := by simp [ka, hcarve]
      have hPre' : SolveBytesPre inPtr (BitVec.ofNat 64 cnfBytes.length) workPtr
          (BitVec.ofNat 64 (vibesatWasmMemOff wlen)) cnfBytes (vibesatWasmMemOff wlen) := by
        simpa [hka_o] using hPre
      have hwb_le_v : vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen := by
        dsimp only [vibesatWasmBytes]; omega
      have hwo_le : vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen := by
        dsimp only [vibesatWasmMemOff]; omega
      have hmem_cap : (BitVec.ofNat 64 (vibesatWasmBytes wlen)).toNat ≤ ρ.size 3 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [ρ, vibesatPlacementOfBuffers, hcarve, ↓reduceIte]
        omega
      have hmem_b3 : ρ.base 3 = workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) := by
        simp [ρ, hcarve, vibesatPlacementOfBuffers]
      have hmem_b4 : ρ.base 4 = workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) := by
        simp [ρ, hcarve, vibesatPlacementOfBuffers]
      have hb_vm : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) != 0#64) = true :=
        bne_iff_ne.mpr (hmem_b4 ▸ hV.nonnull 4 (by decide))
      rw [hvm4, hka_o]
      exact vibesatDetEnv_has_solve_bytes_wasm topoMod ρ _ _ _ _
        ⟨cnfBytes, vibesatWasmMemOff wlen,
          workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen),
          BitVec.ofNat 64 (vibesatWasmBytes wlen),
          BitVec.ofNat 64 (vibesatWasmBytes wlen),
          region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
            BitVec.ofNat 64 (vibesatWasmBytes wlen))
            (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
          region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
            (wlen - (vibesatVmBaseOff wlen + 24)),
          hV, hInCnf, rfl, hka_o.symm.trans hka_sz_ρ, rfl,
          Or.inr ⟨hmem_b4.symm, hmem_b3.symm, hmem_cap⟩, hPre',
          by dsimp only [WasmMemInv] at hm_inv ⊢; rw [hb_vm]; exact hm_inv,
          fun r memLen' m' _ _ h10 hm' =>
            ⟨fun hr => by simpa [hka_o] using h10 hr,
              wasmMemInv_recombine_region (carve := true) hbuf.work_fit (hcarve ▸ hsh)
                (by dsimp only [WasmMemInv] at hm' ⊢; rw [hb_vm] at hm'; exact hm')⟩⟩
  have hwp₁ := mk_spec inPtr₁ workPtr₁ hbuf₁ hdj₁ hm₁_inv
  have hwp₂ := mk_spec inPtr₂ workPtr₂ hbuf₂ hdj₂ hm₂_inv
  have hDetOk₁ := vibesatDetModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd ρ₁
  have hDetOk₂ := vibesatDetModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd ρ₂
  have hops_g : topoMod.opsDet = true := by
    rw [Module.opsDet, List.all_eq_true]
    intro fn hfn
    have hall := List.all_eq_true.mp hGuestChk fn hfn
    dsimp only [Fn.relocCheckTbl] at hall
    cases hlk : guestTbl.lookup fn.name with
    | none => rw [hlk] at hall; cases hall
    | some sig => rw [hlk] at hall; exact Fn.opsDet_of_relocCheck hall
  haveI : ModuleNoStackAlloc (vibesatLinkedMod topoMod) :=
    ModuleNoStackAlloc.of_opsDet (vibesatLinkedMod_opsDet hops_g)
  obtain ⟨⟨hvp10, wOut₁, hw1_len, hm1_out⟩, _, _⟩ :=
    detOutcome_spec hDetOk₁ rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp₁
  obtain ⟨⟨_, wOut₂, hw2_len, hm2_out⟩, _, _⟩ :=
    detOutcome_spec hDetOk₂ rfl (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) hwp₂
  have hrc : ScalRel vibesatRelocCfg ρ₁ ρ₂ (.regCap 0 0) i64 (BitVec.ofNat 64 cnfBytes.length) := by
    have hf1 := hbuf₁.in_fit
    have hclen_nat : (BitVec.ofNat 64 cnfBytes.length).toNat = cnfBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by decide, Nat.zero_le _, by rw [hclen_nat]; exact Nat.le_refl _⟩
  have hbc : ScalRel vibesatRelocCfg ρ₁ ρ₂ (.baseCap 1 0) i64 (BitVec.ofNat 64 ka) := by
    have hwf1 := hbuf₁.workHeadroom; have hwf2 := hbuf₂.workHeadroom
    have hka_nat : (BitVec.ofNat 64 ka).toNat = ka := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hle_tot : ka ≤ totalRegionSize vibesatRelocCfg ρ₁ := by
      have hsum := vibesat_totalRegionSize_v (inLen := cnfBytes.length) inPtr₁ workPtr₁ hsh
      rw [hsum]; cases carve <;> simp <;> omega
    exact ⟨by decide, Nat.zero_le _, by rw [hka_nat]; exact hle_tot,
      by rw [hka_nat]; change workPtr₁.toNat + ka + 1 < 2 ^ 64; omega,
      by rw [hka_nat]; change workPtr₂.toNat + ka + 1 < 2 ^ 64; omega⟩
  have hc0₁ : ValRel vibesatRelocCfg ρ₁ ρ₂ kInBase i64 inPtr₁ inPtr₂ :=
    ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
  have hw0₁ : ValRel vibesatRelocCfg ρ₁ ρ₂ kWork i64 workPtr₁ workPtr₂ :=
    ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl _, Nat.zero_le _,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm⟩
  have hvm_rel : ValRel vibesatRelocCfg ρ₁ ρ₂ kOptVmCtx i64 vm₁ vm₂ := by
    cases hcarve : carve <;> simp only [vm₁, vm₂, hcarve, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨by decide, Or.inr ⟨Nat.zero_le _, (BitVec.add_zero _).symm,
        (BitVec.add_zero _).symm⟩⟩
  have hargs : TupValRel vibesatRelocCfg ρ₁ ρ₂ vibesatSolveBytesWasmSig.argKinds
      [i64, i64, i64, i64, i64, i64]
      (inPtr₁, BitVec.ofNat 64 cnfBytes.length, workPtr₁, BitVec.ofNat 64 ka, fuel, vm₁, ())
      (inPtr₂, BitVec.ofNat 64 cnfBytes.length, workPtr₂, BitVec.ofNat 64 ka, fuel, vm₂, ()) :=
    ⟨hc0₁, ⟨rfl, hrc⟩, hw0₁, ⟨rfl, hbc⟩, ⟨rfl, trivial⟩, hvm_rel, trivial⟩
  have hreloc := Fn.relocCheckEntry_sound_valid hDetOk₁ rfl hV₁ hV₂ hsz hcal
    (fnVibesatSolveBytesWasm_mem (topoMod := topoMod)) bnd_vibesat_solve_bytes_wasm_chk
    hwp₁ hargs hm_rel
  change TupValRel vibesatRelocCfg ρ₁ ρ₂ [kScal] [i64] res₁.1 res₂.1 ∧
    MemRel vibesatRelocCfg ρ₁ ρ₂ res₁.2 res₂.2 at hreloc
  have hr_eq : res₁.1 = res₂.1 := Prod.ext hreloc.1.1.1 rfl
  have hm1_w : (bytes workPtr₁ wOut₁ ⋆ bytes inPtr₁ cnfBytes) res₁.2 := by
    rw [sep_comm]; exact hm1_out
  have hm2_w : (bytes workPtr₂ wOut₂ ⋆ bytes inPtr₂ cnfBytes) res₂.2 := by
    rw [sep_comm]; exact hm2_out
  have hsc := vibesatScalarBytesEq_of_memRel hbuf₁ hbuf₂ hsh hw1_len hw2_len hreloc.2 hm1_w hm2_w
  refine ⟨hr_eq, hreloc.2, wOut₁, wOut₂, hw1_len, hw2_len, hm1_out, hm2_out, hsc, ?_⟩
  intro h10
  obtain ⟨vp, mv_w, hlv_vp, hlv_mv, hge, hhi⟩ := hvp10 h10
  have hw3456 := hsh.1
  have hfit1_w : wOut₁.length ≤ 2 ^ 64 := by have := hbuf₁.work_fit; omega
  obtain ⟨vp', hlv_vp', hvp_rd⟩ := readU64LE_eq_loadVal (off := 2368) hfit1_w hm1_w (by omega)
  obtain ⟨mv', hlv_mv', hmv_rd⟩ := readU64LE_eq_loadVal (off := 2304) hfit1_w hm1_w (by omega)
  rw [hlv_vp, Option.some.injEq] at hlv_vp'; subst hlv_vp'
  rw [hlv_mv, Option.some.injEq] at hlv_mv'; subst hlv_mv'
  rw [← hvp_rd] at hge hhi; rw [← hmv_rd] at hhi
  exact vibesat_extractSolverModel_eq_of_memRel hbuf₁ hbuf₂ hsh hw1_len hw2_len hreloc.2
    hm1_w hm2_w hge hhi

end LeanQbe.T.Examples.Vibesat.DetReloc
