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
import LeanQbe.T.Logic.FrameCalc.C0Stepper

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

/-! ## 0. Nat/BitVec Helpers, Partition, Early Exit & `runEnv` Helpers -/

private theorem bv64_eq_base_add_sub {b p : BitVec 64} (hlo : b.toNat ≤ p.toNat) :
    p = b + BitVec.ofNat 64 (p.toNat - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt),
    Nat.add_sub_of_le hlo, Nat.mod_eq_of_lt p.isLt]

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_toNat_add_ofNat {b : BitVec 64} {n : Nat} (h : b.toNat + n < 2 ^ 64) :
    (b + BitVec.ofNat 64 n).toNat = b.toNat + n := by
  rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h),
    Nat.mod_eq_of_lt h]

private theorem sub_add_le_of_le_add {b p n s : Nat}
    (hlo : b ≤ p) (hhi : p + n ≤ b + s) : p - b + n ≤ s :=
  Nat.le_of_add_le_add_left (a := b) (by rw [← Nat.add_assoc, Nat.add_sub_of_le hlo]; exact hhi)

private theorem base_add_ofNat_delta (ρ₁ ρ₂ : Placement) (r off : Nat) :
    (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), ← BitVec.add_assoc,
    Placement.base_add_delta]

private theorem fits_region_lt {c : RelocCfg} {ρ : Placement} (hV : ValidPlacement c ρ)
    (r : Nat) (hr : r < c.numRegions) : (ρ.base r).toNat + ρ.size r < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hV.fits r hr)

private theorem reloc_range_in_region {ρ₁ ρ₂ : Placement} {r n : Nat} {p : BitVec 64}
    (hfit₂ : (ρ₂.base r).toNat + ρ₂.size r < 2 ^ 64) (hsz : ρ₁.size r = ρ₂.size r)
    (hlo : (ρ₁.base r).toNat ≤ p.toNat) (hhi : p.toNat + n ≤ (ρ₁.base r).toNat + ρ₁.size r) :
    (ρ₂.base r).toNat ≤ (p + ρ₁.delta ρ₂ r).toNat ∧
    (p + ρ₁.delta ρ₂ r).toNat + n ≤ (ρ₂.base r).toNat + ρ₂.size r := by
  let off := p.toNat - (ρ₁.base r).toNat
  have hoff : off + n ≤ ρ₂.size r := hsz ▸ sub_add_le_of_le_add hlo hhi
  have hsh : p + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
    rw [bv64_eq_base_add_sub hlo, base_add_ofNat_delta]
  have hnat : (p + ρ₁.delta ρ₂ r).toNat = (ρ₂.base r).toNat + off := by
    rw [hsh]
    exact bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hoff) _) hfit₂)
  rw [hnat]
  exact ⟨Nat.le_add_right _ _, by rw [Nat.add_assoc]; exact Nat.add_le_add_left hoff _⟩

private theorem vibesatWasmBytes_le_vmBase {wlen : Nat} (h : 1048576 ≤ wlen) :
    vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen := by
  have hvm := (vibesatVmBaseOff_bounds h).2.1
  have h63 : 63 ≤ wlen / 4 := Nat.le_trans (by decide) (Nat.div_le_div_right h)
  have hq : wlen / 4 ≤ wlen - 63 := Nat.le_sub_of_add_le <|
    Nat.le_trans (Nat.add_le_add_left h63 _) <|
    Nat.le_trans (Nat.le_of_eq (Nat.two_mul _).symm) <|
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (Nat.mul_div_le wlen 4)
  have h524 : 524288 ≤ wlen - 63 :=
    Nat.le_sub_of_add_le (Nat.le_trans (by decide : 524288 + 63 ≤ 1048576) h)
  have hle : max 524288 (((wlen / 4) / 65536) * 65536) ≤ wlen - 63 :=
    Nat.max_le.mpr ⟨h524, Nat.le_trans (Nat.div_mul_le_self _ _) hq⟩
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hle hvm)

private theorem vibesatWasmMemOff_add_bytes_le_vmBase {wlen : Nat} (h : 1048576 ≤ wlen) :
    vibesatWasmMemOff wlen + vibesatWasmBytes wlen ≤ vibesatVmBaseOff wlen :=
  Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ 16) _)
    (Nat.le_of_eq (Nat.sub_add_cancel (vibesatWasmBytes_le_vmBase h)))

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

private theorem dom_bytes_0 {ρ : Placement}
    {p : BitVec 64} {bs : List UInt8}
    (hlo : (ρ.base 0).toNat ≤ p.toNat) (hhi : p.toNat + bs.length ≤ (ρ.base 0).toNat + ρ.size 0)
    {mp : Mem 64} (hmp : bytes p bs mp) : ∀ a ∈ mp, inDom kissatRelocCfg ρ a := by
  intro a ha; subst hmp; rw [mem_At_iff] at ha; rcases ha with ⟨i, hi, rfl⟩
  refine ⟨0, by decide, p.toNat - (ρ.base 0).toNat + i,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (sub_add_le_of_le_add hlo hhi), ?_⟩
  exact (congrArg (· + BitVec.ofNat 64 i) (bv64_eq_base_add_sub hlo)).trans
    (LeanQbe.T.DetGrind.bv64_add_ofNat_assoc _ _ _)

private theorem dom_bytes_region012 {ρ : Placement}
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
  · exact dom_bytes_0 hlo hhi hmc a ha_c
  · rw [mem_At_iff] at ha_w
    rcases ha_w with ⟨i, hi, rfl⟩
    by_cases hi1 : i < 3456
    · exact ⟨1, by decide, i, hsz1.symm ▸ hi1, rfl⟩
    · have hge : 3456 ≤ i := Nat.le_of_not_lt hi1
      refine ⟨2, by decide, i - 3456,
        Nat.sub_lt_left_of_lt_add hge (Nat.lt_of_lt_of_le (hwl ▸ hi) hav), ?_⟩
      rw [hcarve, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, Nat.add_sub_of_le hge]

private theorem vibesat_totalRegionSize_v {carve : Bool} (inPtr workPtr : BitVec 64)
    {inLen wlen : Nat} (hsh : VibesatCarveShape carve wlen) :
    totalRegionSize vibesatRelocCfg (vibesatPlacementOfBuffers carve inPtr workPtr inLen wlen) =
      if carve then inLen + wlen else inLen + wlen + 24 := by
  have hrange : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
  simp only [totalRegionSize, hrange, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases carve
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change inLen + (3456 + ((wlen - 3456) + (0 + (24 + 0)))) = inLen + wlen + 24
    rw [Nat.add_zero, ← Nat.add_assoc 3456, Nat.add_sub_of_le hsh.1, ← Nat.add_assoc]
  · simp only [↓reduceIte]
    have hs := hsh.2 rfl
    have hvm := vibesatVmBaseOff_bounds hs.1
    change inLen + (3456 + ((vibesatWasmMemOff wlen - 3456) +
      ((vibesatVmBaseOff wlen - vibesatWasmMemOff wlen) + ((wlen - vibesatVmBaseOff wlen) + 0)))) =
      inLen + wlen
    rw [Nat.add_zero, ← Nat.add_assoc 3456, Nat.add_sub_of_le hs.2.1,
      ← Nat.add_assoc (vibesatWasmMemOff wlen), Nat.add_sub_of_le hs.2.2,
      Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hvm.2.2.1)]

private theorem relocMidFit_vibesat_to_kissat {ρ : Placement}
    (hfit : RelocMidFit vibesatRelocCfg ρ) : RelocMidFit kissatRelocCfg ρ := by
  have hT : totalRegionSize kissatRelocCfg ρ ≤ totalRegionSize vibesatRelocCfg ρ := by
    have hk : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
    have hv : List.range vibesatRelocCfg.numRegions = [0, 1, 2, 3, 4] := rfl
    simp only [totalRegionSize, hk, hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _) _
  have hAk : 2 ^ kissatRelocCfg.maxAlignLog2 = 64 := by decide
  have hAv : 2 ^ vibesatRelocCfg.maxAlignLog2 = 64 := by decide
  have hNk : kissatRelocCfg.numRegions = 3 := rfl
  have hNv : vibesatRelocCfg.numRegions = 5 := rfl
  dsimp only [RelocMidFit] at hfit ⊢
  rw [hAk, hNk]; rw [hAv, hNv] at hfit
  have hk_le : (2 ^ 64 - totalRegionSize vibesatRelocCfg ρ - relocSlack - 1) / 64 ≤
      (2 ^ 64 - totalRegionSize kissatRelocCfg ρ - relocSlack - 1) / 64 :=
    Nat.div_le_div_right
      (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left hT _) _) _)
  have ht_div : totalRegionSize kissatRelocCfg ρ / 64 ≤ totalRegionSize vibesatRelocCfg ρ / 64 :=
    Nat.div_le_div_right hT
  have hprod : (4 * 3 * 3 + 3 * 3) * (2 * (totalRegionSize kissatRelocCfg ρ / 64 + 2)) ≤
      (4 * 5 * 5 + 3 * 5) * (2 * (totalRegionSize vibesatRelocCfg ρ / 64 + 2)) :=
    Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ht_div 2))
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hT _) _) hfit.1,
    Nat.lt_of_le_of_lt hprod (Nat.lt_of_lt_of_le hfit.2 hk_le)⟩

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
      List.mem_cons_self (by decide) rfl (fun (_, _, _, _, _, ()) _ _ _ _ h => h)
      (Or.inl ⟨⟨hnm', has, hrs⟩, hc⟩)
    rcases xs with ⟨c, cl, w, wl, fl, ⟨⟩⟩
    rcases hee with ⟨hcond, hQ⟩
    rw [show fnVibesatSolveBytes.body = vibesat_solve_bytes_body from rfl]
    dsimp only [Func.wp, vibesat_solve_bytes_body]
    fguard_ok hQ => hfl_ne
    have hwl_lt : w.toNat % 8 = 0 ∧ wl.toNat < 3456 :=
      hcond.resolve_left (fun hf => hfl_ne hf)
    iterate 4 fguard_ok hQ
    fguard_ok hQ => hge3456
    have hpad0 : (8#64 - (w &&& 7#64) &&& 7#64) = 0#64 := bv64_mod8_0 hwl_lt.1
    rw [hpad0, BitVec.zero_add, show (3456#64 : BitVec 64).toNat = 3456 from rfl] at hge3456
    exact False.elim (Nat.not_lt.mpr hge3456 hwl_lt.2)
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

private theorem vibesat_boundary_callee {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd_full : (vibesatLinkedMod topoMod).namesNodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁)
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
  refine calleeBoundary_of_fn hnd_full hfn fun xs₁ xs₂ m₁ m₂ Q₁ hΓ hargs hm fuel₁ r₁ m₁' h1 => ?_
  have hsig_full : vibesatFullSigs guestTbl fn.name = some sig := by
    simp only [vibesatFullSigs, hsig, Option.some_or]
  obtain ⟨_, hchk⟩ :=
    hcal fn.name fn.as fn.rs fn.body sig (lookupFn_of_mem hnd_full hfn) hsig_full
  have hlock := Fn.relocCheck_lockstep hcal hchk
  obtain ⟨r₂, m₂', h2, _, _, hret, hm'⟩ :=
    Fn.detOutcome_reloc_any_valid hlock hvp.valid₁ hvp.valid₂ hvp.sameSize hfit
      vibesatRelocCfg_fieldRangesScalar htr_arg htr_ret hargs hm h1
      (fun ρ xs m hV hsz' ha' hm' => by
        obtain ⟨Q, hQ⟩ := hmove xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' ha' hm'
        exact (hDetOk ρ).interpFn_not_ub rfl hfn hQ fuel₁)
  exact ⟨fuel₁, r₂, m₂', h2, hret, hm'⟩

private theorem kHdr_eq_v {ρ₁ ρ₂ : Placement} {x₁ x₂ : BitVec 64}
    (h : ValRel vibesatRelocCfg ρ₁ ρ₂ kHdr i64 x₁ x₂) :
    x₁ = ρ₁.base 1 + 2304#64 ∧ x₂ = ρ₂.base 1 + 2304#64 := by
  dsimp only [kHdr, ValRel] at h
  rcases h with ⟨_, o, hlo, hhi, _, _, rfl, rfl⟩
  have ho : o = 2304 := Nat.le_antisymm hhi hlo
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
  have hf₁ := fits_region_lt hV₁ 0 (by decide)
  have hf₂ := fits_region_lt hV₂ 0 (by decide)
  have hb0₁ : (ρ₁.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₁.base 0).toNat + o1 :=
    bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left ho1 _) hf₁)
  have hb0₂ : (ρ₁.base 0 + BitVec.ofNat 64 o2).toNat = (ρ₁.base 0).toNat + o2 :=
    bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left ho2 _) hf₁)
  have he_nat := congrArg BitVec.toNat he_eq
  rw [hb0₂, bv64_toNat_add_ofNat hfit₁, hb0₁] at he_nat
  have ho2_eq : o2 = o1 + len := Nat.add_left_cancel (he_nat.trans (Nat.add_assoc _ _ _))
  have hle : o1 + len ≤ ρ₁.size 0 := ho2_eq ▸ ho2
  have hshift := (base_add_ofNat_delta ρ₁ ρ₂ 0 o1).symm
  have h2_nat : (ρ₂.base 0 + BitVec.ofNat 64 o1).toNat = (ρ₂.base 0).toNat + o1 :=
    bv64_toNat_add_ofNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz0 ▸ ho1) _) hf₂)
  refine ⟨⟨hb0₁ ▸ Nat.le_add_right _ _,
    by rw [hb0₁, Nat.add_assoc]; exact Nat.add_le_add_left hle _⟩,
    hshift, ?_, ?_⟩
  · rw [he2, ho2_eq, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc]
  · rw [h2_nat, Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hsz0 ▸ hle) _) hf₂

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
  have hfit : a.elemTy.bytes * xs.length ≤ 2 ^ 64 := Nat.le_of_lt <|
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hin.2)
      (fits_region_lt hvp.valid₁ 2 (by decide))
  let h' := relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
  have hptr_eq : a.ptr h' = a.ptr h + ρ₁.delta ρ₂ 2 :=
    ArrayFieldTag.ptr_relocateFullHdr h (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2) a
  have hin_bs : InRData ρ₁ (a.ptr h) (bytesOf xs).length := by
    rw [bytesOf_length]; exact hin
  obtain ⟨rf1, rf2, hrem, hm2, hmrel⟩ :=
    memRel_vibesat_bytes_rdata_strip hvp hm hin_bs
      (sep_mono (fun _ hx => (@array_eq_bytesOf a.elemTy (a.ptr h) xs hfit _ hx).symm) h1)
  rw [← hptr_eq] at hm2
  exact ⟨rf1, rf2, hrem,
    sep_mono (fun _ hx => hx ▸ @array_bytes a.elemTy (a.ptr h') xs hfit) hm2, hmrel⟩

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
    (fun r hr => hvp.sameSize r (Nat.lt_trans hr (by decide)))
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

private theorem mem_kissat40_extend_prefix {f : Fn}
    (h : f ∈ Kissat.Src.Float64.fns ++ Kissat.Src.Dimacs.fns ++ Kissat.Src.Limits.fns ++
      Kissat.Src.Arena.fns ++ Kissat.Src.Watch.fns ++ Kissat.Src.Heap.fns ++
      Kissat.Src.Backtrack.fns ++ Kissat.Src.Clause.fns ++ Kissat.Src.Tiers.fns ++
      Kissat.Src.Bump.fns ++ Kissat.Src.Internal.fns ++ Kissat.Src.PropSearch.fns ++
      Kissat.Src.Parse.fns ++ Kissat.Src.Collect.fns ++ Kissat.Src.Compact.fns ++
      Kissat.Src.Reduce.fns ++ Kissat.Src.Deduce.fns ++ Kissat.Src.Minimize.fns ++
      Kissat.Src.Learn.fns ++ Kissat.Src.Analyze.fns ++ Kissat.Src.Decide.fns ++
      Kissat.Src.Restart.fns ++ Kissat.Src.Extend.fns) : f ∈ kissat40Fns := by
  dsimp only [kissat40Fns]
  iterate 17 apply List.mem_append_left
  exact h

private theorem mem_kissat40_parse_prefix {f : Fn}
    (h : f ∈ Kissat.Src.Float64.fns ++ Kissat.Src.Dimacs.fns ++ Kissat.Src.Limits.fns ++
      Kissat.Src.Arena.fns ++ Kissat.Src.Watch.fns ++ Kissat.Src.Heap.fns ++
      Kissat.Src.Backtrack.fns ++ Kissat.Src.Clause.fns ++ Kissat.Src.Tiers.fns ++
      Kissat.Src.Bump.fns ++ Kissat.Src.Internal.fns ++ Kissat.Src.PropSearch.fns ++
      Kissat.Src.Parse.fns) : f ∈ kissat40Fns := by
  apply mem_kissat40_extend_prefix
  iterate 10 apply List.mem_append_left
  exact h

private theorem fnMem_internal11_v : Kissat.Src.Internal.fns[11] ∈ kissat40Fns :=
  mem_kissat40_parse_prefix <| List.mem_append_left _ <| List.mem_append_left _ <|
    List.mem_append_right _ (List.getElem_mem (by decide))

private theorem fnMem_parse4_v {topoMod : Module} :
    Kissat.Src.Parse.fns[4] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat <| mem_kissat40_parse_prefix <|
    List.mem_append_right _ (List.getElem_mem (by decide))

private theorem fnMem_extend4_v {topoMod : Module} :
    Kissat.Src.Extend.fns[4] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat <| mem_kissat40_extend_prefix <|
    List.mem_append_right _ (List.getElem_mem (by decide))

private theorem fnMem_dimacs7_v {topoMod : Module} :
    Kissat.Src.Dimacs.fns[7] ∈ (vibesatLinkedMod topoMod).fns :=
  kissat40Fns_sub_vibesat <| mem_kissat40_parse_prefix <| by
    iterate 11 apply List.mem_append_left
    exact List.mem_append_right _ (List.getElem_mem (by decide))

private theorem detNewSpecs_nodup_vb (ρ₁ : Placement) :
    ((detNewSpecs ρ₁).map SpecEntry.name).Nodup := by
  change overridden12Names.Nodup; decide

private theorem detNewSpecs_len (ρ : Placement) : (detNewSpecs ρ).length = 12 := rfl
private theorem vibesatDetSpecs_len (ρ : Placement) : (vibesatDetSpecs ρ).length = 5 := rfl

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
      (e := (detNewSpecs ρ₁)[9]'(by rw [detNewSpecs_len]; decide))
      (List.getElem_mem (by rw [detNewSpecs_len]; decide)) (detNewSpecs_nodup_vb ρ₁) rfl
      (fun (_, _, _, _, _, ()) _ _ _ _ h => h) hdet
    rcases hsp with ⟨cbs, R, hcw, hav_rd, hce_eq, hcfit, hwfit, hm1, _⟩
    have hwork_eq : w₁ = ρ₁.base 1 := by
      dsimp only [kWork, ValRel] at hw
      rcases hw with ⟨_, o, hlo, hhi, _, _, rfl, _⟩
      have : o = 0 := Nat.le_antisymm hhi hlo
      subst this; exact BitVec.add_zero _
    subst hwork_eq
    obtain ⟨hin, _, _, _⟩ := kInPtr_rel_v hvp.valid₁ hvp.valid₂
      (hvp.sameSize 0 (by decide)) hc hce hce_eq hcfit
    have hk_tot : totalRegionSize kissatRelocCfg ρ₁ = ρ₁.size 0 + (3456 + (ρ₁.size 2 + 0)) := by
      have hr : List.range kissatRelocCfg.numRegions = [0, 1, 2] := rfl
      simp only [totalRegionSize, hr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hsz1]
    have hwl_k : ValRel kissatRelocCfg ρ₁ ρ₂ (.scal (.baseCap 1 0)) i64 wl₁ wl₂ := by
      rcases hwl with ⟨rfl, hsc⟩
      refine ⟨rfl, by decide, hsc.2.1, ?_, hsc.2.2.2.1, hsc.2.2.2.2⟩
      rw [hk_tot]
      exact Nat.le_trans hav_rd (by rw [Nat.add_zero]; exact Nat.le_add_left _ _)
    refine ⟨⟨⟨by decide, hc.2⟩, ⟨by decide, hce.2⟩, ⟨by decide, hw.2⟩, hwl_k, hfl, trivial⟩,
      fun _ _ => True, detEnv_has_init_workspace ρ₁ _ _ _ _
        ⟨cbs, fun x => ∃ mr, R mr ∧ x = mr.filter fun p _ => inDom012B ρ₁ p,
         hcw, hav_rd, hce_eq, hcfit, hwfit, ?_, fun _ _ _ => trivial,
         fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩
    exact sep_filter_inDom012B hvp.valid₁ (fun _ hm' a ha =>
      dom_bytes_region012 hin.1 hin.2 hsz1 hcarve₁ hav_rd hm' a ha)
      (by fperm hm1)
  · rintro ⟨r₁, ⟨⟩⟩ ⟨r₂, ⟨⟩⟩ ⟨hr, _⟩
    exact ⟨⟨Nat.lt_of_lt_of_le hr.1 (by decide), hr.2⟩, trivial⟩

private theorem cal_vibesat_parse_dimacs_body {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd_full : (vibesatLinkedMod topoMod).namesNodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_parse_dimacs_body" then some (mkSig [kHdr, kInPtr] [kScal])
        else none) := by
  refine vibesat_boundary_callee hnd_full hcal hDetOk hvp hfit
    (fnMem_parse4_v (topoMod := topoMod)) (sig := mkSig [kHdr, kInPtr] [kScal])
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := (detNewSpecs ρ₁)[2]'(by rw [detNewSpecs_len]; decide))
    (List.getElem_mem (by rw [detNewSpecs_len]; decide)) (detNewSpecs_nodup_vb ρ₁) rfl
    (fun (_, _, ()) _ _ _ _ h => h)
    ((Env.override_pos (f := "kissat_parse_dimacs_body") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ce₁, ⟨⟩⟩; rcases xs with ⟨hp, ce, ⟨⟩⟩
  rcases hargs with ⟨hhp, hce, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hhp
  rcases hdet with ⟨cp₁, cbs, i0, h, ext, vs, R, hInCnf, hAll, hpre, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  have hs0 := hsz' 0 (by decide)
  have hcp_rel : ValRel vibesatRelocCfg ρ₁ ρ kInPtr i64 cp₁ (cp₁ + ρ₁.delta ρ 0) := by
    let off := cp₁.toNat - (ρ₁.base 0).toNat
    have hoff : off ≤ ρ₁.size 0 :=
      Nat.le_trans (Nat.le_add_right _ _) (sub_add_le_of_le_add hInCnf.1 hInCnf.2)
    have hcp_eq : cp₁ = ρ₁.base 0 + BitVec.ofNat 64 off := bv64_eq_base_add_sub hInCnf.1
    refine ⟨Nat.zero_lt_succ _, by decide, off, Nat.zero_le _, hoff, hcp_eq, ?_⟩
    rw [hcp_eq, base_add_ofNat_delta]
  obtain ⟨_, _, hce_eq, hc_fit2⟩ :=
    kInPtr_rel_v hvp.valid₁ hV hs0 hcp_rel hce hpre.cend_eq hpre.cnf_fit
  have hm1' : (bytes cp₁ cbs ⋆ (ParseM6Mem (ρ₁.base 1 + 2304#64) h ext vs ⋆ R)) m₁ := by fperm hm1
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
    by fperm (sep_eq_subst_v hm2a hm_m6')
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
  have hInCnf' : InRIn ρ (cp₁ + δ₀) cbs.length :=
    reloc_range_in_region (fits_region_lt hV 0 (by decide)) hs0 hInCnf.1 hInCnf.2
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

private theorem cal_vibesat_preprocess_m6 {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd_full : (vibesatLinkedMod topoMod).namesNodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "vibesat_preprocess_m6" then some (mkSig [kHdr, kOptVmCtx] [kScal])
        else none) := by
  refine vibesat_boundary_callee hnd_full hcal hDetOk hvp hfit
    (fnVibesatPreprocess_mem (topoMod := topoMod)) (sig := mkSig [kHdr, kOptVmCtx] [kScal])
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨hp₁, vm₁, ⟨⟩⟩; rcases xs with ⟨hp, vm, ⟨⟩⟩
  have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "vibesat_preprocess_m6" [i64, i64] [i64]
      (hp₁, vm₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
    (Env.override_pos (by decide : "vibesat_preprocess_m6" ∈ _)).mp
      ((Env.override_neg (by decide : "vibesat_preprocess_m6" ∉ vibesatKissat7Names)).mp hΓ)
  have hdet := ofTable_extract
    (e := (vibesatDetSpecs ρ₁)[1]'(by rw [vibesatDetSpecs_len]; decide))
    (List.getElem_mem (by rw [vibesatDetSpecs_len]; decide)) (vibesatDetSpecs_nodup ρ₁) rfl
    (fun (_, _, ()) _ _ _ _ h => h) h1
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

private theorem cal_vibesat_search_m6 {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd_full : (vibesatLinkedMod topoMod).namesNodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "vibesat_search_m6" then some (hdrScalSig 1 1) else none) := by
  refine vibesat_boundary_callee hnd_full hcal hDetOk hvp hfit
    (fnVibesatSearch_mem (topoMod := topoMod)) (sig := hdrScalSig 1 1)
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "vibesat_search_m6" [i64] [i64]
      (hp₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
    (Env.override_pos (by decide : "vibesat_search_m6" ∈ _)).mp
      ((Env.override_neg (by decide : "vibesat_search_m6" ∉ vibesatKissat7Names)).mp hΓ)
  have hdet := ofTable_extract
    (e := (vibesatDetSpecs ρ₁)[2]'(by rw [vibesatDetSpecs_len]; decide))
    (List.getElem_mem (by rw [vibesatDetSpecs_len]; decide)) (vibesatDetSpecs_nodup ρ₁) rfl
    (fun (_, ()) _ _ _ _ h => h) h1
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

private theorem cal_vibesat_extend {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd_full : (vibesatLinkedMod topoMod).namesNodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_extend" then some (hdrScalSig 1 0) else none) := by
  refine vibesat_boundary_callee hnd_full hcal hDetOk hvp hfit
    (fnMem_extend4_v (topoMod := topoMod)) (sig := hdrScalSig 1 0)
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  have hdet := ofTable_extract
    (e := (detNewSpecs ρ₁)[5]'(by rw [detNewSpecs_len]; decide))
    (List.getElem_mem (by rw [detNewSpecs_len]; decide)) (detNewSpecs_nodup_vb ρ₁) rfl
    (fun (_, ()) _ _ _ _ h => h)
    ((Env.override_pos (f := "kissat_extend") (by decide)).mp hΓ)
  rcases xs₁ with ⟨hp₁, ⟨⟩⟩; rcases xs with ⟨hp, ⟨⟩⟩
  rcases hargs with ⟨hhp, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hhp
  rcases hdet with ⟨h, vals, fl, ext, R, hAll, hok, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  have hm1' : (Eq (h.At (ρ₁.base 1 + 2304#64)) ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.flags fl ⋆ (array (t := i32) h.extend_stk ext ⋆ R)))) m₁ := by fperm hm1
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
    fperm (sep_eq_subst_v hm2_0 k1)
  exact ⟨fun _ _ => True, vibesatDetEnv_has_kissat7 (by decide) (detEnv_has_extend ρ) _ _ _ _
    ⟨h', vals, fl, ext, Eq s3,
      fun a => DataArrInRData.relocate (validPair_vibesat_to_kissat hvp') (hAll a),
      extendStackOk_relocate h (ρ₁.delta ρ 0) (ρ₁.delta ρ 2) hok,
      hm_out, fun _ _ _ _ => trivial⟩⟩

private theorem cal_vibesat_check_model {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd_full : (vibesatLinkedMod topoMod).namesNodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod)
      (fun g => if g == "kissat_check_model" then
        some (mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]) else none) := by
  refine vibesat_boundary_callee hnd_full hcal hDetOk hvp hfit
    (fnMem_dimacs7_v (topoMod := topoMod))
    (sig := mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal])
    (by t_kernel_rfl) (by decide) (by decide) fun xs₁ m₁ Q₁ hΓ ρ xs m hV hsz' hargs hm => ?_
  rcases xs₁ with ⟨c₁, e₁, d₁, v₁, mv₁, ⟨⟩⟩; rcases xs with ⟨c, e, d, v, mv, ⟨⟩⟩
  have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "kissat_check_model" [i64, i64, i64, i64, i64] [i64]
      (c₁, e₁, d₁, v₁, mv₁, ()) m₁ Q₁ (fun _ _ _ _ => False) :=
    (Env.override_pos (by decide : "kissat_check_model" ∈ _)).mp
      ((Env.override_neg (by decide : "kissat_check_model" ∉ vibesatKissat7Names)).mp hΓ)
  have hdet := ofTable_extract
    (e := (vibesatDetSpecs ρ₁)[0]'(by rw [vibesatDetSpecs_len]; decide))
    (List.getElem_mem (by rw [vibesatDetSpecs_len]; decide)) (vibesatDetSpecs_nodup ρ₁) rfl
    (fun (_, _, _, _, _, ()) _ _ _ _ h => h) h1
  rcases hargs with ⟨hc, he, hd, hv_r, ⟨rfl, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := kHdr_eq_v hd
  rcases hdet with ⟨dm, cbs, vbs, R, hInV, he_eq, hc_fit, hmv_le, hv_le, hm1, _⟩
  have hvp' : ValidPair vibesatRelocCfg ρ₁ ρ := ⟨hvp.valid₁, hV, hsz'⟩
  obtain ⟨hin, hc_sh, he_sh, hc_fit2⟩ :=
    kInPtr_rel_v hvp.valid₁ hV (hsz' 0 (by decide)) hc he he_eq hc_fit
  dsimp only [kDataPtr, ValRel] at hv_r
  rcases hv_r with ⟨_, hv_sh⟩
  have hm1' : (bytes c₁ cbs ⋆ (Eq (dm.At (ρ₁.base 1 + 2304#64)) ⋆ (bytes v₁ vbs ⋆ R))) m₁ := by
    fperm hm1
  obtain ⟨r1, _, hr1, hm2_0, hrel0⟩ :=
    memRel_vibesat_bytes_in_strip hvp' hm hin.1 hin.2 hm1'
  rw [← hc_sh] at hm2_0
  obtain ⟨_, _, _, hr2, hm2_1, hrel1⟩ := memRel_vibesat_dimacs_strip hvp' hrel0 (d₁ := dm) hr1
  obtain ⟨_, s2, _, hm2_2, _⟩ := memRel_vibesat_bytes_rdata_strip hvp' hrel1 hInV hr2
  rw [← hv_sh] at hm2_2
  have hInV' : InRData ρ v vbs.length :=
    hv_sh ▸ reloc_range_in_region (fits_region_lt hV 2 (by decide))
      (hsz' 2 (by decide)) hInV.1 hInV.2
  have hm_out : (bytes c cbs ⋆ Eq ({ dm with cur := dm.cur + ρ₁.delta ρ 0 }.At
      (ρ.base 1 + 2304#64)) ⋆ bytes v vbs ⋆ Eq s2) m := by
    fperm (sep_eq_subst_v hm2_0 (sep_eq_subst_v hm2_1 hm2_2))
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
    by_cases h : name = g
    · subst h; simp only [SigTable.lookup, beq_self_eq_true, ↓reduceIte, Option.some_or]
    · simp only [SigTable.lookup, beq_false_of_ne h, beq_false_of_ne (Ne.symm h),
        Bool.false_eq_true, ↓reduceIte, Option.none_or]
      rcases rest with _ | ⟨⟨nm, sig'⟩, _⟩
      · rfl
      · by_cases h' : nm = g
        · subst h'; simp only [List.lookup, beq_self_eq_true, ↓reduceIte]
        · simp only [List.lookup, beq_false_of_ne h', beq_false_of_ne (Ne.symm h'),
            Bool.false_eq_true, ↓reduceIte]
  rw [heq]; exact hhead.union htail

private theorem cal_tbl_vibesat_wasm {topoMod : Module} {guestTbl : SigTable}
    {ρ₁ ρ₂ : Placement} (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup)
    (hcal : CalleeRelocChecked vibesatRelocCfg (vibesatFullSigs guestTbl)
      (vibesatLinkedMod topoMod))
    (hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod))
    (hvp : ValidPair vibesatRelocCfg ρ₁ ρ₂) (hfit : RelocMidFit vibesatRelocCfg ρ₁)
    (hsz1 : ρ₁.size 1 = 3456)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod) (SigTable.lookup tblVibesatWasm) := by
  have hnd_full := vibesatLinkedMod_namesNodup hnd
  have hnil : CalleeBoundaryReloc vibesatRelocCfg ρ₁ ρ₂ (vibesatDetEnv topoMod ρ₁)
      (vibesatLinkedMod topoMod) (SigTable.lookup ([] : SigTable)) := CalleeBoundaryReloc.empty
  let c6 := cal_cons_vb (cal_vibesat_check_model hnd_full hcal hDetOk hvp hfit) hnil
  let c5 := cal_cons_vb (cal_vibesat_extend hnd_full hcal hDetOk hvp hfit) c6
  let c4 := cal_cons_vb (cal_vibesat_search_m6 hnd_full hcal hDetOk hvp hfit) c5
  let c3 := cal_cons_vb (cal_vibesat_preprocess_m6 hnd_full hcal hDetOk hvp hfit) c4
  let c2 := cal_cons_vb (cal_vibesat_parse_dimacs_body hnd_full hcal hDetOk hvp hfit) c3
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
    have hwo_le : off_w + wbytes ≤ off_v := vibesatWasmMemOff_add_bytes_le_vmBase hs.1
    have hv_le_w : off_v + 24 ≤ wlen :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) hvm.2.2.1
    have hwb_toNat : (BitVec.ofNat 64 wbytes).toNat = wbytes :=
      bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt hwb_b.2 (by decide))
    have hsum : off_w + (wbytes + (gap1 + (24 + tailRem))) = wlen := by
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_sub_of_le hwo_le,
        ← Nat.add_assoc, Nat.add_sub_of_le hv_le_w]
    have hwlen_le : wlen ≤ 2 ^ 64 :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_w)
    have hsum_le : off_w + (wbytes + (gap1 + (24 + tailRem))) ≤ 2 ^ 64 := hsum.symm ▸ hwlen_le
    have h3_le := Nat.le_trans (Nat.le_add_left _ _) hsum_le
    have h2_le := Nat.le_trans (Nat.le_add_left _ _) h3_le
    have h1_le := Nat.le_trans (Nat.le_add_left _ _) h2_le
    have hm_cells' : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
          cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m := by
      rw [hwb_toNat] at hm_cells
      have hm_c0 : ((cell64 vm b2 ⋆ cell64 (vm + 8#64) memLen' ⋆
            cell64 (vm + 16#64) (BitVec.ofNat 64 wbytes)) ⋆ region b2 wbytes ⋆
          (solveBytesMem inPtr workPtr cnfBytes off_w ⋆
            (region b3 gap1 ⋆ region (vm + 24#64) tailRem))) m := hm_cells
      dsimp only [Solver.solveBytesMem] at hm_c0; fperm! hm_c0
    have hm_r24 : (region vm 24 ⋆
        (region b2 wbytes ⋆ bytes inPtr cnfBytes ⋆ region workPtr off_w ⋆
          region b3 gap1 ⋆ region (vm + 24#64) tailRem)) m :=
      sep_mono (fun _ h => cells3_to_region24 h) hm_cells'
    have h1 := region_split (a := vm) (n1 := 24) (n2 := tailRem) h1_le
    have h2 := region_split (a := b3) (n1 := gap1) (n2 := 24 + tailRem) h2_le
    have h3 := region_split (a := b2) (n1 := wbytes) (n2 := gap1 + (24 + tailRem)) h3_le
    have h4 := region_split (a := workPtr) (n1 := off_w)
      (n2 := wbytes + (gap1 + (24 + tailRem))) hsum_le
    have hvm_eq : b3 + BitVec.ofNat 64 gap1 = vm := by
      dsimp only [b3, b2, vm, gap1]
      rw [LeanQbe.T.DetGrind.bv64_add_ofNat_assoc, LeanQbe.T.DetGrind.bv64_add_ofNat_assoc,
        ← Nat.add_assoc, Nat.add_sub_of_le hwo_le]
    have ht : (bytes inPtr cnfBytes ⋆
        (region workPtr off_w ⋆ (region b2 wbytes ⋆
          (region b3 gap1 ⋆ (region vm 24 ⋆ region (vm + 24#64) tailRem))))) m := fperm!% hm_r24
    rw [← h1, ← hvm_eq, ← h2, ← show b2 + BitVec.ofNat 64 wbytes = b3 from rfl, ← h3,
      ← show workPtr + BitVec.ofNat 64 off_w = b2 from rfl, ← h4, hsum] at ht
    have hrev : (region workPtr wlen ⋆ bytes inPtr cnfBytes) m := by
      rw [sep_comm]; exact ht
    obtain ⟨wOut, hwlen, hm⟩ := region_sep_elim hrev
    have hm' : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) m := by
      change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) m at hm
      rw [sep_comm]; exact hm
    exact ⟨wOut, hwlen, hm'⟩

private theorem vibesat_solve_bytes_wasm_detEnv_spec {topoMod : Module} {carve : Bool}
    {inPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat} {m : Mem 64}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wlen)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wlen)
    (hsh : VibesatCarveShape carve wlen)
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
        (fun hm => (solveBytesMem inPtr workPtr cnfBytes wlen ⋆ emp) hm) m) :
    let ρ := vibesatPlacementOfBuffers carve inPtr workPtr cnfBytes.length wlen
    let ka := if carve then vibesatWasmMemOff wlen else wlen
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
  have hV := vibesatPlacementOfBuffers_valid hbuf hdj hsh
  cases carve
  · exact vibesatDetEnv_has_solve_bytes_wasm topoMod _ _ _ _ _
      ⟨cnfBytes, wlen, 0#64, 0#64, 0#64, emp, hV, ⟨Nat.le_refl _, Nat.le_refl _⟩, rfl,
        (Nat.add_sub_of_le hsh.1).symm, rfl, Or.inl rfl,
        ⟨rfl, rfl, hbuf.in_fit, hbuf.work_fit⟩, hm_inv,
        fun _ _ _ _ _ h10 hm' => ⟨h10,
          wasmMemInv_recombine_region (carve := false) (memLen' := 0#64) hbuf.work_fit hsh hm'⟩⟩
  · have hs := hsh.2 rfl
    have hvm := vibesatVmBaseOff_bounds hs.1
    have hwo_le := vibesatWasmMemOff_add_bytes_le_vmBase hs.1
    have hka_le : vibesatWasmMemOff wlen ≤ wlen :=
      Nat.le_trans hs.2.2 (Nat.le_trans (Nat.le_add_right _ _) hvm.2.2.1)
    have hmem_cap : (BitVec.ofNat 64 (vibesatWasmBytes wlen)).toNat ≤
        vibesatVmBaseOff wlen - vibesatWasmMemOff wlen := by
      rw [bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (vibesatWasmBytes_bounds wlen).2 (by decide))]
      exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hwo_le)
    have hb_vm : (workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen) != 0#64) = true :=
      bne_iff_ne.mpr (hV.nonnull 4 (by decide))
    exact vibesatDetEnv_has_solve_bytes_wasm topoMod _ _ _ _ _
      ⟨cnfBytes, vibesatWasmMemOff wlen,
        workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen),
        BitVec.ofNat 64 (vibesatWasmBytes wlen),
        BitVec.ofNat 64 (vibesatWasmBytes wlen),
        region (workPtr + BitVec.ofNat 64 (vibesatWasmMemOff wlen) +
          BitVec.ofNat 64 (vibesatWasmBytes wlen))
          (vibesatVmBaseOff wlen - (vibesatWasmMemOff wlen + vibesatWasmBytes wlen)) ⋆
        region ((workPtr + BitVec.ofNat 64 (vibesatVmBaseOff wlen)) + 24#64)
          (wlen - (vibesatVmBaseOff wlen + 24)),
        hV, ⟨Nat.le_refl _, Nat.le_refl _⟩, rfl, (Nat.add_sub_of_le hs.2.1).symm, rfl,
        Or.inr ⟨rfl, rfl, hmem_cap⟩,
        ⟨rfl, rfl, hbuf.in_fit, Nat.lt_of_le_of_lt (Nat.add_le_add_left hka_le _) hbuf.work_fit⟩,
        by simp only [WasmMemInv, vibesatPlacementOfBuffers, ↓reduceIte] at hm_inv ⊢
           rw [hb_vm]; exact hm_inv,
        fun _ memLen' _ _ _ h10 hm' => ⟨h10,
          wasmMemInv_recombine_region (carve := true) (memLen' := memLen') hbuf.work_fit hsh
            (by simp only [WasmMemInv, vibesatPlacementOfBuffers, ↓reduceIte] at hm' ⊢
                rw [hb_vm] at hm'; exact hm')⟩⟩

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
  have hcal_chk := vibesat_calleeRelocChecked full_moduleOk.nodup hnd hg_tbl_dom hg_disj_tbl
    hGuestChk
  have hDetOk : ∀ ρ, ModuleOk (vibesatDetEnv topoMod ρ) (vibesatLinkedMod topoMod) :=
    vibesatDetModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hcal := cal_tbl_vibesat_wasm hnd hcal_chk hDetOk ⟨hV₁, hV₂, hsz⟩ hfit rfl rfl rfl
  have hka_le : ka ≤ wlen := by
    cases hcarve : carve <;> simp only [ka, hcarve, Bool.false_eq_true, ↓reduceIte]
    · exact Nat.le_refl _
    · have hs := hsh.2 hcarve
      exact Nat.le_trans hs.2.2 (Nat.le_trans (Nat.le_add_right _ _)
        (vibesatVmBaseOff_bounds hs.1).2.2.1)
  have hwp₁ := vibesat_solve_bytes_wasm_detEnv_spec (topoMod := topoMod) (fuel := fuel)
    hbuf₁ hdj₁ hsh hm₁_inv
  have hwp₂ := vibesat_solve_bytes_wasm_detEnv_spec (topoMod := topoMod) (fuel := fuel)
    hbuf₂ hdj₂ hsh hm₂_inv
  have hDetOk₁ := hDetOk ρ₁
  have hDetOk₂ := hDetOk ρ₂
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
    have hclen_nat : (BitVec.ofNat 64 cnfBytes.length).toNat = cnfBytes.length :=
      bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbuf₁.in_fit)
    exact ⟨by decide, Nat.zero_le _, by rw [hclen_nat]; exact Nat.le_refl _⟩
  have hbc : ScalRel vibesatRelocCfg ρ₁ ρ₂ (.baseCap 1 0) i64 (BitVec.ofNat 64 ka) := by
    have hka_nat : (BitVec.ofNat 64 ka).toNat = ka :=
      bv64_toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_trans hka_le (Nat.le_add_left _ _))
        hbuf₁.work_fit)
    have hle_tot : ka ≤ totalRegionSize vibesatRelocCfg ρ₁ := by
      rw [vibesat_totalRegionSize_v (inLen := cnfBytes.length) inPtr₁ workPtr₁ hsh]
      cases carve <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.le_trans hka_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      · exact Nat.le_trans hka_le (Nat.le_add_left _ _)
    have h1le : 1 ≤ 2 ^ 40 := by decide
    exact ⟨by decide, Nat.zero_le _, by rw [hka_nat]; exact hle_tot,
      by rw [hka_nat]
         exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hka_le _) h1le)
           hbuf₁.workHeadroom,
      by rw [hka_nat]
         exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hka_le _) h1le)
           hbuf₂.workHeadroom⟩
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
  have hfit1_w : wOut₁.length ≤ 2 ^ 64 :=
    hw1_len ▸ Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbuf₁.work_fit)
  obtain ⟨vp', hlv_vp', hvp_rd⟩ := readU64LE_eq_loadVal (off := 2368) hfit1_w hm1_w
    (hw1_len ▸ Nat.le_trans (by decide : 2368 + 8 ≤ 3456) hsh.1)
  obtain ⟨mv', hlv_mv', hmv_rd⟩ := readU64LE_eq_loadVal (off := 2304) hfit1_w hm1_w
    (hw1_len ▸ Nat.le_trans (by decide : 2304 + 8 ≤ 3456) hsh.1)
  rw [hlv_vp, Option.some.injEq] at hlv_vp'; subst hlv_vp'
  rw [hlv_mv, Option.some.injEq] at hlv_mv'; subst hlv_mv'
  rw [← hvp_rd] at hge hhi; rw [← hmv_rd] at hhi
  exact vibesat_extractSolverModel_eq_of_memRel hbuf₁ hbuf₂ hsh hw1_len hw2_len hreloc.2
    hm1_w hm2_w hge hhi

end LeanQbe.T.Examples.Vibesat.DetReloc
