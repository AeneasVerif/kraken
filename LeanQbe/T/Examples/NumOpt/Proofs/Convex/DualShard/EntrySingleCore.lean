/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.SliceAndElitist
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualShard.EntryWorkerReduce
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.GroupConjHiCases
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.DualShard.EntrySingleCore`: Single-Call Checker Core & Epilogue WP Proof
  (`<= std3`)

Verifies `bwen_dual_shard_check_single_bytes` (`bwen_dual_shard.h`) completely under the
default heartbeat budget, establishing `BwenDsSingleWitness` (`decodeProbWords pws = some P` +
`UnifiedCertWitness`) directly!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk false
set_option framecalc.normIdx false

namespace LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingleCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.DualShard
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Checker.GroupConjHiCases
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.SliceAndElitist
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntryWorkerReduce
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, Framing & Weak-Duality Helpers -/

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_sub_le_sub {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact rat_add_le_add h1 (Rat.neg_le_neg h2)

private theorem rat_nonneg_add_one {x : Rat} (hnn : 0 ≤ x) : 0 ≤ x + 1 := by
  rw [← Rat.zero_add (0 : Rat)]; exact rat_add_le_add hnn (by decide)

private theorem rat_le_add_one_sq {x : Rat} (hnn : 0 ≤ x) : x ≤ (x + 1) * (x + 1) := by
  have h1 : 0 ≤ x + 1 := rat_nonneg_add_one hnn
  have h2 : (1 : Rat) ≤ x + 1 := by
    have h := Rat.add_le_add_right (c := (1 : Rat)).mpr hnn
    rwa [Rat.zero_add] at h
  have h3 : x * 1 ≤ x * (x + 1) := Rat.mul_le_mul_of_nonneg_left h2 hnn
  have h4 : x * (x + 1) ≤ (x + 1) * (x + 1) := by
    have hle : x ≤ x + 1 := by
      have h := Rat.add_le_add_left (c := x).mpr (by decide : (0 : Rat) ≤ 1)
      rwa [Rat.add_zero] at h
    exact Rat.mul_le_mul_of_nonneg_right hle h1
  rw [Rat.mul_one] at h3; exact Rat.le_trans h3 h4

private theorem bv64_add_one_toNat {a lim : BitVec 64}
    (hlt : a.toNat < lim.toNat) (hlim : lim.toNat ≤ bwenMaxDim) :
    (a + 1).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hlim) (by decide))]

private theorem sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  have h1 : b - a = (b - (a + 1)) + 1 := by
    rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
  exact h1 ▸ Nat.lt_succ_self _

private theorem dsOutMem_split4_168 (workPtr : BitVec 64) (o : BwenDsOutStruct) :
    BwenDsOutMem (workPtr + 168#64) o =
      (array64 (workPtr + 168#64) [o.D_lo, o.P_hi, o.gap_hi, o.rad_hi] ⋆
       array64 (workPtr + 200#64) [o.tmp_lo, o.tmp_hi, o.inv_1mc_hi, o.ct_hi, o.eta_n,
         o.partial_conj_hi, o.partial_reg_hi] ⋆
       array64 (workPtr + 256#64) [o.pS4, o.pA2_4, o.pCacheVlo, o.pCacheVhi, o.pCacheCn,
         o.pScreenOut, o.screenBase] ⋆
       array64 (workPtr + 312#64) [o.certified, o.screenedCount, o.errCode]) := by
  rw [dsOutMem_split4, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl

private abbrev dsCacheOff (n : BitVec 64) : BitVec 64 := 400#64 + 2#64 * n * 8#64

private def dsErrHdr (n p err : BitVec 64) : List (BitVec 64) :=
  [0#64, ivNInfBits, ivPInfBits, ivPInfBits, err, 0#64, n, p]

private def dsCacheLensOk (doScr : Bool) (p : Nat) (vlo vhi cn : List (BitVec 64)) : Prop :=
  doScr = true → vlo.length = p ∧ vhi.length = p ∧ cn.length = p

private def dsCachePtrsOk (workPtr n p : BitVec 64) (doScr : Bool)
    (out1 : BwenDsOutStruct) : Prop :=
  (doScr = true →
    out1.pCacheVlo = workPtr + dsCacheOff n ∧
    out1.pCacheVhi = workPtr + dsCacheOff n + p * 8#64 ∧
    out1.pCacheCn = workPtr + dsCacheOff n + 2#64 * p * 8#64) ∧
  (doScr = false → out1.pCacheVlo = 0#64)

private def dsScrMem (workPtr n p : BitVec 64) (doScr : Bool)
    (vlo vhi cn : List (BitVec 64)) (scr : List (BitVec 8)) : Mem 64 → Prop :=
  if doScr then
    array64 (workPtr + dsCacheOff n) vlo ⋆
    array64 (workPtr + dsCacheOff n + p * 8#64) vhi ⋆
    array64 (workPtr + dsCacheOff n + 2#64 * p * 8#64) cn ⋆
    array (t := i8) (workPtr + dsCacheOff n + 3#64 * p * 8#64) scr
  else emp

private def dsFlatMem (certPtr workPtr : BitVec 64) (doScr : Bool)
    (ps1 : BwenProbStruct) (pbuf : ProbBufs) (certHdr betaWs thetaWs : List (BitVec 64))
    (hdr : List (BitVec 64)) (out : BwenDsOutStruct)
    (s4 a2 w2n vlo vhi cn : List (BitVec 64)) (scr : List (BitVec 8))
    (Rtail' : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
  array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
  array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out ⋆
  array64 (workPtr + 336#64) s4 ⋆ array64 (workPtr + 368#64) a2 ⋆
  array64 (workPtr + 400#64) w2n ⋆ dsScrMem workPtr ps1.n ps1.p doScr vlo vhi cn scr ⋆ Rtail'

private def dsRejoinOk (probPtr certPtr workPtr : BitVec 64) (doScr : Bool)
    (pb cb wb : List UInt8) (ps1 : BwenProbStruct) (pbuf : ProbBufs)
    (certHdr betaWs thetaWs : List (BitVec 64)) (scrLen : Nat)
    (R Rtail' : Mem 64 → Prop) : Prop :=
  ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
    (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
    hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
    dsCacheLensOk doScr ps1.p.toNat vlo' vhi' cn' →
    w2n'.length = 2 * ps1.n.toNat → scr'.length = scrLen →
    dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out'
      s4' a2' w2n' vlo' vhi' cn' scr' Rtail' m' →
    ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m'

private def dsAuxExtra (workPtr n p : BitVec 64) (doScr : Bool)
    (vlo vhi cn : List (BitVec 64)) (scrBs0 : List (BitVec 8)) : Mem 64 → Prop :=
  if doScr then
    (if workPtr + dsCacheOff n = 0#64 then
      array64 (workPtr + dsCacheOff n) vlo ⋆
      array64 (workPtr + dsCacheOff n + p * 8#64) vhi ⋆
      array64 (workPtr + dsCacheOff n + 2#64 * p * 8#64) cn else emp) ⋆
    array (t := i8) (workPtr + dsCacheOff n + 3#64 * p * 8#64) scrBs0
  else emp

private theorem ds_useCache_iff {workPtr n p : BitVec 64} {doScr : Bool}
    {out1 : BwenDsOutStruct} (hpC : dsCachePtrsOk workPtr n p doScr out1) :
    (out1.pCacheVlo = 0#64) ↔ ((doScr && (workPtr + dsCacheOff n != 0#64)) = false) := by
  cases hdo : doScr
  · simp [hpC.2 hdo]
  · have h1 := (hpC.1 hdo).1; simp [h1]

private theorem ds_pack_aux_eq {workPtr n p : BitVec 64} {doScr : Bool}
    {out1 out' : BwenDsOutStruct} {s4' a2' vlo' vhi' cn' : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)}
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpScr : out1.pScreenOut = 0#64) (hpC : dsCachePtrsOk workPtr n p doScr out1)
    (hme' : DsOutMetaEq out' out1) :
    (array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
     dsScrMem workPtr n p doScr vlo' vhi' cn' scrBs0) =
    (DsAuxMem out' ⟨s4', a2',
      if doScr && (workPtr + dsCacheOff n != 0#64) then vlo' else [],
      if doScr && (workPtr + dsCacheOff n != 0#64) then vhi' else [],
      if doScr && (workPtr + dsCacheOff n != 0#64) then cn' else [], []⟩ ⋆
     dsAuxExtra workPtr n p doScr vlo' vhi' cn' scrBs0) := by
  rw [dsAuxMem_eq_of_meta _ hme']; unfold DsAuxMem dsAuxExtra dsScrMem
  rw [hpS4, hpA2, hpScr]
  cases hdo : doScr
  · simp [hpC.2 hdo, sep_emp]
  · obtain ⟨h1, h2, h3⟩ := hpC.1 hdo
    by_cases h0 : workPtr + dsCacheOff n = 0#64
    · simp [h0, h1, sep_emp]
    · simp [h0, h1, h2, h3, sep_emp]; fperm

private theorem ds_flat_to_aux {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {out1 outG : BwenDsOutStruct}
    {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpScr : out1.pScreenOut = 0#64) (hpC : dsCachePtrsOk workPtr ps1.n ps1.p doScr out1)
    (hme : DsOutMetaEq outG out1)
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr outG
      s4 a2 w2n vlo vhi cn scrBs0 Rtail' m) :
    (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 (certPtr + 16#64) betaWs ⋆
      array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
      BwenDsOutMem (workPtr + 168#64) outG ⋆
      DsAuxMem outG ⟨s4, a2,
        if doScr && (workPtr + dsCacheOff ps1.n != 0#64) then vlo else [],
        if doScr && (workPtr + dsCacheOff ps1.n != 0#64) then vhi else [],
        if doScr && (workPtr + dsCacheOff ps1.n != 0#64) then cn else [], []⟩ ⋆
      (array64 certPtr certHdr ⋆ array64 workPtr hdr ⋆ array64 (workPtr + 400#64) w2n ⋆
        dsAuxExtra workPtr ps1.n ps1.p doScr vlo vhi cn scrBs0 ⋆ Rtail')) m := by
  unfold dsFlatMem at hm
  have h1 : ((array64 (workPtr + 336#64) s4 ⋆ array64 (workPtr + 368#64) a2 ⋆
      dsScrMem workPtr ps1.n ps1.p doScr vlo vhi cn scrBs0) ⋆
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
       array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
       array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) outG ⋆
       array64 (workPtr + 400#64) w2n ⋆ Rtail')) m := fperm% hm
  rw [ds_pack_aux_eq hpS4 hpA2 hpScr hpC hme] at h1
  exact fperm% h1

private theorem ds_aux_to_flat {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr w2n vlo vhi cn : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {out1 out2 : BwenDsOutStruct} {ab2 : DsAuxBufs}
    {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hpS4 : out1.pS4 = workPtr + 336#64) (hpA2 : out1.pA2_4 = workPtr + 368#64)
    (hpScr : out1.pScreenOut = 0#64) (hpC : dsCachePtrsOk workPtr ps1.n ps1.p doScr out1)
    (hme : DsOutMetaEq out2 out1)
    (hm : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 (certPtr + 16#64) betaWs ⋆
      array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
      BwenDsOutMem (workPtr + 168#64) out2 ⋆ DsAuxMem out2 ab2 ⋆
      (array64 certPtr certHdr ⋆ array64 workPtr hdr ⋆ array64 (workPtr + 400#64) w2n ⋆
        dsAuxExtra workPtr ps1.n ps1.p doScr vlo vhi cn scrBs0 ⋆ Rtail')) m) :
    dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out2
      ab2.s4Ws ab2.a2Ws w2n
      (if doScr && (workPtr + dsCacheOff ps1.n != 0#64) then ab2.vloWs else vlo)
      (if doScr && (workPtr + dsCacheOff ps1.n != 0#64) then ab2.vhiWs else vhi)
      (if doScr && (workPtr + dsCacheOff ps1.n != 0#64) then ab2.cnWs else cn)
      scrBs0 Rtail' m := by
  let useCache := doScr && (workPtr + dsCacheOff ps1.n != 0#64)
  let vlo2 := if useCache then ab2.vloWs else vlo
  let vhi2 := if useCache then ab2.vhiWs else vhi
  let cn2 := if useCache then ab2.cnWs else cn
  have hEqAux : (DsAuxMem out2 ab2 ⋆ dsAuxExtra workPtr ps1.n ps1.p doScr vlo vhi cn scrBs0) =
      (DsAuxMem out2 ⟨ab2.s4Ws, ab2.a2Ws,
        if useCache then vlo2 else [], if useCache then vhi2 else [],
        if useCache then cn2 else [], []⟩ ⋆
       dsAuxExtra workPtr ps1.n ps1.p doScr vlo2 vhi2 cn2 scrBs0) := by
    rw [dsAuxMem_eq_of_meta _ hme, dsAuxMem_eq_of_meta _ hme]
    unfold DsAuxMem dsAuxExtra; rw [hpS4, hpA2, hpScr]
    cases hdo : doScr
    · simp [hpC.2 hdo, sep_emp]
    · obtain ⟨h1, _, _⟩ := hpC.1 hdo
      by_cases h0 : workPtr + dsCacheOff ps1.n = 0#64
      · simp [useCache, h0, h1, vlo2, vhi2, cn2, sep_emp]
      · simp [useCache, hdo, h0, h1, vlo2, vhi2, cn2, sep_emp]
  have h1 : ((DsAuxMem out2 ab2 ⋆ dsAuxExtra workPtr ps1.n ps1.p doScr vlo vhi cn scrBs0) ⋆
      (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
       array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
       array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out2 ⋆
       array64 (workPtr + 400#64) w2n ⋆ Rtail')) m := fperm% hm
  rw [hEqAux] at h1
  dsimp only [useCache] at h1
  rw [← ds_pack_aux_eq hpS4 hpA2 hpScr hpC hme] at h1
  unfold dsFlatMem; exact fperm% h1

private theorem ds_cache_lens_req {workPtr n p : BitVec 64} {doScr : Bool}
    {out1 outG : BwenDsOutStruct} {vlo vhi cn : List (BitVec 64)}
    (hpC : dsCachePtrsOk workPtr n p doScr out1) (hme : DsOutMetaEq outG out1)
    (hC : dsCacheLensOk doScr p.toNat vlo vhi cn) (hne : outG.pCacheVlo ≠ 0#64) :
    (if doScr && (workPtr + dsCacheOff n != 0#64) then vlo else []).length = p.toNat ∧
    (if doScr && (workPtr + dsCacheOff n != 0#64) then vhi else []).length = p.toNat ∧
    (if doScr && (workPtr + dsCacheOff n != 0#64) then cn else []).length = p.toNat := by
  have huT : (doScr && (workPtr + dsCacheOff n != 0#64)) = true := by
    cases hu : (doScr && (workPtr + dsCacheOff n != 0#64))
    · exact absurd (hme.2.2.2.2.2.1.trans ((ds_useCache_iff hpC).mpr hu)) hne
    · rfl
  have hdsT : doScr = true := (Bool.and_eq_true _ _ |>.mp huT).1
  simp [huT, (hC hdsT).1, (hC hdsT).2.1, (hC hdsT).2.2]

private theorem ds_cache_lens_upd {doScr : Bool} {p : Nat} {useCache : Bool}
    {vlo vhi cn vlo' vhi' cn' : List (BitVec 64)}
    (hC : dsCacheLensOk doScr p vlo vhi cn)
    (hv1 : vlo'.length = (if useCache then vlo else []).length)
    (hv2 : vhi'.length = (if useCache then vhi else []).length)
    (hcn : cn'.length = (if useCache then cn else []).length) :
    dsCacheLensOk doScr p
      (if useCache then vlo' else vlo) (if useCache then vhi' else vhi)
      (if useCache then cn' else cn) := fun hds => by
  cases useCache
  · exact hC hds
  · simp [hv1, hv2, hcn, (hC hds).1, (hC hds).2.1, (hC hds).2.2]

private theorem dsFlatMem_focus_hdr {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop, (array64 workPtr hdr ⋆ R0) m ∧
      ∀ hdr' m', (array64 workPtr hdr' ⋆ R0) m' →
        dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr' out
          s4 a2 w2n vlo vhi cn scr Rtail' m' := by
  unfold dsFlatMem at hm ⊢
  exact ⟨_, fperm% hm, fun _ _ hm' => fperm% hm'⟩

private theorem dsFlatMem_focus_hdr_out {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop,
      (array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out ⋆ R0) m ∧
      ∀ hdr' m', (array64 workPtr hdr' ⋆ BwenDsOutMem (workPtr + 168#64) out ⋆ R0) m' →
        dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr' out
          s4 a2 w2n vlo vhi cn scr Rtail' m' := by
  unfold dsFlatMem at hm ⊢
  exact ⟨_, fperm% hm, fun _ _ hm' => fperm% hm'⟩

private theorem dsFlatMem_focus_hdr_outTail {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop,
      (array64 workPtr hdr ⋆
       array64 (workPtr + 312#64) [out.certified, out.screenedCount, out.errCode] ⋆ R0) m ∧
      ∀ hdr' m',
        (array64 workPtr hdr' ⋆
         array64 (workPtr + 312#64) [out.certified, out.screenedCount, out.errCode] ⋆ R0) m' →
        dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr' out
          s4 a2 w2n vlo vhi cn scr Rtail' m' := by
  unfold dsFlatMem at hm ⊢
  rw [dsOutMem_split4_168] at hm ⊢
  exact ⟨_, fperm% hm, fun _ _ hm' => fperm% hm'⟩

private theorem dsFlatMem_read_out_partials {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop,
      (array64 (workPtr + 200#64) [out.tmp_lo, out.tmp_hi, out.inv_1mc_hi, out.ct_hi, out.eta_n,
        out.partial_conj_hi, out.partial_reg_hi] ⋆ R0) m := by
  unfold dsFlatMem at hm; rw [dsOutMem_split4_168] at hm; exact ⟨_, fperm% hm⟩

private theorem dsFlatMem_read_out_cache {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop,
      (array64 (workPtr + 256#64) [out.pS4, out.pA2_4, out.pCacheVlo, out.pCacheVhi, out.pCacheCn,
        out.pScreenOut, out.screenBase] ⋆ R0) m := by
  unfold dsFlatMem at hm; rw [dsOutMem_split4_168] at hm; exact ⟨_, fperm% hm⟩

private theorem dsFlatMem_read_prob {certPtr workPtr : BitVec 64} {doScr : Bool}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop, (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ R0) m := by
  unfold dsFlatMem at hm; exact ⟨_, fperm% hm⟩

private theorem dsFlatMem_focus_scr {certPtr workPtr : BitVec 64}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs hdr s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scr : List (BitVec 8)} {out : BwenDsOutStruct} {Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hm : dsFlatMem certPtr workPtr true ps1 pbuf certHdr betaWs thetaWs hdr out
      s4 a2 w2n vlo vhi cn scr Rtail' m) :
    ∃ R0 : Mem 64 → Prop,
      (array (t := i8) (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64) scr ⋆ R0) m ∧
      ∀ scr' m',
        (array (t := i8) (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64) scr' ⋆ R0) m' →
        dsFlatMem certPtr workPtr true ps1 pbuf certHdr betaWs thetaWs hdr out
          s4 a2 w2n vlo vhi cn scr' Rtail' m' := by
  unfold dsFlatMem dsScrMem at hm ⊢
  simp only [↓reduceIte] at hm ⊢
  exact ⟨_, fperm% hm, fun _ _ hm' => fperm% hm'⟩

private theorem ds_ret0_of_err {Q : Post [i64]}
    {probPtr certPtr workPtr : BitVec 64} (err : BitVec 64) {doScr : Bool} {pb cb wb : List UInt8}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {out : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m' : Mem 64}
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs thetaWs
      scrBs0.length R Rtail')
    (hs4 : s4.length = 4) (ha2 : a2.length = 4)
    (hC : dsCacheLensOk doScr ps1.p.toNat vlo vhi cn) (hw2n : w2n.length = 2 * ps1.n.toNat)
    (hm' : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p err) out s4 a2 w2n vlo vhi cn scrBs0 Rtail' m') :
    Q (0#64, ()) m' := by
  obtain ⟨wb', hl', _, hm''⟩ :=
    hRejoin (dsErrHdr ps1.n ps1.p err) out s4 a2 vlo vhi cn w2n scrBs0 m'
      rfl hs4 ha2 hC hw2n rfl hm'
  exact hRet0 wb' m' hl' hm''

private theorem wp_jnz_false_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz (Arg.var false) t e) m := by
  rw [wp_jnz]; exact ⟨fun h => Bool.noConfusion h, fun _ => he⟩

private theorem wp_load_array_f64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {a : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load f64 a k) m := by
  have hl : loadVal m f64 a.val = some xs[i] := by
    have h := heq ▸ loadVal_array64 hi hm
    unfold loadVal at h ⊢; exact h
  exact ⟨xs[i], hl, hk⟩

private theorem ds_wp_wr_u64_body {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {workPtr : BitVec 64} {hdr : List (BitVec 64)} {i : Nat} {off : BitVec 64}
    {v : Arg Val i64} {J : Cont []} {R0 : Mem 64 → Prop} {m : Mem 64}
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hi : i < hdr.length)
    (hm : (array64 workPtr hdr ⋆ R0) m)
    (hJ : ∀ m', (array64 workPtr (hdr.set i v.val) ⋆ R0) m' → J () m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm off, ())) fun p =>
        Expr.let_ (Op.mk (.mul i64) (Arg.imm 0#64, Arg.imm 8#64, ())) fun p1 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p1.fst, ())) fun p2 =>
        Expr.store v (Arg.var p2.fst) (Expr.jump J ())) m := by
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  rw [wp_let_mul_eq]; dsimp only [lift2, i64, Arg.val]
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  refine wp_store_array64 (i := i)
    (by dsimp only [Arg.val]; rw [hoff]; show workPtr + _ + 0#64 = _; exact BitVec.add_zero _)
    hi hm fun m' hm' => ?_
  rw [wp_jump]; exact hJ m' hm'

private theorem ds_wp_wr_f64_body {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {workPtr : BitVec 64} {hdr : List (BitVec 64)} {i : Nat} {off : BitVec 64}
    {v : Arg Val f64} {J : Cont []} {R0 : Mem 64 → Prop} {m : Mem 64}
    (hoff : off = BitVec.ofNat 64 (8 * i)) (hi : i < hdr.length)
    (hm : (array64 workPtr hdr ⋆ R0) m)
    (hJ : ∀ m', (array64 workPtr (hdr.set i v.val) ⋆ R0) m' → J () m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (.bitcast f64 i64 rfl) (v, ())) fun p =>
        Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => Expr.jump J ()) Blocks.nil)
          fun Js =>
            Expr.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm off, ())) fun p1 =>
            Expr.let_ (Op.mk (.mul i64) (Arg.imm 0#64, Arg.imm 8#64, ())) fun p2 =>
            Expr.let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.var p2.fst, ())) fun p3 =>
            Expr.store (Arg.var p.fst) (Arg.var p3.fst) (Expr.jump Js.fst ())) m := by
  rw [wp_let_bitcast_eq]
  refine wp_step_grp0 (fun m' => (array64 workPtr (hdr.set i v.val) ⋆ R0) m')
    (fun J1 hJ1 => ds_wp_wr_u64_body (i := i) hoff hi hm hJ1)
    (fun _ m' hm' => by simp only [Blocks.get, wp_jump]; exact hJ m' hm')

private theorem ds_err_const_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr : BitVec 64} {errArg : Arg Val i64} {doScr : Bool}
    {pb cb wb : List UInt8} {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {out : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs thetaWs
      scrBs0.length R Rtail')
    (hs4 : s4.length = 4) (ha2 : a2.length = 4)
    (hC : dsCacheLensOk doScr ps1.p.toNat vlo vhi cn) (hw2n : w2n.length = 2 * ps1.n.toNat)
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out s4 a2 w2n vlo vhi cn scrBs0 Rtail' m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => Expr.ret (Arg.imm 0#64, ()))
          Blocks.nil)
        fun Js =>
          Expr.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 32#64, ())) fun p =>
          Expr.let_ (Op.mk (.mul i64) (Arg.imm 0#64, Arg.imm 8#64, ())) fun p1 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p1.fst, ())) fun p2 =>
          Expr.store errArg (Arg.var p2.fst) (Expr.jump Js.fst ())) m := by
  obtain ⟨R0, hm0, hR0⟩ := dsFlatMem_focus_hdr hm
  refine wp_step_grp0 (fun m' => (array64 workPtr (dsErrHdr ps1.n ps1.p errArg.val) ⋆ R0) m')
    (fun J hJ => ds_wp_wr_u64_body (i := 4) rfl (by show 4 < 8; decide) hm0 hJ)
    (fun _ m' hm' => by
      simp only [Blocks.get, wp_ret]
      exact ds_ret0_of_err errArg.val hRet0 hRejoin hs4 ha2 hC hw2n (hR0 _ _ hm'))

private theorem ds_err_out_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr : BitVec 64} {doScr : Bool}
    {pb cb wb : List UInt8} {ps1 : BwenProbStruct} {pbuf : ProbBufs}
    {certHdr betaWs thetaWs s4 a2 w2n vlo vhi cn : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {out : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m : Mem 64}
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs thetaWs
      scrBs0.length R Rtail')
    (hs4 : s4.length = 4) (ha2 : a2.length = 4)
    (hC : dsCacheLensOk doScr ps1.p.toNat vlo vhi cn) (hw2n : w2n.length = 2 * ps1.n.toNat)
    (hm : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out s4 a2 w2n vlo vhi cn scrBs0 Rtail' m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (.add i64) (Arg.var (workPtr + 168#64), Arg.imm 160#64, ())) fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => Expr.ret (Arg.imm 0#64, ()))
           Blocks.nil)
         fun Js =>
           Expr.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 32#64, ())) fun p =>
           Expr.let_ (Op.mk (.mul i64) (Arg.imm 0#64, Arg.imm 8#64, ())) fun p1 =>
           Expr.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var p1.fst, ())) fun p2 =>
           Expr.store (Arg.var ld) (Arg.var p2.fst) (Expr.jump Js.fst ())) m := by
  obtain ⟨R0, hm0, _⟩ := dsFlatMem_focus_hdr_outTail hm
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  have hmL : (array64 (workPtr + 312#64) [out.certified, out.screenedCount, out.errCode] ⋆
      (array64 workPtr (dsErrHdr ps1.n ps1.p bwenErrBadBuf) ⋆ R0)) m := fperm% hm0
  refine wp_load_array64 (i := 2)
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl) (by show 2 < 3; decide)
    hmL ?_
  exact ds_err_const_exit_wp (errArg := Arg.var out.errCode) hRet0 hRejoin hs4 ha2 hC hw2n hm

private theorem unifiedCertWitness_of_single
    {ps : BwenProbStruct} {pbuf : ProbBufs} {P : UnifiedProb}
    {betaWs thetaWs : List (BitVec 64)}
      {tolBits dLo pHi gapHi dualFitLo fitHi omegaHi regHi : BitVec 64}
    (hVal : ValidatedProb ps pbuf P)
    (hbetaL : betaWs.length = ps.p.toNat)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hdLoF : f64IsFinite dLo = true) (hpHiF : f64IsFinite pHi = true)
    (hgapF : f64IsFinite gapHi = true) (hgapNN : 0 ≤ f64ValRat gapHi)
    (hgapLe : f64ValRat gapHi ≤ f64ValRat tolBits)
    (hsubGap : f64ValRat pHi - f64ValRat dLo ≤ f64ValRat gapHi)
    (hdLoSub : f64ValRat dLo ≤ f64ValRat dualFitLo - f64ValRat omegaHi)
    (hpHiAdd : f64ValRat fitHi + f64ValRat regHi ≤ f64ValRat pHi)
    (hDualFit : f64ValRat dualFitLo ≤ dot P.y (fun i => f64ValRat (thetaWs.getD i.val 0#64)) -
      (1 / 2) * normSq (n := P.n) (fun i => f64ValRat (thetaWs.getD i.val 0#64)))
    (hPrimalFit : (1 / 2) * normSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64))) ≤
      f64ValRat fitHi)
    (hBetaCols : ∀ j : Nat, j < ps.p.toNat → ColBoxFeas pbuf j (betaWs.getD j 0#64))
    (hBlock : (ps.nGroups = 0#64 ∧ BwenSliceCertified P betaWs thetaWs 0 ps.p.toNat omegaHi regHi) ∨
              GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps) omegaHi regHi) :
    UnifiedCertWitness P betaWs tolBits dLo pHi gapHi := by
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hC := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBetaFin : ∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true :=
    fun j => (hBetaCols j.val (hPp.symm ▸ j.isLt)).1
  have hBoxFeas : P.BoxFeas β := fun j => by
    obtain ⟨_, loO, hiO, hdl, hdh, hloS, hhiS⟩ := hBetaCols j.val (hPp.symm ▸ j.isLt)
    have hloEq := Option.some.inj (hdl.symm.trans (hC j).2.2.2.2.2.2.1)
    have hhiEq := Option.some.inj (hdh.symm.trans (hC j).2.2.2.2.2.2.2)
    exact ⟨hloEq ▸ hloS, hhiEq ▸ hhiS⟩
  refine ⟨hbetaL.trans hPp, htolF, htolNN, hdLoF, hpHiF, hgapF, hgapNN, hgapLe, hsubGap,
    hBetaFin, ?_⟩
  rcases hBlock with ⟨hng0, _, _, ⟨cVec, hBdC, hSumC⟩, hRegB⟩ | hGrp
  · have hng0P : P.ng = 0 := hVal.2.2.1.symm.trans (by rw [hng0]; rfl)
    have hEff1 : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hng0P]
    have hEffPos : 0 < P.effNg := hEff1 ▸ Nat.zero_lt_one
    have hP0 := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hng0P
    have hG0 : ∀ g : Fin P.effNg, P.g0 g = 0 ∧ P.g1 g = P.p ∧ P.gKind g = .bwen := fun g => by
      have hg0v : g.val = 0 := Nat.lt_one_iff.mp (hEff1 ▸ g.isLt)
      have h0eq : g.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hg0v
      have h1eq : g.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ :=
        Fin.ext (by simp [Fin.succ, hg0v, hEff1])
      exact ⟨by unfold UnifiedProb.g0; rw [h0eq]; exact hP0.1,
             by unfold UnifiedProb.g1; rw [h1eq]; exact hP0.2.1,
             (hP0.2.2 g).1⟩
    let sβ : Fin P.effNg → Rat := fun g =>
      rangeSum (P.g0 g) (P.g1 g) (fun j => ratSq (β j)) + 1
    let C : Fin P.effNg → Rat := fun _ => f64ValRat omegaHi
    refine ⟨sβ, θ, C, hBoxFeas, ?_, ?_, ?_, ?_⟩
    · intro g
      have hnn := rangeSum_nonneg (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
        (f := fun j => ratSq (β j)) (fun j _ _ => ratSq_nonneg (β j))
      exact ⟨rat_nonneg_add_one hnn, rat_le_add_one_sq hnn⟩
    · unfold UnifiedProb.unifiedObj
      have hfs : finSum (fun g : Fin P.effNg => P.blockPen g β (sβ g)) ≤ f64ValRat regHi := by
        have h1 : finSum (fun g : Fin P.effNg => P.blockPen g β (sβ g)) =
            P.blockPen ⟨0, hEffPos⟩ β (sβ ⟨0, hEffPos⟩) := by
          rw [finSum_eq_foldl_range _ (fun k =>
            if hk : k < P.effNg then P.blockPen ⟨k, hk⟩ β (sβ ⟨k, hk⟩) else 0)
            (fun i => by simp [i.isLt])]
          have hRng : List.range P.effNg = [0] := by rw [hEff1]; rfl
          rw [hRng]; simp [hEffPos, Rat.zero_add]
        rw [h1]; obtain ⟨hg0, hg1, hkd⟩ := hG0 ⟨0, hEffPos⟩
        unfold UnifiedProb.blockPen; simp only [hkd, hg0, hg1]; rwa [hPp] at hRegB
      exact Rat.le_trans (rat_add_le_add hPrimalFit hfs) hpHiAdd
    · have hfs : finSum C = f64ValRat omegaHi := by
        rw [finSum_eq_foldl_range _ (fun _ => f64ValRat omegaHi) (fun _ => rfl), hEff1]
        simp [List.range_succ, Rat.zero_add]
      rw [hfs]; exact Rat.le_trans hdLoSub (rat_sub_le_sub hDualFit Rat.le_refl)
    · intro g
      obtain ⟨hg0, hg1, hkd⟩ := hG0 g
      have h1 := P.blockConj_bwen g (P.xtVec θ) cVec (Or.inl hkd)
        (fun j _ _ z hl hh => hBdC j (Nat.zero_le _) (hPp.symm ▸ j.isLt) z hl hh)
      exact blockConjBound_mono h1 (by rw [hg0, hg1]; rwa [hPp] at hSumC)
  · have hEffEq := psEffNg_eq_of_val hVal
    obtain ⟨_, _, ⟨cGrp, hcbGrp, hSumC⟩, ⟨sβ, hNB0, hSumR⟩⟩ := hGrp
    refine ⟨sβ, θ, cGrp, hBoxFeas,
      fun g => hNB0 g (Nat.zero_le _) (hEffEq.symm ▸ g.isLt),
      by
        unfold UnifiedProb.unifiedObj; rw [hEffEq, rangeSum_full] at hSumR
        exact Rat.le_trans (rat_add_le_add hPrimalFit hSumR) hpHiAdd,
      by
        rw [hEffEq, rangeSum_full] at hSumC
        exact Rat.le_trans hdLoSub (rat_sub_le_sub hDualFit hSumC),
      fun g => hcbGrp g (Nat.zero_le _) (hEffEq.symm ▸ g.isLt)⟩

public section

c0_subexpr! dsSingleCoreSub from bwen_dual_shard_check_single_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, entry, to_call, to_jnz, jnzT, to_call, to_jnz, jnzT,
   to_group, body 0, to_group, body 0,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0]

end

private c0_subexpr! dsSingleGrpLoopSub from dsSingleCoreSub at
  [to_call, to_jnz, jnzT, to_group, entry, to_jnz, jnzF, to_group]

private c0_subexpr! dsSingleAfterDualSub from dsSingleCoreSub at
  [to_call, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! dsSinglePostFinSub from dsSingleAfterDualSub at
  [after_call "bwen_ds_finalize_gap"]

private c0_subexpr! dsSingleEpilogueSub from dsSinglePostFinSub at
  [to_group, body 0]

/-! ## 2. Epilogue & Post-Finalize Screening WP Proofs -/

private theorem ds_single_epilogue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {workPtr nBv pBv : BitVec 64} {okF : Bool} {outE : BwenDsOutStruct}
    {R : Mem 64 → Prop} {mE : Mem 64}
    (hm : (array64 workPtr (dsErrHdr nBv pBv bwenErrBadBuf) ⋆
        BwenDsOutMem (workPtr + 168#64) outE ⋆ R) mE)
    (hK : ∀ m' : Mem 64,
        (array64 workPtr [if okF then 1#64 else 0#64, outE.D_lo, outE.P_hi, outE.gap_hi,
          outE.errCode, outE.screenedCount, nBv, pBv] ⋆
          BwenDsOutMem (workPtr + 168#64) outE ⋆ R) m' →
        Q (if okF then 1#64 else 0#64, ()) m') :
    wp Γ Q X (dsSingleEpilogueSub workPtr (workPtr + 168#64) okF) mE := by
  unfold dsSingleEpilogueSub
  let rc : BitVec 64 := if okF then 1#64 else 0#64
  let out0 := [outE.D_lo, outE.P_hi, outE.gap_hi, outE.rad_hi]
  let out3 := [outE.certified, outE.screenedCount, outE.errCode]
  let Rw : Mem 64 → Prop :=
    array64 (workPtr + 200#64) [outE.tmp_lo, outE.tmp_hi, outE.inv_1mc_hi, outE.ct_hi,
      outE.eta_n, outE.partial_conj_hi, outE.partial_reg_hi] ⋆
    array64 (workPtr + 256#64) [outE.pS4, outE.pA2_4, outE.pCacheVlo, outE.pCacheVhi,
      outE.pCacheCn, outE.pScreenOut, outE.screenBase] ⋆ R
  let Rrest : Mem 64 → Prop :=
    array64 (workPtr + 168#64) out0 ⋆ array64 (workPtr + 312#64) out3 ⋆ Rw
  have hmW : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64,
      nBv, pBv] ⋆ Rrest) mE := by
    unfold dsErrHdr at hm; rw [dsOutMem_split4_168] at hm; exact fperm% hm
  clear hm
  have hTern : ∀ {rs} {Q' : Post rs} {m} (J : Cont [i64])
      (hJ : ∀ v m', m' = m ∧ v = rc → J (v, ()) m'),
      wp Γ Q' X (Expr.jnz (Arg.var okF) (Expr.jump J (Arg.imm 1#64, ()))
        (Expr.jump J (Arg.imm 0#64, ()))) m := fun J hJ => by
    cases okF <;> rw [wp_jnz, wp_jump, wp_jump]
    · exact ⟨fun h => Bool.noConfusion h, fun _ => hJ _ _ ⟨rfl, rfl⟩⟩
    · exact ⟨fun _ => hJ _ _ ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩
  refine wp_step_val rc hTern fun _ => ?_
  simp only [Blocks.get]
  refine wp_step_grp0
    (array64 workPtr [rc, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
      Rrest)
    (fun _ hJ => ds_wp_wr_u64_body (i := 0) rfl (by show 0 < 8; decide) hmW hJ)
    fun _ m1 hm1 => ?_
  clear hmW; simp only [Blocks.get]
  refine wp_load_array_f64 (base := workPtr + 168#64) (xs := out0) (i := 0)
    (by dsimp only [Arg.val]; exact (BitVec.add_zero (workPtr + 168#64)).symm)
    (by show 0 < 4; decide) (fperm% hm1) ?_
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
      Rrest)
    (fun _ hJ => ds_wp_wr_f64_body (i := 1) rfl (by show 1 < 8; decide) hm1 hJ)
    fun _ m2 hm2 => ?_
  clear hm1; simp only [Blocks.get]
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  refine wp_load_array_f64 (base := workPtr + 168#64) (xs := out0) (i := 1)
    rfl (by show 1 < 4; decide) (fperm% hm2) ?_
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, ivPInfBits, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
      Rrest)
    (fun _ hJ => ds_wp_wr_f64_body (i := 2) rfl (by show 2 < 8; decide) hm2 hJ)
    fun _ m3 hm3 => ?_
  clear hm2; simp only [Blocks.get]
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  refine wp_load_array_f64 (base := workPtr + 168#64) (xs := out0) (i := 2)
    rfl (by show 2 < 4; decide) (fperm% hm3) ?_
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, bwenErrBadBuf, 0#64, nBv, pBv] ⋆
      Rrest)
    (fun _ hJ => ds_wp_wr_f64_body (i := 3) rfl (by show 3 < 8; decide) hm3 hJ)
    fun _ m4 hm4 => ?_
  clear hm3; simp only [Blocks.get]
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  refine wp_load_array64 (base := workPtr + 312#64) (xs := out3) (i := 2)
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl)
    (by show 2 < 3; decide) (fperm% hm4) ?_
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, 0#64, nBv, pBv] ⋆
      Rrest)
    (fun _ hJ => ds_wp_wr_u64_body (i := 4) rfl (by show 4 < 8; decide) hm4 hJ)
    fun _ m5 hm5 => ?_
  clear hm4; simp only [Blocks.get]
  rw [wp_let_add_eq]; dsimp only [lift2, i64, Arg.val]
  refine wp_load_array64 (base := workPtr + 312#64) (xs := out3) (i := 1)
    (by dsimp only [Arg.val]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl)
    (by show 1 < 3; decide) (fperm% hm5) ?_
  refine wp_step_grp0
    (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, nBv,
      pBv] ⋆ Rrest)
    (fun _ hJ => ds_wp_wr_u64_body (i := 5) rfl (by show 5 < 8; decide) hm5 hJ)
    fun _ m6 hm6 => ?_
  clear hm5; simp only [Blocks.get]
  have hmDone : (array64 workPtr [rc, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode,
    outE.screenedCount, nBv, pBv] ⋆ BwenDsOutMem (workPtr + 168#64) outE ⋆ R) m6 := by
    rw [dsOutMem_split4_168]; exact fperm% hm6
  refine wp_step_val rc hTern fun _ => ?_
  simp only [Blocks.get, wp_ret]; exact hK m6 hmDone

private theorem ds_single_post_fin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr scrBuf : BitVec 64}
    {doScr okF : Bool} {pb cb wb : List UInt8}
    {certHdr betaWs thetaWs s4Ws a2Ws vloWs vhiWs cnWs w2n' : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out5 : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m9 : Mem 64}
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hw2n' : w2n'.length = 2 * ps1.n.toNat)
    (hs4L : s4Ws.length = 4) (ha2L : a2Ws.length = 4)
    (hCacheLs : dsCacheLensOk doScr ps1.p.toNat vloWs vhiWs cnWs)
    (hscrGeP : doScr = true → ps1.p.toNat ≤ scrBs0.length)
    (hscrBufEq : doScr = true → scrBuf = workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64)
    (hpCache5 : doScr = true →
      out5.pCacheVlo = workPtr + dsCacheOff ps1.n ∧
      out5.pCacheVhi = workPtr + dsCacheOff ps1.n + ps1.p * 8#64 ∧
      out5.pCacheCn = workPtr + dsCacheOff ps1.n + 2#64 * ps1.p * 8#64)
    (hOkWitness : okF = true → ∀ (outE : BwenDsOutStruct) (wb' : List UInt8),
      wb'.take 64 =
        bytes64 [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, ps1.n,
          ps1.p] →
      outE.D_lo = out5.D_lo → outE.P_hi = out5.P_hi →
      outE.gap_hi = out5.gap_hi → outE.errCode = out5.errCode →
      BwenDsSingleWitness pb cb wb')
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs thetaWs
      scrBs0.length R Rtail')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm9Flat : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out5 s4Ws a2Ws w2n' vloWs vhiWs cnWs scrBs0
      Rtail' m9) :
    wp Γ Q X (dsSinglePostFinSub workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p
      doScr scrBuf okF) m9 := by
  unfold dsSinglePostFinSub
  have hpM := hMeta.2.2.2.1
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJepilogue : ∀ (outE : BwenDsOutStruct) (scrF : List (BitVec 8)) (mE : Mem 64),
          scrF.length = scrBs0.length →
          outE.D_lo = out5.D_lo → outE.P_hi = out5.P_hi →
          outE.gap_hi = out5.gap_hi → outE.errCode = out5.errCode →
          dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
            (dsErrHdr ps1.n ps1.p bwenErrBadBuf) outE s4Ws a2Ws w2n' vloWs vhiWs cnWs scrF
            Rtail' mE →
          J () mE := by
        intro outE scrF mE hscF hD hP hG hEr hmE
        apply hJ () mE
        obtain ⟨ReNoHdr, hmEE, hReNoHdr⟩ := dsFlatMem_focus_hdr_out hmE
        fsplit_wp (ds_single_epilogue_wp hmEE ?_)
        intro mEf hmEf
        cases okF
        · obtain ⟨wb', hl', _, hm''⟩ := hRejoin
            [0#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, ps1.n,
              ps1.p]
            outE s4Ws a2Ws vloWs vhiWs cnWs w2n' scrF mEf rfl hs4L ha2L hCacheLs hw2n' hscF
            (hReNoHdr _ _ hmEf)
          exact hRet0 wb' mEf hl' hm''
        · let hdrOk : List (BitVec 64) :=
            [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount, ps1.n,
              ps1.p]
          obtain ⟨wb', hl', htk64, hm''⟩ := hRejoin hdrOk
            outE s4Ws a2Ws vloWs vhiWs cnWs w2n' scrF mEf rfl hs4L ha2L hCacheLs hw2n' hscF
            (hReNoHdr _ _ hmEf)
          exact hQ 1#64 wb' mEf hl' (Or.inr rfl) hm'' fun _ =>
            hOkWitness rfl outE wb' htk64 hD hP hG hEr
      clear hJ
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hdsT : doScr = true := by assumption
            have hsbEq := hscrBufEq hdsT
            obtain ⟨hpVlo5, hpVhi5, hpCn5⟩ := hpCache5 hdsT
            obtain ⟨hvloL, hvhiL, hcnL⟩ := hCacheLs hdsT
            rw [hsbEq]
            subst hdsT
            obtain ⟨Rscr, hmScr0, hRscr⟩ := dsFlatMem_focus_scr hm9Flat
            clear hm9Flat
            refine wp_loop_inv (ts := [i64])
              (fun (j, ()) mJ => j.toNat ≤ ps1.p.toNat ∧
                ∃ scrJ : List (BitVec 8), scrJ.length = scrBs0.length ∧
                  (array (t := i8) (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64) scrJ ⋆
                    Rscr) mJ)
              (fun (j, ()) _ => ps1.p.toNat - j.toNat)
              (fun Jz hJz => by
                sym => fsteps_nogrp; tactic => exact ⟨Nat.zero_le _, scrBs0, rfl, hmScr0⟩)
              (fun Jz (j, ()) mJ hinvZ ihZ => ?_)
            rcases hinvZ with ⟨hjLe, scrJ, hscrJL, hmJ⟩
            clear hmScr0
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hjLt : j.toNat < ps1.p.toNat := by assumption
                  rw [bv64_add_one_toNat hjLt hpM]; exact sub_succ_lt hjLt
              · tactic =>
                  have hjLt : j.toNat < ps1.p.toNat := by assumption
                  rename_i pk hpk _ hm'
                  exact ⟨by rw [bv64_add_one_toNat hjLt hpM]; exact Nat.succ_le_of_lt hjLt,
                    scrJ.set j.toNat 0#8, by rw [List.length_set, hscrJL], hpk ▸ hm'⟩
              · ftactic =>
                  have hmJFlat := hRscr scrJ mJ hmJ
                  clear hmJ
                  obtain ⟨Rc, hmC⟩ := dsFlatMem_read_out_cache hmJFlat
                  have hJ5 : Unit → _ := fun () => hmJFlat
                  clear hmJFlat
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmC
                      have hmJ := hJ5 ()
                      have hscP : ps1.p.toNat ≤ scrJ.length := hscrJL ▸ hscrGeP rfl
                      have hScrSp : array (t := i8)
                            (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64) scrJ =
                          (array (t := i8) (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64)
                            (scrJ.take ps1.p.toNat) ⋆
                           array (t := i8) (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64 +
                             BitVec.ofNat 64 ps1.p.toNat) (scrJ.drop ps1.p.toNat)) := by
                        conv => lhs; rw [← List.take_append_drop ps1.p.toNat scrJ]
                        rw [array_append (t := i8), List.length_take_of_le hscP,
                          show (i8 : Ty).bytes * ps1.p.toNat = ps1.p.toNat from Nat.one_mul _]
                      unfold dsFlatMem dsScrMem at hmJ
                      simp only [↓reduceIte] at hmJ
                      rw [hScrSp] at hmJ
                      let RscrC : Mem 64 → Prop :=
                        array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
                        array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                        array64 workPtr (dsErrHdr ps1.n ps1.p bwenErrBadBuf) ⋆
                        array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                        array64 (workPtr + 400#64) w2n' ⋆
                        array (t := i8) (workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64 +
                          BitVec.ofNat 64 ps1.p.toNat) (scrJ.drop ps1.p.toNat) ⋆ Rtail'
                      refine head_wp_call
                        (vs := (workPtr + 64#64, out5.pCacheVlo, out5.pCacheVhi, out5.pCacheCn,
                          workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64,
                          workPtr + 168#64, ())) rfl
                        (hScreen (workPtr + 64#64, out5.pCacheVlo, out5.pCacheVhi, out5.pCacheCn,
                            workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64,
                            workPtr + 168#64, ()) mJ _ X
                          ⟨ps1, pbuf, vloWs, vhiWs, cnWs, scrJ.take ps1.p.toNat, out5, RscrC,
                           (by rw [hpVlo5, hpVhi5, hpCn5]; exact fperm% hmJ),
                           hMeta, hvloL, hvhiL, hcnL, List.length_take_of_le hscP,
                           fun _ scrP' out6 m10 hscrP' hD6 hP6 hG6 _ _ hE6 _ hm10 => ?_⟩)
                      clear hmJ
                      sym =>
                        fsteps_nogrp; tactic =>
                          let scrF := scrP' ++ scrJ.drop ps1.p.toNat
                          refine hJepilogue out6 scrF m10
                            (by rw [List.length_append, List.length_drop, hscrP',
                                  Nat.add_sub_of_le hscP, hscrJL])
                            hD6 hP6 hG6 hE6 ?_
                          unfold dsFlatMem dsScrMem; simp only [↓reduceIte]
                          rw [hpVlo5, hpVhi5, hpCn5] at hm10
                          rw [array_append (t := i8) _ scrP' (scrJ.drop ps1.p.toNat), hscrP',
                            show i8.bytes * ps1.p.toNat = ps1.p.toNat from Nat.one_mul _]
                          exact fperm% hm10
        all_goals tactic =>
          exact hJepilogue out5 scrBs0 m9 rfl rfl rfl rfl rfl hm9Flat

/-! ## 3. Post-Dual Fit & Finalize-Gap WP Proof -/

private theorem ds_single_after_dual_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr tolBits flags scrBuf omegaHi regHi : BitVec 64}
    {doScr : Bool} {pb cb wb : List UInt8}
    {pws cws certHdr betaWs thetaWs s4Ws a2Ws vloWs vhiWs cnWs w2nWs : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out2 : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {m6 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = cws.getD 0 0#64) (hflEq : flags = cws.getD 1 0#64)
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hflags13 : flags = 1#64 ∨ flags = 3#64)
    (hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (cws.drop 2).take ps1.p.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat) (hthetaL : thetaWs.length = ps1.n.toNat)
    (hw2nL : w2nWs.length = 2 * ps1.n.toNat)
    (hs4L : s4Ws.length = 4) (ha2L : a2Ws.length = 4)
    (hCacheLs : dsCacheLensOk doScr ps1.p.toNat vloWs vhiWs cnWs)
    (hscrGeP : doScr = true → ps1.p.toNat ≤ scrBs0.length)
    (hscrBufEq : doScr = true → scrBuf = workPtr + dsCacheOff ps1.n + 3#64 * ps1.p * 8#64)
    (hpCache : doScr = true →
      out2.pCacheVlo = workPtr + dsCacheOff ps1.n ∧
      out2.pCacheVhi = workPtr + dsCacheOff ps1.n + ps1.p * 8#64 ∧
      out2.pCacheCn = workPtr + dsCacheOff ps1.n + 2#64 * ps1.p * 8#64)
    (hAllCols : ∀ j : Nat, j < ps1.p.toNat →
      ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
      ColBoxFeas pbuf j (betaWs.getD j 0#64))
    (hDualBlk : ∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
      (ps1.nGroups = 0#64 ∧ BwenSliceCertified P betaWs thetaWs 0 ps1.p.toNat omegaHi regHi) ∨
      GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps1) omegaHi regHi)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs thetaWs
      scrBs0.length R Rtail')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
        wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm6 : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out2 s4Ws a2Ws w2nWs vloWs vhiWs cnWs scrBs0
      Rtail' m6) :
    wp Γ Q X (dsSingleAfterDualSub workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p tolBits
      doScr (workPtr + 400#64) scrBuf (certPtr + 16#64) (certPtr + 16#64 +
        ps1.p * 8#64) omegaHi regHi) m6 := by
  unfold dsSingleAfterDualSub
  obtain ⟨P0, hValP⟩ := validatedProb_of_meta_and_cols hMeta
    (fun j hj => ⟨(hAllCols j hj).1, (hAllCols j hj).2.1⟩)
  obtain ⟨P, hn', hp', hng', hDecP, hX', hy', hC', hgp', hgk'⟩ :=
    decodeProbWords_of_parsed_validated hLay hValP
  let Rdf : Mem 64 → Prop :=
    array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
    array64 workPtr (dsErrHdr ps1.n ps1.p bwenErrBadBuf) ⋆
    array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
    array64 (workPtr + 400#64) w2nWs ⋆
    dsScrMem workPtr ps1.n ps1.p doScr vloWs vhiWs cnWs scrBs0 ⋆ Rtail'
  refine head_wp_call
    (vs := (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
    (hDualFit (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ()) m6 _ X
      ⟨ps1, pbuf, thetaWs, out2, Rdf, by unfold dsFlatMem at hm6; exact fperm% hm6,
       hMeta, hthetaL, fun dualFitLo out3 m7 hme3 hm7 hDualFitOk => ?_⟩)
  clear hm6
  have hm7Flat : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out3 s4Ws a2Ws w2nWs vloWs vhiWs cnWs scrBs0
      Rtail' m7 := by
    unfold dsFlatMem; exact fperm% hm7
  clear hm7
  sym =>
    fsteps_nogrp
    · fcall hSubLo; rename_i dLo hdLo
      fsteps_nogrp
      · ftactic =>
          have hdfF : f64IsFinite dualFitLo = true :=
            (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hdLoF : f64IsFinite dLo = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
          obtain ⟨_, hDualBd⟩ := hDualFitOk hdfF
          obtain ⟨_, _, hdLoSub⟩ := hdLo hdLoF
          let Rpf : Mem 64 → Prop :=
            array64 certPtr certHdr ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
            array64 workPtr (dsErrHdr ps1.n ps1.p bwenErrBadBuf) ⋆
            array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
            dsScrMem workPtr ps1.n ps1.p doScr vloWs vhiWs cnWs scrBs0 ⋆ Rtail'
          refine head_wp_call
            (vs := (workPtr + 64#64, certPtr + 16#64, workPtr + 400#64, workPtr + 168#64, ())) rfl
            (hPrimalFit (workPtr + 64#64, certPtr + 16#64, workPtr + 400#64, workPtr + 168#64,
              ()) m7 _ X
              ⟨ps1, pbuf, betaWs, w2nWs, out3, Rpf,
               by unfold dsFlatMem at hm7Flat; exact fperm% hm7Flat,
               hMeta, hbetaL, hw2nL, fun fitHi w2n' out4 m8 hw2n' hme4 hm8 hPFitOk => ?_⟩)
          clear hm7Flat
          have hm8Flat : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
              (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out4 s4Ws a2Ws w2n' vloWs vhiWs cnWs scrBs0
              Rtail' m8 := by
            unfold dsFlatMem; exact fperm% hm8
          clear hm8
          sym =>
            fsteps_nogrp
            · fcall hAddHi; rename_i pHi hpHi
              fsteps_nogrp
              · ftactic =>
                  have hfitF : f64IsFinite fitHi = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hpHiF : f64IsFinite pHi = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  obtain ⟨_, hPrimalBd⟩ := hPFitOk hfitF
                  obtain ⟨_, _, hpHiAdd⟩ := hpHi hpHiF
                  let Rfin : Mem 64 → Prop :=
                    ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
                    array64 (certPtr + 16#64) betaWs ⋆
                    array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
                    array64 workPtr (dsErrHdr ps1.n ps1.p bwenErrBadBuf) ⋆
                    array64 (workPtr + 336#64) s4Ws ⋆ array64 (workPtr + 368#64) a2Ws ⋆
                    array64 (workPtr + 400#64) w2n' ⋆
                    dsScrMem workPtr ps1.n ps1.p doScr vloWs vhiWs cnWs scrBs0 ⋆ Rtail'
                  refine head_wp_call
                    (vs := (pHi, dLo, tolBits, workPtr + 168#64, ())) rfl
                    (hFinalize (pHi, dLo, tolBits, workPtr + 168#64, ()) m8 _ X
                      ⟨out4, Rfin, by unfold dsFlatMem at hm8Flat; exact fperm% hm8Flat,
                       fun okF out5 m9 hme5 hm9 hFinOk => ?_⟩)
                  clear hm8Flat
                  have hm9Flat : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
                      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out5 s4Ws a2Ws w2n' vloWs vhiWs cnWs
                      scrBs0 Rtail' m9 := by
                    unfold dsFlatMem; exact fperm% hm9
                  clear hm9
                  have hme52 := dsOutMetaEq_trans hme5 (dsOutMetaEq_trans hme4 hme3)
                  have hOkWitness : okF = true → ∀ (outE : BwenDsOutStruct) (wb' : List UInt8),
                      wb'.take 64 =
                        bytes64 [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode,
                          outE.screenedCount, ps1.n, ps1.p] →
                      outE.D_lo = out5.D_lo → outE.P_hi = out5.P_hi →
                      outE.gap_hi = out5.gap_hi → outE.errCode = out5.errCode →
                      BwenDsSingleWitness pb cb wb' := fun hokT outE wb' htk64 hD hP hG hEr => by
                    obtain ⟨hPeq, hDeq, _, hErrOk, hgapF, hgapNN, _, _, hsubGap, hleTol⟩ :=
                      hFinOk hokT
                    let hdrOk : List (BitVec 64) :=
                      [1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount,
                        ps1.n, ps1.p]
                    refine ⟨pws, cws, hdrOk, P,
                      ⟨1#64, outE.D_lo, outE.P_hi, outE.gap_hi, outE.errCode, outE.screenedCount,
                        ps1.n, ps1.p⟩,
                      hpwsB, hDecP, hcwsB, by rw [hcwsEq, hn', hp', hValP.1, hValP.2.1],
                      hflEq ▸ hflags13, htk64.symm, rfl, rfl, hEr.trans hErrOk,
                      by rw [hn']; exact hValP.1, by rw [hp']; exact hValP.2.1, ?_⟩
                    rw [hD, hP, hG, hDeq, hPeq, hp', ← hValP.2.1, ← hbetaEq, ← htolEq]
                    have hUc0 := unifiedCertWitness_of_single hValP hbetaL htolF htolNN hdLoF hpHiF
                      hgapF hgapNN (hleTol htolF) hsubGap hdLoSub hpHiAdd
                      (hDualBd P0 hValP) (hPrimalBd P0 hValP)
                      (fun j hj => (hAllCols j hj).2.2) (hDualBlk P0 hValP)
                    exact unifiedCertWitness_congr hn' hp' hng' hX' hy' hC' hgp' hgk' hUc0
                  fsplit_wp
                    (ds_single_post_fin_wp hScreen hMeta hw2n' hs4L ha2L hCacheLs hscrGeP hscrBufEq
                    (fun h => ⟨hme52.2.2.2.2.2.1.trans (hpCache h).1,
                               hme52.2.2.2.2.2.2.1.trans (hpCache h).2.1,
                               hme52.2.2.2.2.2.2.2.1.trans (hpCache h).2.2⟩)
                    hOkWitness hRet0 hRejoin hQ hm9Flat)
              · tactic =>
                  exact ds_err_const_exit_wp hRet0 hRejoin hs4L ha2L hCacheLs hw2n' hm8Flat
            · tactic =>
                exact ds_err_out_exit_wp hRet0 hRejoin hs4L ha2L hCacheLs hw2n' hm8Flat
      · tactic =>
          exact ds_err_const_exit_wp hRet0 hRejoin hs4L ha2L hCacheLs hw2nL hm7Flat
    · tactic =>
        exact ds_err_out_exit_wp hRet0 hRejoin hs4L ha2L hCacheLs hw2nL hm7Flat

/-! ## 4. Group-Mode Dual Accumulation Loop WP Proof -/

private theorem ds_single_grp_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr : BitVec 64} {doScr : Bool} {pb cb wb : List UInt8}
    {certHdr betaWs thetaWs s4_0 a2_0 cacheVlo0 cacheVhi0 cacheCn0 w2nWs : List (BitVec 64)}
    {scrBs0 : List (BitVec 8)} {ps1 : BwenProbStruct} {pbuf : ProbBufs} {out1 : BwenDsOutStruct}
    {R Rtail' : Mem 64 → Prop} {J : Cont [f64, f64]} {m5 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hMeta : ValidatedMeta ps1 pbuf)
    (hCtx : DualCtxSound ps1.n.toNat thetaWs out1)
    (hbetaL : betaWs.length = ps1.p.toNat) (hw2nL : w2nWs.length = 2 * ps1.n.toNat)
    (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4)
    (hCacheLs0 : dsCacheLensOk doScr ps1.p.toNat cacheVlo0 cacheVhi0 cacheCn0)
    (hpS4_1 : out1.pS4 = workPtr + 336#64) (hpA2_1 : out1.pA2_4 = workPtr + 368#64)
    (hpScr_1 : out1.pScreenOut = 0#64)
    (hpCache1 : dsCachePtrsOk workPtr ps1.n ps1.p doScr out1)
    (hngNe : ps1.nGroups ≠ 0#64)
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin' : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs thetaWs
      scrBs0.length R Rtail')
    (hJafterDual : ∀ (omegaHi regHi : BitVec 64) (out2 : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' : List (BitVec 64)) (m6 : Mem 64),
        DsOutMetaEq out2 out1 → s4'.length = 4 → a2'.length = 4 →
        dsCacheLensOk doScr ps1.p.toNat vlo' vhi' cn' →
        (∀ j : Nat, j < ps1.p.toNat →
          ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
          ColBoxFeas pbuf j (betaWs.getD j 0#64)) →
        (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
          (ps1.nGroups = 0#64 ∧ BwenSliceCertified P betaWs thetaWs 0 ps1.p.toNat omegaHi regHi) ∨
          GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps1) omegaHi regHi) →
        dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
          (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out2 s4' a2' w2nWs vlo' vhi' cn' scrBs0
          Rtail' m6 →
        J (omegaHi, regHi, ()) m6)
    (hm5Flat : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
      (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out1 s4_0 a2_0 w2nWs cacheVlo0 cacheVhi0 cacheCn0 scrBs0
      Rtail' m5) :
    wp Γ Q X (dsSingleGrpLoopSub workPtr (workPtr + 64#64) (workPtr + 168#64)
      (certPtr + 16#64) (certPtr + 16#64 + ps1.p * 8#64) (J, ()) ps1.nGroups) m5 := by
  unfold dsSingleGrpLoopSub
  have hpM := hMeta.2.2.2.1
  have hngM : ps1.nGroups.toNat ≤ bwenMaxDim := Nat.le_trans hMeta.2.2.2.2.1 hpM
  have hngNeNat : ps1.nGroups.toNat ≠ 0 := fun h => hngNe (BitVec.eq_of_toNat_eq h)
  have hngN : ps1.nGroups.toNat = psEffNg ps1 := by
    unfold psEffNg; simp [beq_false_of_ne hngNeNat]
  refine wp_loop_inv (ts := [f64, f64, i64])
    (fun (omG, rgG, g, ()) mG =>
      g.toNat ≤ ps1.nGroups.toNat ∧
      f64IsFinite omG = true ∧ f64IsFinite rgG = true ∧
      (∀ gc : Nat, gc < g.toNat →
        ∀ j : Nat, psGrpStart ps1 pbuf gc ≤ j → j < psGrpEnd ps1 pbuf gc →
          ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
          ColBoxFeas pbuf j (betaWs.getD j 0#64)) ∧
      (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
        GroupSliceCertified P betaWs thetaWs 0 g.toNat omG rgG) ∧
      ∃ (outG : BwenDsOutStruct) (s4G a2G vloG vhiG cnG : List (BitVec 64)),
        DsOutMetaEq outG out1 ∧ s4G.length = 4 ∧ a2G.length = 4 ∧
        dsCacheLensOk doScr ps1.p.toNat vloG vhiG cnG ∧
        dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
          (dsErrHdr ps1.n ps1.p bwenErrBadBuf) outG s4G a2G w2nWs vloG vhiG cnG scrBs0
          Rtail' mG)
    (fun (_, _, g, ()) _ => ps1.nGroups.toNat - g.toNat)
    (fun Jg hJg => by
      sym => fsteps_nogrp; tactic =>
        have h0 : ((0 : BitVec 64)).toNat = 0 := rfl
        have hz0 : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
        exact ⟨by rw [h0]; exact Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero,
          fun _ h => absurd (h0 ▸ h) (Nat.not_lt_zero _),
          fun P _ => ⟨f64IsFinite_zero, f64IsFinite_zero,
            ⟨fun _ => 0, fun _ _ h2 => absurd (h0 ▸ h2) (Nat.not_lt_zero _), by
              rw [h0, rangeSum_empty, hz0]; decide⟩,
            ⟨fun _ => 0, fun _ _ h2 => absurd (h0 ▸ h2) (Nat.not_lt_zero _), by
              rw [h0, rangeSum_empty, hz0]; decide⟩⟩,
          out1, s4_0, a2_0, cacheVlo0, cacheVhi0, cacheCn0,
          dsOutMetaEq_refl out1, hs4L0, ha2L0, hCacheLs0, hm5Flat⟩)
    (fun Jg (omG, rgG, g, ()) mG hinvG ihG => ?_)
  rcases hinvG with ⟨hgLe, homF, hrgF, hColsG, hGrpCert,
    outG, s4G, a2G, vloG, vhiG, cnG, hmeG1, hs4G, ha2G, hCG, hmG⟩
  clear hm5Flat
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgLt : g.toNat < ps1.nGroups.toNat := by assumption
        have hCtxG : DualCtxSound ps1.n.toNat thetaWs outG := by
          have := hCtx; unfold DualCtxSound at this ⊢
          rwa [← hmeG1.1, ← hmeG1.2.1, ← hmeG1.2.2.1] at this
        have hmGAux := ds_flat_to_aux hpS4_1 hpA2_1 hpScr_1 hpCache1 hmeG1 hmG
        clear hmG
        refine head_wp_call
          (vs := (workPtr + 64#64, g, certPtr + 16#64,
            certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
          (hGrpEval (workPtr + 64#64, g, certPtr + 16#64, certPtr + 16#64 + ps1.p * 8#64, workPtr +
            168#64, ()) mG _ X
            ⟨ps1, pbuf, betaWs, thetaWs, outG, _, _, hmGAux, hMeta, hCtxG, hbetaL, hngN ▸ hgLt,
             hmeG1.2.2.2.2.2.2.2.2.1.trans hpScr_1, hs4G, ha2G,
             fun hne => ds_cache_lens_req hpCache1 hmeG1 hCG hne,
             fun okG outG2 abG2 mG2 hmeG2 hs4G2 ha2G2 hv1G2 hv2G2 hcnG2 _ hmG2 hokG => ?_⟩)
        have hmeG21 := dsOutMetaEq_trans hmeG2 hmeG1
        let useCache := doScr && (workPtr + dsCacheOff ps1.n != 0#64)
        let vloG2 := if useCache then abG2.vloWs else vloG
        let vhiG2 := if useCache then abG2.vhiWs else vhiG
        let cnG2 := if useCache then abG2.cnWs else cnG
        have hCG2 : dsCacheLensOk doScr ps1.p.toNat vloG2 vhiG2 cnG2 :=
          ds_cache_lens_upd hCG hv1G2 hv2G2 hcnG2
        have hmG2Flat := ds_aux_to_flat hpS4_1 hpA2_1 hpScr_1 hpCache1 hmeG21 hmG2
        clear hmGAux hmG2
        cases okG
        · exact wp_jnz_false_step
            (ds_err_out_exit_wp hRet0 hRejoin' hs4G2 ha2G2 hCG2 hw2nL hmG2Flat)
        obtain ⟨hColsStep, hGrpStep⟩ := hokG rfl
        have hg1 := bv64_add_one_toNat hgLt hngM
        obtain ⟨Rp, hmP⟩ := dsFlatMem_read_out_partials hmG2Flat
        have hG2Flat : Unit → _ := fun () => hmG2Flat
        clear hmG2Flat
        sym =>
          fsteps_nogrp
          fcall hAddHi; rename_i omN hOmN
          fsteps_nogrp
          fcall hAddHi; rename_i rgN hRgN
          ftactic =>
            clear hmP
            have hmG2Flat := hG2Flat ()
            refine wp_step_grp0 (fun mF => mF = mG2) (fun Jn hJn => ?_) (fun _ mF hmF => ?_)
            rotate_left
            · subst mF
              exact ds_err_const_exit_wp hRet0 hRejoin' hs4G2 ha2G2 hCG2 hw2nL hmG2Flat
            sym =>
              fsteps_nogrp
              all_goals ftactic => try exact rfl
              · tactic => rw [hg1]; exact sub_succ_lt hgLt
              · tactic =>
                  have homNF : f64IsFinite omN = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hrgNF : f64IsFinite rgN = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  refine ⟨by rw [hg1]; exact Nat.succ_le_of_lt hgLt, homNF, hrgNF,
                    fun gc hgc j hj1 hj2 => ?_, fun P hVal => ?_,
                    outG2, abG2.s4Ws, abG2.a2Ws, vloG2, vhiG2, cnG2,
                    hmeG21, hs4G2, ha2G2, hCG2, hmG2Flat⟩
                  · rw [hg1] at hgc
                    by_cases hlt : gc < g.toNat
                    · exact hColsG gc hlt j hj1 hj2
                    · obtain rfl : gc = g.toNat :=
                        Nat.le_antisymm (Nat.lt_succ_iff.mp hgc) (Nat.not_lt.mp hlt)
                      exact hColsStep j hj1 hj2
                  · obtain ⟨_, _, haddC⟩ := hOmN homNF
                    obtain ⟨_, _, haddR⟩ := hRgN hrgNF
                    obtain ⟨_, _, ⟨cP, hcbP, hscP⟩, ⟨sP, hsNB, hsR⟩⟩ := hGrpCert P hVal
                    have hEffEq := psEffNg_eq_of_val hVal
                    have hgP : g.toNat < P.effNg := (hngN.trans hEffEq) ▸ hgLt
                    obtain ⟨_, _, hcbG, sG, hsGnn, hsGsq, hbpG⟩ := hGrpStep P hVal hgP
                    let cN : Fin P.effNg → Rat := fun k =>
                      if k.val = g.toNat then f64ValRat outG2.partial_conj_hi else cP k
                    let sN : Fin P.effNg → Rat := fun k =>
                      if k.val = g.toNat then sG else sP k
                    refine ⟨homNF, hrgNF, ⟨cN, fun k hk1 hk2 => ?_, ?_⟩,
                      ⟨sN, fun k hk1 hk2 => ?_, ?_⟩⟩
                    · rw [hg1] at hk2; dsimp only [cN]
                      by_cases heq : k.val = g.toNat
                      · simp only [heq, ↓reduceIte]
                        have hfin : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k := Fin.ext heq.symm
                        rw [← hfin]; exact hcbG
                      · simp only [heq, ↓reduceIte]
                        exact hcbP k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) heq)
                    · rw [hg1]; dsimp only [cN]
                      rw [EntryWorkerReduce.rangeSum_update (p :=
                        P.effNg) (Nat.zero_le _) hgP cP _]
                      exact Rat.le_trans (Rat.add_le_add_right.mpr hscP) haddC
                    · rw [hg1] at hk2; dsimp only [sN]
                      by_cases heq : k.val = g.toNat
                      · simp only [heq, ↓reduceIte]
                        have hfin : (⟨g.toNat, hgP⟩ : Fin P.effNg) = k := Fin.ext heq.symm
                        rw [← hfin]; exact ⟨hsGnn, hsGsq⟩
                      · simp only [heq, ↓reduceIte]
                        exact hsNB k hk1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk2) heq)
                    · rw [hg1, rangeSum_step (p := P.effNg) (Nat.zero_le _) hgP]
                      have hcongr : rangeSum 0 g.toNat
                          (fun k =>
                            P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64)) (sN k)) =
                          rangeSum 0 g.toNat
                          (fun k =>
                            P.blockPen k (fun j => f64ValRat (betaWs.getD j.val 0#64)) (sP k)) :=
                        rangeSum_congr fun k _ hk2 => by dsimp only [sN]; simp [Nat.ne_of_lt hk2]
                      rw [hcongr]; dsimp only [sN]; simp only [↓reduceIte]
                      exact Rat.le_trans (rat_add_le_add hsR hbpG) haddR
    · tactic =>
        have hgGe : ps1.nGroups.toNat ≤ g.toNat := Nat.not_lt.mp (by assumption)
        have hgEq : g.toNat = ps1.nGroups.toNat := Nat.le_antisymm hgLe hgGe
        have hAllColsG : ∀ j : Nat, j < ps1.p.toNat →
            ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
            ColBoxFeas pbuf j (betaWs.getD j 0#64) := by
          intro j hj
          have hngPos : 0 < ps1.nGroups.toNat := Nat.pos_of_ne_zero hngNeNat
          have hG := hMeta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hngPos
          have hFind : ∀ k : Nat, k ≤ ps1.nGroups.toNat →
              j < (pbuf.gPtrWs.getD k 0#32).toNat →
              ∃ gc : Nat, gc < k ∧
                (pbuf.gPtrWs.getD gc 0#32).toNat ≤ j ∧
                j < (pbuf.gPtrWs.getD (gc + 1) 0#32).toNat := by
            intro k; induction k with
            | zero =>
              intro _ hlt; rw [hG.2.2.2.2.2.2.1] at hlt; exact absurd hlt (Nat.not_lt_zero _)
            | succ k ih =>
              intro hk hlt
              by_cases hltK : j < (pbuf.gPtrWs.getD k 0#32).toNat
              · obtain ⟨gc, h1, h2, h3⟩ := ih (Nat.le_of_succ_le hk) hltK
                exact ⟨gc, Nat.lt_succ_of_lt h1, h2, h3⟩
              · exact ⟨k, Nat.lt_succ_self k, Nat.not_lt.mp hltK, hlt⟩
          obtain ⟨gc, hgcLt, h1, h2⟩ := hFind ps1.nGroups.toNat (Nat.le_refl _)
            (by rw [hG.2.2.2.2.2.2.2.1]; exact hj)
          have hF0 : (ps1.nGroups.toNat == 0) = false := beq_false_of_ne hngNeNat
          exact hColsG gc (hgEq.symm ▸ hgcLt) j
            (by unfold psGrpStart; simp [hF0]; exact h1)
            (by unfold psGrpEnd; simp [hF0]; exact h2)
        exact hJafterDual omG rgG outG s4G a2G vloG vhiG cnG mG hmeG1 hs4G ha2G hCG
          hAllColsG (fun P hVal => Or.inr (by rw [← hngN, ← hgEq]; exact hGrpCert P hVal)) hmG

/-! ## 5. Single-Call Core Entrypoint WP Proof -/

public theorem ds_single_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr tolBits flags scrBuf : BitVec 64} {doScr : Bool}
    {pb cb wb : List UInt8}
    {pws cws certHdr betaWs thetaWs s4_0 a2_0 cacheVlo0 cacheVhi0 cacheCn0 w2nWs tailRem :
      List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {ps1 : BwenProbStruct} {pbuf : ProbBufs} {outA : BwenDsOutStruct}
    {R Rtail : Mem 64 → Prop} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSetup : Γ.Has "bwen_ds_setup_dual_ctx" bwenDsSetupDualCtxSpec)
    (hBwenSlice : Γ.Has "bwen_ds_bwen_slice_eval" bwenDsBwenSliceEvalSpec)
    (hGrpEval : Γ.Has "bwen_ds_group_eval" bwenDsGroupEvalSpec)
    (hDualFit : Γ.Has "bwen_ds_dual_fit_lo" bwenDsDualFitLoSpec)
    (hPrimalFit : Γ.Has "bwen_ds_primal_fit_hi" bwenDsPrimalFitHiSpec)
    (hFinalize : Γ.Has "bwen_ds_finalize_gap" bwenDsFinalizeGapSpec)
    (hScreen : Γ.Has "bwen_ds_screen_cached" bwenDsScreenCachedSpec)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hLay : ParsedProbLayout probPtr pws ps1 pbuf) (hMeta : ValidatedMeta ps1 pbuf)
    (htolEq : tolBits = cws.getD 0 0#64) (hflEq : flags = cws.getD 1 0#64)
    (_hdoScrEq : doScr = ((flags &&& 2#64) != 0#64))
    (htolF : f64IsFinite tolBits = true) (htolNN : 0 ≤ f64ValRat tolBits)
    (hflags13 : flags = 1#64 ∨ flags = 3#64) (hcwsEq : cws.length = 2 + ps1.p.toNat + ps1.n.toNat)
    (hbetaEq : betaWs = (cws.drop 2).take ps1.p.toNat)
    (hbetaL : betaWs.length = ps1.p.toNat) (hthetaL : thetaWs.length = ps1.n.toNat)
    (hw2nL : w2nWs.length = 2 * ps1.n.toNat) (hs4L0 : s4_0.length = 4) (ha2L0 : a2_0.length = 4)
    (hvloL0 : doScr = true → cacheVlo0.length = ps1.p.toNat)
    (hvhiL0 : doScr = true → cacheVhi0.length = ps1.p.toNat)
    (hcnL0 : doScr = true → cacheCn0.length = ps1.p.toNat)
    (hscrGeP : doScr = true → ps1.p.toNat ≤ scrBs0.length)
    (hscrBufEq : doScr = true →
      scrBuf = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64)
    (hpS4A : outA.pS4 = workPtr + 336#64) (hpA2A : outA.pA2_4 = workPtr + 368#64)
    (hpScrA : outA.pScreenOut = 0#64)
    (hpCacheA : (doScr = true →
      outA.pCacheVlo = workPtr + (400#64 + 2#64 * ps1.n * 8#64) ∧
      outA.pCacheVhi = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64 ∧
      outA.pCacheCn = workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) ∧
      (doScr = false → outA.pCacheVlo = 0#64))
    (hRet0 : ∀ (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' → Q (0#64, ()) m')
    (hRejoin : ∀ (hdr : List (BitVec 64)) (out' : BwenDsOutStruct)
        (s4' a2' vlo' vhi' cn' w2n' : List (BitVec 64)) (scr' : List (BitVec 8)) (m' : Mem 64),
        hdr.length = 8 → s4'.length = 4 → a2'.length = 4 →
        (doScr = true → vlo'.length = ps1.p.toNat ∧ vhi'.length = ps1.p.toNat ∧
          cn'.length = ps1.p.toNat) → w2n'.length = 2 * ps1.n.toNat → scr'.length = scrBs0.length →
        (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
          array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
          array64 workPtr hdr ⋆ BwenDsOutMem (workPtr + 168#64) out' ⋆
          array64 (workPtr + 336#64) s4' ⋆ array64 (workPtr + 368#64) a2' ⋆
          array64 (workPtr + 400#64) w2n' ⋆
          (if doScr then
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) vlo' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) vhi' ⋆
            array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cn' ⋆
            array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scr'
           else emp) ⋆
          array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
            (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
          Rtail) m' →
        ∃ wb' : List UInt8, wb'.length = wb.length ∧ wb'.take 64 = bytes64 hdr ∧
          (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
        (rc = 0#64 ∨ rc = 1#64) → (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
        (rc = 1#64 → BwenDsSingleWitness pb cb wb') → Q (rc, ()) m')
    (hm4A : (ProbMem (workPtr + 64#64) ps1 pbuf ⋆ array64 certPtr certHdr ⋆
        array64 (certPtr + 16#64) betaWs ⋆ array64 (certPtr + 16#64 + ps1.p * 8#64) thetaWs ⋆
        array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, ps1.n,
          ps1.p] ⋆ BwenDsOutMem (workPtr + 168#64) outA ⋆
        array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
        array64 (workPtr + 400#64) w2nWs ⋆
        (if doScr then
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64)) cacheVlo0 ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + ps1.p * 8#64) cacheVhi0 ⋆
          array64 (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 2#64 * ps1.p * 8#64) cacheCn0 ⋆
          array (t := i8) (workPtr + (400#64 + 2#64 * ps1.n * 8#64) + 3#64 * ps1.p * 8#64) scrBs0
         else emp) ⋆
        array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
          (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆
        Rtail) m4) :
    wp Γ Q X (dsSingleCoreSub certPtr workPtr (workPtr + 64#64) (workPtr + 168#64) ps1.p tolBits
      doScr (workPtr + 400#64) scrBuf) m4 := by
  unfold dsSingleCoreSub
  have hCacheLs0 : dsCacheLensOk doScr ps1.p.toNat cacheVlo0 cacheVhi0 cacheCn0 :=
    fun h => ⟨hvloL0 h, hvhiL0 h, hcnL0 h⟩
  let Rtail' : Mem 64 → Prop :=
    array64 (workPtr + 400#64 + BitVec.ofNat 64 (8 * (2 * ps1.n.toNat +
      (if doScr then 3 * ps1.p.toNat + bwenAlign8 ps1.p.toNat / 8 else 0)))) tailRem ⋆ Rtail
  let Rset : Mem 64 → Prop :=
    array64 certPtr certHdr ⋆ array64 (certPtr + 16#64) betaWs ⋆
    array64 workPtr (dsErrHdr ps1.n ps1.p bwenErrBadBuf) ⋆
    array64 (workPtr + 336#64) s4_0 ⋆ array64 (workPtr + 368#64) a2_0 ⋆
    array64 (workPtr + 400#64) w2nWs ⋆
    dsScrMem workPtr ps1.n ps1.p doScr cacheVlo0 cacheVhi0 cacheCn0 scrBs0 ⋆ Rtail'
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
        (hSetup (workPtr + 64#64, certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ()) m4 _ X
          ⟨ps1, pbuf, thetaWs, outA, Rset,
           by dsimp only [Rset, Rtail']; unfold dsErrHdr dsScrMem; exact fperm% hm4A,
           hMeta, hthetaL, fun okS out1 m5 hpS4 hpA2 hpCV1 hpCV2 hpCN hpScr _ hm5 hokS => ?_⟩)
      have hm5T : dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
          (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out1 s4_0 a2_0 w2nWs cacheVlo0 cacheVhi0 cacheCn0
          scrBs0 Rtail' m5 := by
        unfold dsFlatMem; exact fperm% hm5
      clear hm4A hm5
      have hRejoin' : dsRejoinOk probPtr certPtr workPtr doScr pb cb wb ps1 pbuf certHdr betaWs
          thetaWs scrBs0.length R Rtail' :=
        fun hdr out' s4' a2' vlo' vhi' cn' w2n' scr' m' h1 h2 h3 h4 h5 h6 hm' =>
          hRejoin hdr out' s4' a2' vlo' vhi' cn' w2n' scr' m' h1 h2 h3 h4 h5 h6
            (by unfold dsFlatMem dsScrMem at hm'; exact fperm% hm')
      cases okS
      · exact wp_jnz_false_step (ds_err_out_exit_wp hRet0 hRejoin' hs4L0 ha2L0 hCacheLs0 hw2nL hm5T)
      have hCtx := hokS rfl
      have hpS4_1 : out1.pS4 = workPtr + 336#64 := hpS4.trans hpS4A
      have hpA2_1 : out1.pA2_4 = workPtr + 368#64 := hpA2.trans hpA2A
      have hpScr_1 : out1.pScreenOut = 0#64 := hpScr.trans hpScrA
      have hpCache1 : dsCachePtrsOk workPtr ps1.n ps1.p doScr out1 :=
        ⟨fun h =>
          ⟨hpCV1.trans (hpCacheA.1 h).1, hpCV2.trans (hpCacheA.1 h).2.1,
            hpCN.trans (hpCacheA.1 h).2.2⟩,
         fun h => hpCV1.trans (hpCacheA.2 h)⟩
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJafterDual : ∀ (omegaHi regHi : BitVec 64) (out2 : BwenDsOutStruct)
              (s4' a2' vlo' vhi' cn' : List (BitVec 64)) (m6 : Mem 64),
              DsOutMetaEq out2 out1 → s4'.length = 4 → a2'.length = 4 →
              dsCacheLensOk doScr ps1.p.toNat vlo' vhi' cn' →
              (∀ j : Nat, j < ps1.p.toNat →
                ValidatedColMeta pbuf j ∧ ValidatedColX pbuf ps1.n.toNat j ∧
                ColBoxFeas pbuf j (betaWs.getD j 0#64)) →
              (∀ (P : UnifiedProb), ValidatedProb ps1 pbuf P →
                (ps1.nGroups = 0#64 ∧
                  BwenSliceCertified P betaWs thetaWs 0 ps1.p.toNat omegaHi regHi) ∨
                GroupSliceCertified P betaWs thetaWs 0 (psEffNg ps1) omegaHi regHi) →
              dsFlatMem certPtr workPtr doScr ps1 pbuf certHdr betaWs thetaWs
                (dsErrHdr ps1.n ps1.p bwenErrBadBuf) out2 s4' a2' w2nWs vlo' vhi' cn' scrBs0
                Rtail' m6 →
              J (omegaHi, regHi, ()) m6 := by
            intro omegaHi regHi out2 s4' a2' vlo' vhi' cn' m6 hme2 hs4' ha2' hC' hAllCols hDualBlk
              hm6
            apply hJ (omegaHi, regHi, ()) m6
            fsplit_wp (ds_single_after_dual_wp hAddHi hSubLo hDualFit hPrimalFit hFinalize hScreen
              hpwsB hcwsB hLay hMeta htolEq hflEq htolF htolNN hflags13 hcwsEq hbetaEq
              hbetaL hthetaL hw2nL hs4' ha2' hC' hscrGeP hscrBufEq
              (fun h =>
                ⟨hme2.2.2.2.2.2.1.trans (hpCache1.1 h).1,
                  hme2.2.2.2.2.2.2.1.trans (hpCache1.1 h).2.1,
                  hme2.2.2.2.2.2.2.2.1.trans (hpCache1.1 h).2.2⟩)
              hAllCols hDualBlk hRet0 hRejoin' hQ hm6)
          clear hJ
          obtain ⟨Rp, hmP⟩ := dsFlatMem_read_prob hm5T
          have h5Flat : Unit → _ := fun () => hm5T
          clear hm5T
          unfold ProbMem BwenProbMem BwenProbStruct.toWords at hmP
          sym =>
            fsteps_nogrp
            · ftactic =>
                clear hmP
                have hm5Flat := h5Flat ()
                have hng0 : ps1.nGroups = 0#64 := by assumption
                have hm5Aux :=
                  ds_flat_to_aux hpS4_1 hpA2_1 hpScr_1 hpCache1 (dsOutMetaEq_refl out1) hm5Flat
                clear hm5Flat
                refine head_wp_call
                  (vs := (workPtr + 64#64, 0#64, ps1.p, certPtr + 16#64,
                    certPtr + 16#64 + ps1.p * 8#64, workPtr + 168#64, ())) rfl
                  (hBwenSlice (workPtr + 64#64, 0#64, ps1.p, certPtr + 16#64, certPtr + 16#64 +
                    ps1.p * 8#64, workPtr + 168#64, ()) m5 _ X
                    ⟨ps1, pbuf, betaWs, thetaWs, out1, _, _, hm5Aux,
                     hMeta, hCtx, hbetaL, Nat.zero_le _, Nat.le_refl _, hs4L0, ha2L0,
                     fun hne => ds_cache_lens_req hpCache1 (dsOutMetaEq_refl out1) hCacheLs0 hne,
                     fun hne => absurd hpScr_1 hne,
                     fun okB out2 ab2 m6 hme2 hs42 ha22 hv12 hv22 hcn2 _ hm6 hokB => ?_⟩)
                let useCache := doScr && (workPtr + dsCacheOff ps1.n != 0#64)
                let vlo2 := if useCache then ab2.vloWs else cacheVlo0
                let vhi2 := if useCache then ab2.vhiWs else cacheVhi0
                let cn2 := if useCache then ab2.cnWs else cacheCn0
                have hC2 : dsCacheLensOk doScr ps1.p.toNat vlo2 vhi2 cn2 :=
                  ds_cache_lens_upd hCacheLs0 hv12 hv22 hcn2
                have hm6Flat := ds_aux_to_flat hpS4_1 hpA2_1 hpScr_1 hpCache1 hme2 hm6
                clear hm5Aux hm6
                cases okB
                · exact wp_jnz_false_step
                    (ds_err_out_exit_wp hRet0 hRejoin' hs42 ha22 hC2 hw2nL hm6Flat)
                obtain ⟨_, _, hColsB, hSliceB⟩ := hokB rfl
                obtain ⟨Rp6, hmP6⟩ := dsFlatMem_read_out_partials hm6Flat
                have h6Flat : Unit → _ := fun () => hm6Flat
                clear hm6Flat
                sym => fsteps_nogrp; tactic =>
                  exact hJafterDual out2.partial_conj_hi out2.partial_reg_hi out2 ab2.s4Ws ab2.a2Ws
                    vlo2 vhi2 cn2 m6
                    hme2 hs42 ha22 hC2 (fun j hj => hColsB j (Nat.zero_le _) hj)
                    (fun P hVal => Or.inl ⟨hng0, hSliceB P hVal⟩) (h6Flat ())
            · ftactic =>
                clear hmP
                have hm5Flat := h5Flat ()
                have hngNe : ps1.nGroups ≠ 0#64 := by assumption
                fsplit_wp (ds_single_grp_loop_wp hAddHi hGrpEval hMeta hCtx hbetaL hw2nL
                  hs4L0 ha2L0 hCacheLs0 hpS4_1 hpA2_1 hpScr_1 hpCache1 hngNe
                  hRet0 hRejoin' hJafterDual hm5Flat)

end LeanQbe.T.Examples.NumOpt.Proofs.DualShard.EntrySingleCore
