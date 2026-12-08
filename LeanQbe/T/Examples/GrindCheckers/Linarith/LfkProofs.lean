/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsBn
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.Linarith.LfkProofs`: Top-Level WP Proofs & `lfkModule_ok` for `LFK1`

Proves:
- `lfk_accum_bn_wp` (directly calling `bn_zero`, `bn_trim`, `lfk_accum_hyp_bn`, `lfk_check_eq_bn`)
- `lfk_check_words_wp` (`i128` fast path + automatic `LcnfC0BigNum` fallback + direct multi-limb)
- `lfk_check_bytes_wp` (canonical 3-buffer byte-level contract)
- `lfkModule_ok : ModuleOk lfkEnv lfkModule` (`<= std3`, zero `sorry`, zero externs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.GrindCheckers

/-! ## 1. Bit-Packing, Arithmetic & Workspace Helpers -/

private theorem bv_add_toNat_lt {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv_add2_toNat {x : BitVec 64} (h : 2 + x.toNat < 2 ^ 64) :
    (2 + x).toNat = 2 + x.toNat := by
  rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem bv_add_imm2_toNat {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2#64).toNat = x.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem bv_sub_toNat_le {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]

private theorem bv_mul2_toNat_lt {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    ((2 : BitVec 64) * x).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]

private theorem meta_pack_lo (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat % 2 ^ 32 = nVarsBv.toNat := by
  have heq : (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))) &&& (4294967295 : BitVec 64) =
      nVarsBv := by
    c0_bv_pack
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

private theorem meta_pack_hi (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) (hcap : accCapBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat / 2 ^ 32 = accCapBv.toNat := by
  have heq : (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))) >>> (32 : BitVec 64) = accCapBv := by
    c0_bv_pack
  have h1 := congrArg BitVec.toNat heq
  change ((nVarsBv ||| (accCapBv <<< (32 : BitVec 64))) >>> 32).toNat = accCapBv.toNat at h1
  rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1

private theorem wdesc_pack_neg (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))) &&& 1#64 = wneg := by
  c0_bv_pack

private theorem wdesc_pack_limbs (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) (hwl : wlimbs.toNat < 2 ^ 63) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))).toNat / 2 = wlimbs.toNat := by
  have heq : (wneg ||| (wlimbs <<< (1 : BitVec 64))) >>> (1 : BitVec 64) = wlimbs := by
    c0_bv_pack
  have h1 := congrArg BitVec.toNat heq
  change ((wneg ||| (wlimbs <<< (1 : BitVec 64))) >>> 1).toNat = wlimbs.toNat at h1
  rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1

/-- Algebraic step updating the loop invariants for `lfk_accum_bn`. -/
private theorem lfk_bn_inv_step
    {pws posWs' negWs' plenWs' nlenWs' pos1 neg1 pl1 nl1 wSlice : List (BitVec 64)}
    {hs : List LinHyp} {ws : List Int} {nVars accCap pIdx nt wlimbs : Nat}
    {kindBv wneg hasStrict hasStrict' : BitVec 64} {k : HypKind}
    (hhsl : hs.length = ws.length)
    (hkind_nat : kindBv.toNat = (pws.getD pIdx 0#64).toNat % 256)
    (hklt : k = .lt ↔ (pws.getD pIdx 0#64).toNat % 256 = 1)
    (hkeq : k = .eq ↔ (pws.getD pIdx 0#64).toNat % 256 = 2)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVars,
      (plenWs'.getD v 0#64).toNat ≤ accCap ∧ (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
      accValBn posWs' negWs' plenWs' nlenWs' v accCap = weightedCoeff hs ws v)
    (hnn_cur : kindBv ≠ 2#64 → wneg = 0#64)
    (hst'1 : hasStrict' = 1#64 → hasStrict = 1#64 ∨
      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs)))
    (hv_cur : ∀ t ∈ decodeTerms pws (pIdx + 1) nt, t.var < nVars)
    (ha_cur : ∀ v < nVars,
      (pl1.getD v 0#64).toNat ≤ accCap ∧ (nl1.getD v 0#64).toNat ≤ accCap ∧
      accValBn pos1 neg1 pl1 nl1 v accCap =
        accValBn posWs' negWs' plenWs' nlenWs' v accCap +
          signedMag (limbsVal (wSlice.take wlimbs)) wneg *
            termsCoeff (decodeTerms pws (pIdx + 1) nt) v) :
    let newHyp : LinHyp := ⟨k, decodeTerms pws (pIdx + 1) nt⟩
    let wInt := signedMag (limbsVal (wSlice.take wlimbs)) wneg
    (∀ hyp ∈ hs ++ [newHyp], ∀ t ∈ hyp.terms, t.var < nVars) ∧
    (∀ i (hi : i < (hs ++ [newHyp]).length),
      ((hs ++ [newHyp])[i]'hi).kind ≠ .eq → 0 ≤ (ws ++ [wInt]).getD i 0) ∧
    (hasStrict' = 1#64 → ∃ i, ∃ (hi : i < (hs ++ [newHyp]).length),
      ((hs ++ [newHyp])[i]'hi).kind = .lt ∧ 0 < (ws ++ [wInt]).getD i 0) ∧
    (∀ v < nVars,
      (pl1.getD v 0#64).toNat ≤ accCap ∧ (nl1.getD v 0#64).toNat ≤ accCap ∧
      accValBn pos1 neg1 pl1 nl1 v accCap = weightedCoeff (hs ++ [newHyp]) (ws ++ [wInt]) v) := by
  intro newHyp wInt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hyp hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hvars hyp h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hv_cur
  · intro i hi hne_eq
    by_cases hi_lt : i < hs.length
    · rw [List.getElem_append_left hi_lt] at hne_eq
      rw [show (ws ++ [wInt]).getD i 0 = ws.getD i 0 by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show i < ws.length by omega)]]
      exact hnn i hi_lt hne_eq
    · have hi_eq : i = hs.length := by simp at hi; omega
      subst hi_eq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hne_eq
      rw [show (ws ++ [wInt]).getD hs.length 0 = wInt by
        simp [List.getD_eq_getElem?_getD, hhsl]]
      have hkb_ne2 : kindBv ≠ 2#64 := by
        intro h2; apply hne_eq; apply hkeq.mpr; rw [← hkind_nat, h2]; rfl
      dsimp only [wInt]; rw [hnn_cur hkb_ne2]; simp [signedMag]
  · intro hs1
    rcases hst'1 hs1 with hprev | ⟨hk1, hmag_pos⟩
    · obtain ⟨i, hi, hk_lt, hw_pos⟩ := hst1 hprev
      refine ⟨i, by simp; omega, ?_, ?_⟩
      · rw [List.getElem_append_left hi]; exact hk_lt
      · simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show i < ws.length by omega)]
        exact hw_pos
    · refine ⟨hs.length, by simp, ?_, ?_⟩
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        exact hklt.mpr (by rw [← hkind_nat, hk1]; rfl)
      · simp only [List.getD_eq_getElem?_getD, hhsl,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        dsimp only [wInt]; rw [hnn_cur (by rw [hk1]; decide)]; simp [signedMag]; exact hmag_pos
  · intro v hv
    obtain ⟨hpv, hnv, hav⟩ := ha_cur v hv
    refine ⟨hpv, hnv, ?_⟩
    rw [hav, (hacc v hv).2.2, weightedCoeff_append hs [newHyp] ws [wInt] hhsl v]
    dsimp only [newHyp, wInt]
    simp only [weightedCoeff, Int.add_zero]

/-- Compact memory predicate for the 9-slice `lfk_accum_bn` workspace. -/
private def LfkBnMem (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop) (nVars accCap : Nat)
    (posWs negWs plenWs nlenWs coeffWs w1Ws prodWs sumWs : List (BitVec 64)) : Mem 64 → Prop :=
  let nvCap := nVars * accCap
  array64 probPtr pws ⋆ array64 certPtr cws ⋆
  array64 workPtr posWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w1Ws ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sumWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) tail0 ⋆ R

/-- Length constraints for the 8 mutable slices of `LfkBnMem`. -/
private def LfkBnLens (nVars accCap : Nat)
    (posWs negWs plenWs nlenWs coeffWs w1Ws prodWs sumWs : List (BitVec 64)) : Prop :=
  posWs.length = nVars * accCap ∧ negWs.length = nVars * accCap ∧
  plenWs.length = nVars ∧ nlenWs.length = nVars ∧
  coeffWs.length = 1 ∧ w1Ws.length = 1 ∧
  prodWs.length = accCap ∧ sumWs.length = accCap

/-- Re-assemble the 9-piece `lfk_accum_bn` workspace into `array64 workPtr wws'`. -/
private theorem lfk_bn_rework {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap wlen : Nat}
    (hfit : wlen < 2 ^ 58)
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wlen)
    (hl : LfkBnLens nVars accCap s0 s1 s2 s3 s4 s5 s6 s7)
    (htl : tail0.length = wlen - (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap))
    (hm' : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 m') :
    ∃ wws' : List (BitVec 64), wws'.length = wlen ∧
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' := by
  rcases hl with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  refine ⟨s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ tail0,
    by simp [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, htl]; omega, ?_⟩
  have hu := unsplit_bn_work workPtr s0 s1 s2 s3 s4 s5 s6 s7 tail0 nVars accCap
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 (by omega)
  dsimp only [LfkBnMem] at hm'
  dsimp only at hu
  have hgrp :
      ((array64 workPtr s0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          s7 ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0) ⋆
       (array64 probPtr pws ⋆ array64 certPtr cws ⋆ R)) m' := by framecalc using hm'
  rw [hu] at hgrp; framecalc using hgrp

private theorem plen_nlen_join (workPtr : BitVec 64) (nvCap nVars : Nat)
    (a b : List (BitVec 64)) (ha : a.length = nVars) (hb : b.length = nVars)
    (hfit : 2 * nVars < 2 ^ 58) :
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) a ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) b) =
    array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (a ++ b) := by
  have hsp := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (a ++ b) nVars
    (by simp [ha, hb]) (by simp [ha, hb]; omega)
  have htk : (a ++ b).take nVars = a := by rw [← ha, List.take_left]
  have hdr : (a ++ b).drop nVars = b := by rw [← ha, List.drop_left]
  have haddr : workPtr + BitVec.ofNat 64 (8 * (2 * nvCap)) + BitVec.ofNat 64 (8 * nVars) =
      workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]
  rw [htk, hdr, haddr] at hsp; exact hsp.symm

private theorem plen_nlen_zero_split (workPtr : BitVec 64) (nvCap nVars : Nat)
    (hfit : 2 * nVars < 2 ^ 58) :
    array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (List.replicate (2 * nVars) 0#64) =
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (List.replicate nVars 0#64) ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)))
       (List.replicate nVars 0#64)) := by
  have hrep : List.replicate (2 * nVars) (0#64 : BitVec 64) =
      List.replicate nVars 0#64 ++ List.replicate nVars 0#64 := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hlt : i < nVars
    · rw [List.getElem_append_left (by simp; exact hlt)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp
  rw [hrep]
  exact (plen_nlen_join workPtr nvCap nVars _ _ List.length_replicate List.length_replicate
    (by omega)).symm

/-- Re-insert a sliced chunk of `cert` back into `LfkBnMem`. -/
private theorem lfk_bn_cert_unslice {probPtr certPtr workPtr : BitVec 64}
    {pws cws w1Ws tail0 pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap ci wl : Nat}
    (hfit : ci + wl ≤ cws.length) (hcfit : cws.length < 2 ^ 58)
    (hm' :
      (array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
       array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       array64 probPtr pws ⋆
       (array64 certPtr (cws.take ci) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl)) ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m') :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos1 neg1 pl1 nl1 cf1 w1Ws pr1 sm1 m' := by
  have hcsl := array64_slice certPtr cws ci wl hfit (by omega)
  dsimp only [LfkBnMem]
  have hgrp :
      ((array64 certPtr (cws.take ci) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl))) ⋆
       (array64 probPtr pws ⋆ array64 workPtr pos1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          sm1 ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m' := by framecalc using hm'
  rw [← hcsl] at hgrp; framecalc using hgrp

/-- Re-insert a sliced chunk of `prob` back after `lfk_accum_hyp_bn`. -/
private theorem lfk_bn_prob_unslice {probPtr wptr workPtr : BitVec 64}
    {pws wSlice pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {m1 : Mem 64} {nVars accCap pi len : Nat}
    (hfit : pi + len ≤ pws.length) (hpfit : pws.length < 2 ^ 58)
    (hm1_sl :
      (array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
       array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       (array64 probPtr (pws.take pi) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len)) ⋆ RF)) m1) :
    (array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) sm1 ⋆
     array64 probPtr pws ⋆ RF) m1 := by
  have hpsl := array64_slice probPtr pws pi len hfit (by omega)
  have hgrp :
      ((array64 probPtr (pws.take pi) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len))) ⋆
       (array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          sm1 ⋆
        RF)) m1 := by framecalc using hm1_sl
  rw [← hpsl] at hgrp; framecalc using hgrp

private theorem lfk_bn_load_prob {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat} {idx : BitVec 64}
    (hlt : idx.toNat < pws.length)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    loadVal ml i64 (probPtr + idx * 8) = some (pws[idx.toNat]'hlt) := by
  rw [addr_mul8 probPtr idx idx.toNat rfl]
  dsimp only [LfkBnMem] at hm
  exact loadVal_array64 hlt (by framecalc using hm)

private theorem lfk_bn_load_cert {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat} {idx : BitVec 64}
    (hlt : idx.toNat < cws.length)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    loadVal ml i64 (certPtr + idx * 8) = some (cws[idx.toNat]'hlt) := by
  rw [addr_mul8 certPtr idx idx.toNat rfl]
  dsimp only [LfkBnMem] at hm
  exact loadVal_array64 hlt (by framecalc using hm)

private theorem lfk_bn_store_w1 {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat} (wmag : BitVec 64)
    (hs5 : s5.length = 1)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))
    let m1 := storeMem ml i64 (w1Ptr + BitVec.ofNat 64 (8 * 0)) wmag
    let w1Ws1 := s5.set 0 wmag
    storeOk ml i64 (w1Ptr + BitVec.ofNat 64 (8 * 0)) ∧
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 w1Ws1 s6 s7 m1 ∧
    (array64 w1Ptr w1Ws1 ⋆
     array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 probPtr pws ⋆
     (array64 certPtr cws ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) m1 := by
  dsimp only [LfkBnMem] at hm ⊢
  have hm_w1 :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
       (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr s0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          s7 ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) ml := by framecalc using hm
  obtain ⟨hok, hst⟩ := store_array64 wmag (i := 0) (by omega) hm_w1
  exact ⟨hok, by framecalc using hst, by framecalc using hst⟩

private theorem lfk_bn_re_w1 {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 w1Ws1 pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap : Nat}
    (hm' :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws1 ⋆
       array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       array64 probPtr pws ⋆
       (array64 certPtr cws ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m') :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m' := by
  dsimp only [LfkBnMem]; framecalc using hm'

private theorem lfk_bn_cert_slice {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap ci wl : Nat}
    (hfit : ci + wl ≤ cws.length) (hcfit : cws.length < 2 ^ 58)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
     array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 probPtr pws ⋆
     (array64 certPtr (cws.take ci) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl)) ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) ml := by
  dsimp only [LfkBnMem] at hm
  rw [array64_slice certPtr cws ci wl hfit (by omega)] at hm
  framecalc using hm

private theorem lfk_bn_prob_slice {probPtr wptr workPtr : BitVec 64}
    {pws wSlice s0 s1 s2 s3 s4 s6 s7 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {mw : Mem 64} {nVars accCap pi len : Nat}
    (hfit : pi + len ≤ pws.length) (hpfit : pws.length < 2 ^ 58)
    (hm :
      (array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         s7 ⋆
       array64 probPtr pws ⋆ RF) mw) :
    (array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
     array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     (array64 probPtr (pws.take pi) ⋆
      array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len)) ⋆ RF)) mw := by
  rw [array64_slice probPtr pws pi len hfit (by omega)] at hm
  framecalc using hm

private theorem lfk_bn_eq_mem {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat}
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     (array64 probPtr pws ⋆ array64 certPtr cws ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) ml := by
  dsimp only [LfkBnMem] at hm; framecalc using hm

private theorem lfk_bn_trim_mem {probPtr wptr workPtr : BitVec 64}
    {pws wSlice s0 s1 s2 s3 s4 s6 s7 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {mw : Mem 64} {nVars accCap : Nat}
    (hm :
      (array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         s7 ⋆
       array64 probPtr pws ⋆ RF) mw) :
    (array64 wptr wSlice ⋆
     (array64 workPtr s0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
      array64 probPtr pws ⋆ RF)) mw := by framecalc using hm

private theorem lfk_bn_zero_mem {probPtr certPtr workPtr : BitVec 64}
    {pws cws wws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {nVars accCap : Nat}
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wws.length)
    (hwfit : wws.length < 2 ^ 58)
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem) :
    let nvCap := nVars * accCap
    let pos0 := wws.take nvCap
    let neg0 := (wws.drop nvCap).take nvCap
    let plen0 := (wws.drop (2 * nvCap)).take nVars
    let nlen0 := (wws.drop (2 * nvCap + nVars)).take nVars
    let coeff0 := (wws.drop (2 * nvCap + 2 * nVars)).take 1
    let w10 := (wws.drop (2 * nvCap + 2 * nVars + 1)).take 1
    let prod0 := (wws.drop (2 * nvCap + 2 * nVars + 2)).take accCap
    let sum0 := (wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap
    let tail0 := wws.drop (2 * nvCap + 2 * nVars + 2 + 2 * accCap)
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (plen0 ++ nlen0) ⋆
     (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeff0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w10 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prod0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sum0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) mem := by
  intro nvCap pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0 tail0
  have hwsp := split_bn_work workPtr wws nVars accCap hneed (by omega)
  rw [hwsp] at hm
  have hgrp : ((array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plen0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlen0) ⋆
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeff0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w10 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prod0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sum0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap)))
         tail0 ⋆ R)) mem := by framecalc using hm
  rw [plen_nlen_join workPtr nvCap nVars plen0 nlen0 (by simp [plen0]; omega)
    (by simp [nlen0]; omega) (by omega)] at hgrp
  exact hgrp

private theorem lfk_bn_zero_post {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 pos0 neg0 coeff0 w10 prod0 sum0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {nVars accCap : Nat}
    (hfit : 2 * nVars < 2 ^ 58)
    (hm0 :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap))))
        (List.replicate (2 * nVars) 0#64) ⋆
       (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) coeff0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w10 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) prod0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          sum0 ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m0) :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos0 neg0 (List.replicate nVars 0#64) (List.replicate nVars 0#64)
      coeff0 w10 prod0 sum0 m0 := by
  rw [plen_nlen_zero_split workPtr (nVars * accCap) nVars hfit] at hm0
  dsimp only [LfkBnMem]; framecalc using hm0

private theorem lfk_bn_need_le {wlenW nVarsBv accCapBv : BitVec 64} {wwsLen : Nat}
    (hwl : wlenW.toNat = wwsLen) (hnv : nVarsBv.toNat ≤ 0x100000) (hcap : accCapBv.toNat ≤ 1026)
    (hneed_ok : BitVec.ult wlenW ((2 : BitVec 64) * (nVarsBv * accCapBv) +
      (2 : BitVec 64) * nVarsBv + 2 + (2 : BitVec 64) * accCapBv) = false) :
    let nvCap := nVarsBv.toNat * accCapBv.toNat
    (nVarsBv * accCapBv).toNat = nvCap ∧
    ((2 : BitVec 64) * (nVarsBv * accCapBv)).toNat = 2 * nvCap ∧
    ((2 : BitVec 64) * nVarsBv).toNat = 2 * nVarsBv.toNat ∧
    2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat ≤ wwsLen := by
  intro nvCap
  have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnv hcap
  have hnvCap_bv : (nVarsBv * accCapBv).toNat = nvCap := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have h2nvCap_bv : ((2 : BitVec 64) * (nVarsBv * accCapBv)).toNat = 2 * nvCap := by
    rw [BitVec.toNat_mul, hnvCap_bv, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h2nv_eq : ((2 : BitVec 64) * nVarsBv).toNat = 2 * nVarsBv.toNat :=
    bv_mul2_toNat_lt (by omega)
  have h1 : ¬ wlenW.toNat < ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv +
      2 + (2 : BitVec 64) * accCapBv).toNat := by simpa [BitVec.ult] using hneed_ok
  have hsum_nat : ((2 : BitVec 64) * (nVarsBv * accCapBv) + (2 : BitVec 64) * nVarsBv + 2 +
      (2 : BitVec 64) * accCapBv).toNat =
      2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hnvCap_bv,
      show (2 : BitVec 64).toNat = 2 from rfl]
    repeat rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨hnvCap_bv, h2nvCap_bv, h2nv_eq, by omega⟩

private theorem lfk_bn_hdr_loads {probPtr certPtr workPtr : BitVec 64}
    {pws cws wws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hp2 : 2 ≤ pws.length) (hc2 : 2 ≤ cws.length)
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem) :
    loadVal mem i64 (probPtr + 0 * 8) = some (pws[0]'(by omega)) ∧
    loadVal mem i64 (probPtr + 1 * 8) = some (pws[1]'(by omega)) ∧
    loadVal mem i64 (certPtr + 0 * 8) = some (cws[0]'(by omega)) ∧
    loadVal mem i64 (certPtr + 1 * 8) = some (cws[1]'(by omega)) := by
  have hm_p : (array64 probPtr pws ⋆ (array64 certPtr cws ⋆ array64 workPtr wws ⋆ R)) mem := by
    framecalc using hm
  have hm_c : (array64 certPtr cws ⋆ (array64 probPtr pws ⋆ array64 workPtr wws ⋆ R)) mem := by
    framecalc using hm
  exact ⟨by rw [addr_mul8 probPtr 0 0 rfl]; exact loadVal_array64 (by omega) hm_p,
    by rw [addr_mul8 probPtr 1 1 rfl]; exact loadVal_array64 (by omega) hm_p,
    by rw [addr_mul8 certPtr 0 0 rfl]; exact loadVal_array64 (by omega) hm_c,
    by rw [addr_mul8 certPtr 1 1 rfl]; exact loadVal_array64 (by omega) hm_c⟩

private theorem lfk_bn_dw_bits (dw : BitVec 64) :
    ((dw &&& 1#64) = 0#64 ∨ (dw &&& 1#64) = 1#64) ∧
    (dw >>> (1 : BitVec 64)).toNat < 2 ^ 63 := by
  refine ⟨?_, by simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega⟩
  have h1 : (dw &&& 1#64).toNat = dw.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (dw &&& 1#64).toNat ≤ 1) with h0 | h1'
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1')

private theorem lfk_bn_guard_bounds {maxLimbsBv accCapBv : BitVec 64}
    (hac1 : accCapBv = maxLimbsBv + 2#64)
    (hml_nz : maxLimbsBv ≠ 0#64)
    (hml_le : BitVec.ult (1024 : BitVec 64) maxLimbsBv = false) :
    2 ≤ accCapBv.toNat ∧ accCapBv.toNat ≤ 1026 := by
  have hml_pos : 0 < maxLimbsBv.toNat :=
    Nat.pos_of_ne_zero (fun h0 => hml_nz (BitVec.eq_of_toNat_eq h0))
  have hml_le' : maxLimbsBv.toNat ≤ 1024 := by
    have : ¬ (1024 : BitVec 64).toNat < maxLimbsBv.toNat := by
      simpa [BitVec.ult] using hml_le
    have : (1024 : BitVec 64).toNat = 1024 := rfl; omega
  rw [hac1, bv_add_imm2_toNat (by omega)]; omega

private theorem lfk_bn_hyp_hdr {pws : List (BitVec 64)} {pIdx : BitVec 64}
    (hp_lt : pIdx.toNat < pws.length)
    (hkind_ok : BitVec.ult 2 ((pws[pIdx.toNat]'hp_lt) &&& (255 : BitVec 64)) = false) :
    let hw := pws[pIdx.toNat]'hp_lt
    let kindBv := hw &&& (255 : BitVec 64)
    let ntBv := (hw >>> (8 : BitVec 64)) &&& (16777215 : BitVec 64)
    kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 ∧
    ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 ∧
    kindBv.toNat ≤ 2 ∧ ntBv.toNat < 2 ^ 24 := by
  intro hw kindBv ntBv
  have hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256 := by
    simp only [kindBv, hw, lfk_getElem_getD0, BitVec.toNat_and,
      show (255 : BitVec 64).toNat = 2 ^ 8 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hnt_nat : ntBv.toNat = ((pws.getD pIdx.toNat 0#64).toNat / 256) % 2 ^ 24 := by
    have hsh : (hw >>> (8 : BitVec 64)).toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 := by
      simp [hw, lfk_getElem_getD0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [ntBv, BitVec.toNat_and, hsh,
      show (16777215 : BitVec 64).toNat = 2 ^ 24 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 24
  have hkind_le2 : kindBv.toNat ≤ 2 := by
    have : ¬ (2 : BitVec 64).toNat < kindBv.toNat := by simpa [BitVec.ult, kindBv] using hkind_ok
    have : (2 : BitVec 64).toNat = 2 := rfl; omega
  exact ⟨hkind_nat, hnt_nat, hkind_le2, by rw [hnt_nat]; exact Nat.mod_lt _ (by decide)⟩

private def LfkBnLoopInv (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVars nHyps accCap : Nat) :
    Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
  fun (h, pIdx, cIdx, hasStrict, ()) ml =>
    ∃ (posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64))
      (hs : List LinHyp) (ws : List Int),
      h.toNat ≤ nHyps ∧ pIdx.toNat ≤ pws.length ∧ cIdx.toNat ≤ cws.length ∧
      LfkBnLens nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml ∧
      decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat) ∧
      hs.length = h.toNat ∧ ws.length = h.toNat ∧
      (∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars) ∧
      (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
      (hasStrict = 0#64 ∨ hasStrict = 1#64) ∧
      (hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
        (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
      (∀ v < nVars,
        (plenWs'.getD v 0#64).toNat ≤ accCap ∧
        (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
        accValBn posWs' negWs' plenWs' nlenWs' v accCap = weightedCoeff hs ws v)

private def LfkBnWeightPost (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVars accCap : Nat)
    (posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64)) :
    Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
  let nvCap := nVars * accCap
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
  let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
  let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
  let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
  fun (cIdx', wptr, wneg, wlimbs, ()) m_w =>
    ∃ (w1Ws1 wSlice : List (BitVec 64)) (RF : Mem 64 → Prop),
      w1Ws1.length = 1 ∧ cIdx'.toNat ≤ cws.length ∧
      (wneg = 0#64 ∨ wneg = 1#64) ∧
      wlimbs.toNat ≤ wSlice.length ∧ wlimbs.toNat + 1 ≤ accCap ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws1 prodWs' sumWs' m_w ∧
      (array64 wptr wSlice ⋆
       array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
       array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
       array64 coeffPtr coeffWs' ⋆ array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆
       array64 probPtr pws ⋆ RF) m_w ∧
      (∀ pos1 neg1 pl1 nl1 cf1 pr1 sm1 m',
        (array64 wptr wSlice ⋆
         array64 workPtr pos1 ⋆ array64 negPtr neg1 ⋆
         array64 plenPtr pl1 ⋆ array64 nlenPtr nl1 ⋆
         array64 coeffPtr cf1 ⋆ array64 prodPtr pr1 ⋆ array64 sumPtr sm1 ⋆
         array64 probPtr pws ⋆ RF) m' →
        LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
          pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m')

private theorem lfk_accum_bn_read_weight {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr clenW workPtr w1Addr flagsBv accCapBv h cIdx : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {R : Mem 64 → Prop} {nVars nHyps : Nat} {ml : Mem 64}
    {Jw : Cont [i64, i64, i64, i64]}
    (hcl : clenW.toNat = cws.length) (hcfit : cws.length < 2 ^ 58)
    (hfl0Len : flagsBv = 0#64 → cws.length = 2 + nHyps)
    (hcapGe : 2 ≤ accCapBv.toNat)
    (hcl' : cIdx.toNat ≤ cws.length)
    (hw1l : w1Ws'.length = 1)
    (hml : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml)
    (hh_lt' : h.toNat < nHyps)
    (ha_w1 : w1Addr =
      workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCapBv.toNat) + 2 * nVars + 1)))
    (hFml : Q (0#64, ()) ml)
    (hJw : ∀ x m, LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' x m → Jw x m) :
    (flagsBv = 0#64 →
      ∃ v, loadVal ml i64 (certPtr + (2 + h) * 8) = some v ∧
        wp Γ Q X
          (Expr.group (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
            Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_1 =>
            Expr.let_ (op2 (.add i64) (Arg.var w1Addr) (Arg.var p_1.fst)) fun p_2 =>
            Expr.store (Arg.var p.fst) (Arg.var p_2.fst)
              (Expr.group (fun _ => Blocks.cons (fun (p' : Tup Val [i64]) =>
                Expr.jump Jw (Arg.var cIdx, Arg.var w1Addr,
                  Arg.var (v >>> (63 : BitVec 64)), Arg.var p'.fst, ())) Blocks.nil)
                fun Js =>
                Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun pc =>
                Expr.jnz (Arg.var pc.fst) (Expr.jump Js.fst (Arg.imm 0#64, ()))
                  (Expr.jump Js.fst (Arg.imm 1#64, ())))) Blocks.nil)
            fun Js =>
            Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var (v >>> (63 : BitVec 64)))
              (Arg.imm 0#64)) fun pc =>
            Expr.jnz (Arg.var pc.fst)
              (Expr.let_ (op2 (.sub i64) (Arg.imm 0#64) (Arg.var v)) fun ps =>
                Expr.jump Js.fst (Arg.var ps.fst, ()))
              (Expr.jump Js.fst (Arg.var v, ()))) ml) ∧
    (¬ flagsBv = 0#64 →
      (BitVec.ule clenW cIdx = true → Q (0#64, ()) ml) ∧
      (BitVec.ule clenW cIdx = false →
        ∃ v, loadVal ml i64 (certPtr + cIdx * 8) = some v ∧
          (BitVec.ult accCapBv (v >>> (1 : BitVec 64) + 1) = true → Q (0#64, ()) ml) ∧
          (BitVec.ult accCapBv (v >>> (1 : BitVec 64) + 1) = false →
            ((clenW - (cIdx + 1)).ult (v >>> (1 : BitVec 64)) = true → Q (0#64, ()) ml) ∧
            ((clenW - (cIdx + 1)).ult (v >>> (1 : BitVec 64)) = false →
              Jw (cIdx + 1 + v >>> (1 : BitVec 64), certPtr + (cIdx + 1) * 8,
                v &&& 1#64, v >>> (1 : BitVec 64), ()) ml)))) := by
  let nvCap := nVars * accCapBv.toNat
  let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))
  let tailPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCapBv.toNat))
  refine ⟨fun hfl0 => ?_, fun _ => ?_⟩
  · have hc_len : cws.length = 2 + nHyps := hfl0Len hfl0
    have h2h : (2 + h).toNat = 2 + h.toNat := bv_add2_toNat (by omega)
    let wraw := cws[(2 + h).toNat]'(by omega)
    refine ⟨wraw, lfk_bn_load_cert (by omega) hml, ?_⟩
    let wneg := wraw >>> (63 : BitVec 64)
    have hwneg01 : wneg = 0#64 ∨ wneg = 1#64 := bv_shr63_eq wraw
    refine wp_join_group (ts := [i64]) (fun wm m' => m' = ml ∧
        wm.1 = (if wneg ≠ 0#64 then 0#64 - wraw else wraw)) ?_ ?_
    · rintro _ ⟨wmag, ⟨⟩⟩ m_wm ⟨hm_wm, hwmag⟩
      subst m_wm; dsimp only [Blocks.get_here] at hwmag ⊢; wp_unfold
      have hw1_addr : w1Addr + 0 * 8 = w1Ptr + BitVec.ofNat 64 (8 * 0) := by
        rw [ha_w1]; exact addr_mul8 w1Ptr 0 0 rfl
      obtain ⟨hst_ok, hst_mem, hst_sl⟩ := lfk_bn_store_w1 wmag hw1l hml
      have hst_ok' : storeOk ml i64 (w1Addr + 0 * 8) := by rw [hw1_addr]; exact hst_ok
      refine ⟨hst_ok', ?_⟩
      let m_w1 := storeMem ml i64 (w1Ptr + BitVec.ofNat 64 (8 * 0)) wmag
      let w1Ws1 := w1Ws'.set 0 wmag
      have hw1l1 : w1Ws1.length = 1 := by simp [w1Ws1, hw1l]
      refine wp_join_group (ts := [i64]) (fun wl m' => m' = m_w1 ∧ wl.1.toNat ≤ 1) ?_ ?_
      · rintro _ ⟨wl, ⟨⟩⟩ m_wl ⟨hm_wl, hwl1⟩
        subst m_wl; dsimp only [Blocks.get_here] at hwl1 ⊢; wp_unfold
        change Jw (cIdx, w1Addr, wneg, wl, ()) m_w1
        rw [ha_w1]
        exact hJw (cIdx, w1Ptr, wneg, wl, ()) m_w1
          ⟨w1Ws1, w1Ws1, array64 certPtr cws ⋆ array64 tailPtr tail0 ⋆ R,
            hw1l1, hcl', hwneg01, by omega, by omega, hst_mem, hst_sl,
            fun _ _ _ _ _ _ _ _ hm' => lfk_bn_re_w1 hm'⟩
      · intro Jwl hJwl; wp_unfold
        have hm_eq : storeMem ml i64 (w1Addr + 0 * 8) wmag = m_w1 := by rw [hw1_addr]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · change Jwl (0#64, ()) (storeMem ml i64 (w1Addr + 0 * 8) wmag)
          rw [hm_eq]; exact hJwl (0#64, ()) m_w1 ⟨rfl, Nat.zero_le 1⟩
        · change Jwl (1#64, ()) (storeMem ml i64 (w1Addr + 0 * 8) wmag)
          rw [hm_eq]; exact hJwl (1#64, ()) m_w1 ⟨rfl, Nat.le_refl 1⟩
    · intro Jwm hJwm; wp_unfold
      exact ⟨fun hne => hJwm (0 - wraw, ()) ml ⟨rfl, by
          have hne' : wneg ≠ 0#64 := hne; simp [hne']⟩,
        fun heq => hJwm (wraw, ()) ml ⟨rfl, by
          have heq' : wneg = 0#64 := heq; simp [heq']⟩⟩
  · refine ⟨fun _ => hFml, fun hc_ok => ?_⟩
    have hc_lt : cIdx.toNat < cws.length := by
      have : ¬ clenW.toNat ≤ cIdx.toNat := by simpa [BitVec.ule] using hc_ok
      omega
    let dw := cws[cIdx.toNat]'hc_lt
    refine ⟨dw, lfk_bn_load_cert hc_lt hml, fun _ => hFml, fun hcap_ok => ?_⟩
    let wneg := dw &&& 1#64
    let wlimbs := dw >>> (1 : BitVec 64)
    obtain ⟨hwneg01, hwl_lt63⟩ := lfk_bn_dw_bits dw
    have hwl_cap : wlimbs.toNat + 1 ≤ accCapBv.toNat := by
      have h1 : ¬ accCapBv.toNat < (wlimbs + 1).toNat := by
        simpa [BitVec.ult, wlimbs] using hcap_ok
      have h2 : (wlimbs + 1).toNat = wlimbs.toNat + 1 :=
        bv_add1_toNat (by dsimp only [wlimbs]; omega)
      omega
    refine ⟨fun _ => hFml, fun hrem_ok => ?_⟩
    have hc1 : (cIdx + 1).toNat = cIdx.toNat + 1 := bv_add1_toNat (by omega)
    have hwl_fit : cIdx.toNat + 1 + wlimbs.toNat ≤ cws.length := by
      have h1 : ¬ (clenW - (cIdx + 1)).toNat < wlimbs.toNat := by
        simpa [BitVec.ult, wlimbs] using hrem_ok
      have hsub : (clenW - (cIdx + 1)).toNat = cws.length - (cIdx.toNat + 1) := by
        rw [bv_sub_toNat_le (by omega), hcl, hc1]
      omega
    have hptr_w : certPtr + (cIdx + 1) * 8 =
        certPtr + BitVec.ofNat 64 (8 * (cIdx.toNat + 1)) :=
      addr_mul8 certPtr (cIdx + 1) (cIdx.toNat + 1) hc1
    let wSlice := (cws.drop (cIdx.toNat + 1)).take wlimbs.toNat
    have hwsl_len : wSlice.length = wlimbs.toNat := by simp [wSlice]; omega
    have hc_next : (cIdx + 1 + wlimbs).toNat = cIdx.toNat + 1 + wlimbs.toNat := by
      rw [bv_add_toNat_lt (by rw [hc1]; omega), hc1]
    exact hJw (cIdx + 1 + wlimbs, certPtr + (cIdx + 1) * 8, wneg, wlimbs, ()) ml
      ⟨w1Ws', wSlice,
        array64 certPtr (cws.take (cIdx.toNat + 1)) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (cIdx.toNat + 1 + wlimbs.toNat)))
          (cws.drop (cIdx.toNat + 1 + wlimbs.toNat)) ⋆
        array64 w1Ptr w1Ws' ⋆ array64 tailPtr tail0 ⋆ R,
        hw1l, by rw [hc_next]; exact hwl_fit, hwneg01, by omega, hwl_cap,
        hml,
        by rw [hptr_w]; exact lfk_bn_cert_slice hwl_fit hcfit hml,
        fun pos1 neg1 pl1 nl1 cf1 pr1 sm1 m' hm' => by
          rw [hptr_w] at hm'
          exact lfk_bn_cert_unslice hwl_fit hcfit hm'⟩

private theorem lfk_accum_bn_hyp_call_step {Γ : Env}
    (hHyp : Γ.Has "lfk_accum_hyp_bn" lfkAccumHypBnSpec)
    {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr nVarsBv accCapBv h pIdx cIdx' hasStrict hasStrict' : BitVec 64}
    {kindBv ntBv wptr wneg wlimbs : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {w1Ws1 wSlice : List (BitVec 64)} {hs : List LinHyp} {ws : List Int}
    {R RF : Mem 64 → Prop} {nHyps : Nat} {m_w : Mem 64}
    {J : Cont [i64, i64, i64, i64]}
    (hpfit : pws.length < 2 ^ 58)
    (hnvPos : 0 < nVarsBv.toNat) (hnvLe : nVarsBv.toNat ≤ 0x100000)
    (hcapGe : 2 ≤ accCapBv.toNat) (hcapLe : accCapBv.toNat ≤ 1026)
    (hh_lt' : h.toNat < nHyps) (hnhLe : nHyps ≤ 0x100000)
    (hp_lt : pIdx.toNat < pws.length)
    (hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256)
    (hkind_le2 : kindBv.toNat ≤ 2)
    (hnt_nat : ntBv.toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 % 2 ^ 24)
    (hp1_nat : (pIdx + 1).toNat = pIdx.toNat + 1)
    (h2nt_nat : (2 * ntBv).toNat = 2 * ntBv.toNat)
    (hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length)
    (hls' : LfkBnLens nVarsBv.toNat accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs')
    (hdec : decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat))
    (hhsl : hs.length = h.toNat) (hwsl : ws.length = h.toNat)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVarsBv.toNat)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVarsBv.toNat,
      (plenWs'.getD v 0#64).toNat ≤ accCapBv.toNat ∧
      (nlenWs'.getD v 0#64).toNat ≤ accCapBv.toNat ∧
      accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat = weightedCoeff hs ws v)
    (hw1l1 : w1Ws1.length = 1) (hcl1 : cIdx'.toNat ≤ cws.length)
    (hwneg01 : wneg = 0#64 ∨ wneg = 1#64)
    (hwl_le : wlimbs.toNat ≤ wSlice.length) (hwl_cap : wlimbs.toNat + 1 ≤ accCapBv.toNat)
    (hm_w_sl :
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      (array64 wptr wSlice ⋆
       array64 workPtr posWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))) nlenWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))) coeffWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))) prodWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 +
         accCapBv.toNat))) sumWs' ⋆
       array64 probPtr pws ⋆ RF) m_w)
    (hre_w :
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      ∀ pos1 neg1 pl1 nl1 cf1 pr1 sm1 m',
        (array64 wptr wSlice ⋆
         array64 workPtr pos1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) pl1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))) nl1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))) cf1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))) pr1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 +
           accCapBv.toNat))) sm1 ⋆
         array64 probPtr pws ⋆ RF) m' →
        LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
          pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m')
    (hnn_cur : kindBv ≠ 2#64 → wneg = 0#64)
    (hst'01 : hasStrict' = 0#64 ∨ hasStrict' = 1#64)
    (hst'1 : hasStrict' = 1#64 → hasStrict = 1#64 ∨
      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat)))
    (hFail : ∀ (m' : Mem 64) (p' n' pl' nl' cf' w1' pr' sm' : List (BitVec 64)),
      LfkBnLens nVarsBv.toNat accCapBv.toNat p' n' pl' nl' cf' w1' pr' sm' →
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
        p' n' pl' nl' cf' w1' pr' sm' m' → Q (0#64, ()) m')
    (ih : ∀ x m', nHyps - x.1.toNat < nHyps - h.toNat →
      LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat nHyps accCapBv.toNat
        x m' → J x m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_accum_hyp_bn"
        (Arg.var (probPtr + (pIdx + 1) * 8), Arg.var ntBv, Arg.var wptr,
          Arg.var (wneg ||| wlimbs <<< (1 : BitVec 64)), Arg.var workPtr,
          Arg.var (nVarsBv ||| accCapBv <<< (32 : BitVec 64)), ()) fun p =>
        Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun pc =>
        Expr.jnz (Arg.var pc.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.var ntBv)) fun p1 =>
           Expr.let_ (op2 (.add i64) (Arg.var (pIdx + 1)) (Arg.var p1.fst)) fun p2 =>
           Expr.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 1#64)) fun p3 =>
           Expr.jump J (Arg.var p3.fst, Arg.var p2.fst, Arg.var cIdx',
             Arg.var hasStrict', ()))) m_w := by
  let metaBv := nVarsBv ||| (accCapBv <<< (32 : BitVec 64))
  have hmeta_lo : metaBv.toNat % 2 ^ 32 = nVarsBv.toNat :=
    meta_pack_lo nVarsBv accCapBv (by omega)
  have hmeta_hi : metaBv.toNat / 2 ^ 32 = accCapBv.toNat :=
    meta_pack_hi nVarsBv accCapBv (by omega) (by omega)
  have hptr_t : probPtr + (pIdx + 1) * 8 =
      probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1)) :=
    addr_mul8 probPtr (pIdx + 1) (pIdx.toNat + 1) hp1_nat
  let termsSlice := (pws.drop (pIdx.toNat + 1)).take (2 * ntBv.toNat)
  have hts_len : termsSlice.length = 2 * ntBv.toNat := by simp [termsSlice]; omega
  have hts_dec : decodeTerms termsSlice 0 ntBv.toNat =
      decodeTerms pws (pIdx.toNat + 1) ntBv.toNat := by
    dsimp only [termsSlice]
    rw [decodeTerms_take _ _ 0 ntBv.toNat (by omega), decodeTerms_drop]
  let wdescBv := wneg ||| (wlimbs <<< (1 : BitVec 64))
  have hwdesc_neg : wdescBv &&& 1#64 = wneg := wdesc_pack_neg wneg wlimbs hwneg01
  have hwdesc_limbs : wdescBv.toNat / 2 = wlimbs.toNat :=
    wdesc_pack_limbs wneg wlimbs hwneg01 (by omega)
  let wInt := signedMag (limbsVal (wSlice.take wlimbs.toNat)) wneg
  have hm_call := lfk_bn_prob_slice hnt_fit hpfit hm_w_sl
  rw [← hptr_t] at hm_call
  refine ⟨fun r m1 => ∃ pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64),
      LfkBnLens nVarsBv.toNat accCapBv.toNat pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
        pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m1 ∧
      (r.1 ≠ 0#64 →
        (∀ t ∈ decodeTerms pws (pIdx.toNat + 1) ntBv.toNat, t.var < nVarsBv.toNat) ∧
        (∀ v < nVarsBv.toNat,
          (pl1.getD v 0#64).toNat ≤ accCapBv.toNat ∧
          (nl1.getD v 0#64).toNat ≤ accCapBv.toNat ∧
          accValBn pos1 neg1 pl1 nl1 v accCapBv.toNat =
            accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat +
              wInt * termsCoeff (decodeTerms pws (pIdx.toNat + 1) ntBv.toNat) v)),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · change Γ "lfk_accum_hyp_bn" [i64, i64, i64, i64, i64, i64] [i64]
      (probPtr + (pIdx + 1) * 8, ntBv, wptr, wdescBv, workPtr, metaBv, ()) m_w _ X
    exact hHyp _ m_w _ X ⟨termsSlice, wSlice, posWs', negWs', plenWs', nlenWs',
      coeffWs', prodWs', sumWs', _,
      by simp only [hmeta_lo, hmeta_hi]; exact hm_call,
      hts_len, by omega,
      by rw [hwdesc_limbs]; exact hwl_le,
      by rw [hwdesc_limbs, hmeta_hi]; exact hwl_cap,
      by rw [hmeta_lo, hmeta_hi]; exact hls'.1,
      by rw [hmeta_lo, hmeta_hi]; exact hls'.2.1,
      by rw [hmeta_lo]; exact hls'.2.2.1,
      by rw [hmeta_lo]; exact hls'.2.2.2.1,
      hls'.2.2.2.2.1,
      by rw [hmeta_hi]; exact hls'.2.2.2.2.2.2.1,
      by rw [hmeta_hi]; exact hls'.2.2.2.2.2.2.2,
      by rw [hmeta_lo]; omega, by rw [hmeta_lo]; omega,
      by rw [hmeta_hi]; exact hcapGe, by rw [hmeta_hi]; exact hcapLe,
      by rw [hmeta_lo, hmeta_hi]
         exact fun v hv => ⟨(hacc v hv).1, (hacc v hv).2.1⟩,
      fun st pos1 neg1 pl1 nl1 cf1 pr1 sm1 m1 hp1 hn1 hpl1 hnl1 hcf1 hpr1 hsm1
          hm1_sl hst => by
        simp only [hmeta_lo, hmeta_hi] at hp1 hn1 hpl1 hnl1 hpr1 hsm1 hm1_sl
        rw [hptr_t] at hm1_sl
        have hm1 := hre_w pos1 neg1 pl1 nl1 cf1 pr1 sm1 m1
          (lfk_bn_prob_unslice hnt_fit hpfit hm1_sl)
        refine ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1,
          ⟨hp1, hn1, hpl1, hnl1, hcf1, hw1l1, hpr1, hsm1⟩, hm1, fun hnz => ?_⟩
        obtain ⟨hv1, ha1⟩ := hst hnz
        rw [hmeta_lo, hts_dec] at hv1
        rw [hmeta_lo, hmeta_hi, hwdesc_limbs, hwdesc_neg, hts_dec] at ha1
        exact ⟨hv1, ha1⟩⟩
  · rintro ⟨st, ⟨⟩⟩ m1 ⟨pos1, neg1, pl1, nl1, cf1, pr1, sm1, hls1, hm1, hst⟩
    wp_unfold
    refine ⟨fun _ => hFail m1 _ _ _ _ _ _ _ _ hls1 hm1, fun hst_nz => ?_⟩
    obtain ⟨hv_cur, ha_cur⟩ := hst hst_nz
    obtain ⟨k, hk_dec, _, hklt, hkeq⟩ :=
      decodeKind_of_le2 ((pws.getD pIdx.toNat 0#64).toNat % 256) (by omega)
    have hdec' :=
      decodeHyps_append_one pws h.toNat 2 hs pIdx.toNat hdec hp_lt hk_dec
      (by rw [← hnt_nat]; exact hnt_fit)
    dsimp only at hdec'; rw [← hnt_nat] at hdec'
    have hh1 : (h + 1).toNat = h.toNat + 1 := bv_add1_toNat (by omega)
    have hp_next : (pIdx + 1 + 2 * ntBv).toNat =
        pIdx.toNat + 1 + 2 * ntBv.toNat := by
      rw [bv_add_toNat_lt (by rw [hp1_nat, h2nt_nat]; omega), hp1_nat, h2nt_nat]
    obtain ⟨hvars', hnn', hst1', hacc'⟩ :=
      lfk_bn_inv_step (by omega) hkind_nat hklt hkeq hvars hnn hst1 hacc
        hnn_cur hst'1 hv_cur ha_cur
    exact ih (h + 1, pIdx + 1 + 2 * ntBv, cIdx', hasStrict', ()) m1
      (by dsimp only; omega)
      ⟨pos1, neg1, pl1, nl1, cf1, w1Ws1, pr1, sm1,
        hs ++ [⟨k, decodeTerms pws (pIdx.toNat + 1) ntBv.toNat⟩], ws ++ [wInt],
        by rw [hh1]; omega, by rw [hp_next]; omega, hcl1, hls1, hm1,
        by rw [hh1, hp_next]; exact hdec',
        by rw [hh1]; simp [hhsl], by rw [hh1]; simp [hwsl],
        hvars', hnn', hst'01, hst1', hacc'⟩

/-! ## 2. `lfk_accum_bn_wp` -/

/-- `lfk_accum_bn` satisfies `lfkAccumBnSpec`. -/
public theorem lfk_accum_bn_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hHyp : Γ.Has "lfk_accum_hyp_bn" lfkAccumHypBnSpec)
    (hEq : Γ.Has "lfk_check_eq_bn" lfkCheckEqBnSpec) :
    ∀ xs m Q X, lfkAccumBnSpec xs m Q X → Func.wp Γ lfk_accum_bn_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit, hnvPos, hnvLe, hnhLe,
     hfl0Len, hQ⟩
  unfold Func.wp lfk_accum_bn_body
  wp_unfold
  obtain ⟨hld_p0, hld_p1, hld_c0, hld_c1⟩ := lfk_bn_hdr_loads hp2 hc2 hm
  let nVarsBv := (pws[0]'(by omega)) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'(by omega)) &&& (4294967295 : BitVec 64)
  let maxLimbsBv := (cws[0]'(by omega)) >>> (32 : BitVec 64)
  let flagsBv := cws[1]'(by omega)
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 := by
    simp [nVarsBv, lfk_getElem_getD0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    simp only [nHypsBv, lfk_getElem_getD0, BitVec.toNat_and,
      show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  refine ⟨_, hld_p0, _, hld_p1, _, hld_c0, _, hld_c1, ?_⟩
  refine wp_join_group (ts := [i64]) (fun ac m' => m' = mem ∧
      (flagsBv = 0#64 → ac.1 = 4#64) ∧ (flagsBv ≠ 0#64 → ac.1 = maxLimbsBv + 2#64)) ?_ ?_
  · rintro _ ⟨accCapBv, ⟨⟩⟩ m_ac ⟨hm_ac, hac0, hac1⟩
    subst m_ac; dsimp only [Blocks.get_here] at hac0 hac1 ⊢
    refine wp_join_group (ts := []) (fun _ m' => m' = mem ∧
        2 ≤ accCapBv.toNat ∧ accCapBv.toNat ≤ 1026) ?_ ?_
    · rintro _ ⟨⟩ m_ok ⟨hm_ok, hcapGe, hcapLe⟩
      subst m_ok; dsimp only [Blocks.get_here]; wp_unfold
      refine ⟨fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)), fun hneed_ok => ?_⟩
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      have hnv_le_nv : nVarsBv.toNat ≤ 0x100000 := by rw [hnv_nat]; exact hnvLe
      have hnvCap_le : nvCap ≤ 0x100000 * 1026 := Nat.mul_le_mul hnv_le_nv hcapLe
      obtain ⟨hnvCap_bv, h2nvCap_bv, h2nv_eq, hneed_le⟩ :=
        lfk_bn_need_le (nVarsBv := nVarsBv) (accCapBv := accCapBv) hwl hnv_le_nv hcapLe hneed_ok
      let pos0 := wws.take nvCap; let neg0 := (wws.drop nvCap).take nvCap
      let plen0 := (wws.drop (2 * nvCap)).take nVarsBv.toNat
      let nlen0 := (wws.drop (2 * nvCap + nVarsBv.toNat)).take nVarsBv.toNat
      let coeff0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat)).take 1
      let w10 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 1)).take 1
      let prod0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2)).take accCapBv.toNat
      let sum0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat)).take
        accCapBv.toNat
      let tail0 := wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat)
      have hlen0 : LfkBnLens nVarsBv.toNat accCapBv.toNat
          pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0 :=
        ⟨by simp [pos0]; omega, by simp [neg0]; omega, by simp [plen0]; omega,
         by simp [nlen0]; omega, by simp [coeff0]; omega, by simp [w10]; omega,
         by simp [prod0]; omega, by simp [sum0]; omega⟩
      have htail0l : tail0.length =
          wws.length - (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat) := List.length_drop
      let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
      let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
      let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))
      let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))
      let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 1))
      let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))
      let sumPtr :=
        workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat))
      let tailPtr :=
        workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat))
      have ha_plen : workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8 = plenPtr :=
        addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv
      have ha_w1 : workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8 +
          (2 : BitVec 64) * nVarsBv * 8 + (1 : BitVec 64) * 8 = w1Ptr := by
        rw [ha_plen,
          addr_mul8_add workPtr (2 * nvCap) ((2 : BitVec 64) * nVarsBv) (2 * nVarsBv.toNat)
            (by omega) h2nv_eq (by omega),
          addr_mul8_add workPtr (2 * nvCap + 2 * nVarsBv.toNat) 1 1 (by omega) rfl (by omega)]
      let zArr := List.replicate nVarsBv.toNat 0#64
      refine ⟨fun _ m0 => LfkBnMem probPtr certPtr workPtr pws cws tail0 R
          nVarsBv.toNat accCapBv.toNat pos0 neg0 zArr zArr coeff0 w10 prod0 sum0 m0,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · change Γ "bn_zero" [i64, i64] [] (workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8,
          (2 : BitVec 64) * nVarsBv, ()) mem _ X
        rw [ha_plen]
        exact hZero _ mem _ X ⟨plen0 ++ nlen0, _,
          by rw [h2nv_eq]; simp [hlen0.2.2.1, hlen0.2.2.2.1]; omega,
          lfk_bn_zero_mem hneed_le hwfit hm, fun m0 hm0 => by
            rw [h2nv_eq, List.drop_eq_nil_of_le (by simp [hlen0.2.2.1, hlen0.2.2.2.1]; omega),
              List.append_nil] at hm0
            exact lfk_bn_zero_post (by omega) hm0⟩
      · rintro ⟨⟩ m0 hm0
        wp_unfold
        refine wp_loop_inv (ts := [i64, i64, i64, i64])
          (LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R
            nVarsBv.toNat nHypsBv.toNat accCapBv.toNat)
          (fun (h, _, _, _, ()) _ => nHypsBv.toNat - h.toNat) (fun J hJ => ?_)
          (fun J (h, pIdx, cIdx, hasStrict, ()) ml hi ih => ?_)
        · wp_unfold
          refine hJ (0#64, 2#64, 2#64, 0#64, ()) m0
            ⟨pos0, neg0, zArr, zArr, coeff0, w10, prod0, sum0, [], [],
              Nat.zero_le _, hp2, hc2,
              ⟨hlen0.1, hlen0.2.1, by simp [zArr], by simp [zArr], hlen0.2.2.2.2⟩,
              hm0, rfl, rfl, rfl,
              fun _ hmem => by simp at hmem,
              fun _ hlt0 _ => absurd hlt0 (Nat.not_lt_zero _),
              Or.inl rfl, fun h1 => absurd h1 (by decide), fun v hv => by
                have hz : zArr.getD v 0#64 = 0#64 := by
                  simp [zArr, List.getD_eq_getElem?_getD, hv]
                refine ⟨by rw [hz]; exact Nat.zero_le _, by rw [hz]; exact Nat.zero_le _, ?_⟩
                unfold accValBn bnSlotVal; rw [hz]; rfl⟩
        · rcases hi with ⟨posWs', negWs', plenWs', nlenWs', coeffWs', w1Ws', prodWs', sumWs',
            hs, ws, hhl, hpl', hcl', hls', hml, hdec, hhsl, hwsl, hvars, hnn, hst01, hst1, hacc⟩
          have hFail : ∀ (m' : Mem 64) (p' n' pl' nl' cf' w1' pr' sm' : List (BitVec 64)),
              LfkBnLens nVarsBv.toNat accCapBv.toNat p' n' pl' nl' cf' w1' pr' sm' →
              LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
                p' n' pl' nl' cf' w1' pr' sm' m' → Q (0#64, ()) m' := by
            intro m' p' n' pl' nl' cf' w1' pr' sm' hl' hm'
            obtain ⟨wws', hwl', hm_re⟩ := lfk_bn_rework hwfit hneed_le hl' htail0l hm'
            exact hQ 0#64 wws' m' hwl' hm_re (fun h => absurd h (by decide))
          have hFml : Q (0#64, ()) ml := hFail ml _ _ _ _ _ _ _ _ hls' hml
          dsimp only [Blocks.get_here]; wp_unfold
          refine ⟨fun hh_lt => ?_, fun hh_ge => ?_⟩
          · have hh_lt' : h.toNat < nHypsBv.toNat := by simpa [BitVec.ult, nHypsBv] using hh_lt
            refine ⟨fun _ => hFml, fun hp_ok => ?_⟩
            have hp_lt : pIdx.toNat < pws.length := by
              have : ¬ plenW.toNat ≤ pIdx.toNat := by simpa [BitVec.ule] using hp_ok
              omega
            let hw := pws[pIdx.toNat]'hp_lt
            refine ⟨hw, lfk_bn_load_prob hp_lt hml, fun _ => hFml, fun hkind_ok => ?_⟩
            let kindBv := hw &&& (255 : BitVec 64)
            let ntBv := (hw >>> (8 : BitVec 64)) &&& (16777215 : BitVec 64)
            obtain ⟨hkind_nat, hnt_nat, hkind_le2, hnt_lt24⟩ := lfk_bn_hyp_hdr hp_lt hkind_ok
            refine ⟨fun _ => hFml, fun hnt_ok => ?_⟩
            have hp1_nat : (pIdx + 1).toNat = pIdx.toNat + 1 := bv_add1_toNat (by omega)
            have h2nt_nat : (2 * ntBv).toNat = 2 * ntBv.toNat :=
              bv_mul2_toNat_lt (by have : ntBv.toNat < 2 ^ 24 := hnt_lt24; omega)
            have hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length := by
              have h1 : ¬ (plenW - (pIdx + 1)).toNat < (2 * ntBv).toNat := by
                simpa [BitVec.ult, ntBv] using hnt_ok
              have hsub : (plenW - (pIdx + 1)).toNat = pws.length - (pIdx.toNat + 1) := by
                rw [bv_sub_toNat_le (by omega), hpl, hp1_nat]
              omega
            refine wp_join_group (ts := [i64, i64, i64, i64])
              (LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat
                accCapBv.toNat posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs')
              ?_ ?_
            · rintro _ ⟨cIdx', wptr, wneg, wlimbs, ⟨⟩⟩ m_w
                ⟨w1Ws1, wSlice, RF, hw1l1, hcl1, hwneg01, hwl_le, hwl_cap, hm_w, hm_w_sl, hre_w⟩
              dsimp only [Blocks.get_here]
              refine wp_join_group (ts := []) (fun _ m' => m' = m_w ∧
                  (kindBv ≠ 2#64 → wneg = 0#64)) ?_ ?_
              · rintro _ ⟨⟩ m_nn ⟨hm_nn, hnn_cur⟩
                subst m_nn; dsimp only [Blocks.get_here]
                refine wp_join_group (ts := [i64]) (fun hs' m' => m' = m_w ∧
                    (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                    (hs'.1 = 1#64 → hasStrict = 1#64 ∨
                      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat)))) ?_ ?_
                · rintro _ ⟨hasStrict', ⟨⟩⟩ m_hs ⟨hm_hs, hst'01, hst'1⟩
                  subst m_hs; dsimp only [Blocks.get_here] at hst'01 hst'1 ⊢; wp_unfold
                  exact lfk_accum_bn_hyp_call_step hHyp hpfit
                    (by change 0 < nVarsBv.toNat; rw [hnv_nat]; exact hnvPos)
                    hnv_le_nv hcapGe hcapLe hh_lt' (by rw [hnh_nat]; exact hnhLe) hp_lt
                    hkind_nat hkind_le2 hnt_nat hp1_nat h2nt_nat hnt_fit hls' hdec hhsl hwsl
                    hvars hnn hst1 hacc hw1l1 hcl1 hwneg01 hwl_le hwl_cap hm_w_sl hre_w
                    hnn_cur hst'01 hst'1 hFail ih
                · intro Jst' hJst'
                  wp_unfold
                  refine ⟨fun hk1 => ⟨fun _ => ?_,
                      fun _ => hJst' (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩,
                    fun _ => hJst' (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩
                  refine wp_join_group (ts := [i64]) (fun hs' m' => m' = m_w ∧
                      (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                      (hs'.1 = 1#64 → hasStrict = 1#64 ∨
                        (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat))))
                    (fun _ hs' m' h => by
                      dsimp only [Blocks.get_here]; wp_unfold; exact hJst' hs' m' h)
                    (fun Jtr hJtr => ?_)
                  rw [wp]
                  refine ⟨fun r m' => m' = m_w ∧
                      r.1 = BitVec.ofNat 64 (trimLenLoop wSlice wlimbs.toNat),
                    X, ?_, ?_, fun _ _ _ _ h => h⟩
                  · exact hTrim _ m_w _ X ⟨wSlice, _, hwl_le, lfk_bn_trim_mem hm_w_sl, ⟨rfl, rfl⟩⟩
                  · rintro ⟨tr, ⟨⟩⟩ m' ⟨hm'_eq, rfl⟩
                    subst m'; wp_unfold
                    refine ⟨fun htr_nz => hJtr (1#64, ()) m_w ⟨rfl, Or.inr rfl, fun _ =>
                        Or.inr ⟨hk1, ?_⟩⟩,
                      fun _ => hJtr (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩⟩
                    exact limbsVal_pos_of_trimLenLoop_ne_zero wSlice wlimbs.toNat hwl_le
                      (fun h0 => htr_nz (by rw [h0]; rfl))
              · intro Jbad hJbad
                wp_unfold
                exact ⟨fun _ => ⟨fun _ => hFail m_w _ _ _ _ _ _ _ _
                      ⟨hls'.1, hls'.2.1, hls'.2.2.1, hls'.2.2.2.1, hls'.2.2.2.2.1, hw1l1,
                       hls'.2.2.2.2.2.2⟩ hm_w,
                    fun hw0 => hJbad () m_w ⟨rfl, fun _ => hw0⟩⟩,
                  fun heq2 => hJbad () m_w ⟨rfl, fun hne => absurd heq2 hne⟩⟩
            · intro Jw hJw
              wp_unfold
              exact lfk_accum_bn_read_weight hcl hcfit
                (fun hfl0 => by
                  rw [hnh_nat]; exact hfl0Len (by rw [← lfk_getElem_getD0]; exact hfl0))
                hcapGe hcl' hls'.2.2.2.2.2.1 hml hh_lt' ha_w1 hFml hJw
          · have hh_eq : h.toNat = nHypsBv.toNat := by
              have : ¬ h.toNat < nHypsBv.toNat := by simpa [BitVec.ult, nHypsBv] using hh_ge
              omega
            refine ⟨fun _ => hFml, fun _ => ⟨fun _ => hFml, fun hst_nz => ?_⟩⟩
            have hst_eq1 : hasStrict = 1#64 := by
              rcases hst01 with rfl | rfl
              · exact absurd rfl hst_nz
              · rfl
            refine ⟨fun r m' => m' = ml ∧
                (r.1 = 1#64 → ∀ v < nVarsBv.toNat,
                  accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat = 0),
              X, ?_, ?_, fun _ _ _ _ h => h⟩
            · exact hEq _ ml _ X ⟨posWs', negWs', plenWs', nlenWs', _, lfk_bn_eq_mem hml,
                hls'.1, hls'.2.1, hls'.2.2.1, hls'.2.2.2.1,
                by dsimp only [Arg.val]; exact hnv_le_nv, hcapLe,
                fun v hv => ⟨(hacc v hv).1, (hacc v hv).2.1⟩, fun rc hrc => ⟨rfl, hrc⟩⟩
            · rintro ⟨rc, ⟨⟩⟩ m' ⟨hm_eq, hrc⟩
              subst m'; wp_unfold
              obtain ⟨wws', hwl', hm_re⟩ := lfk_bn_rework hwfit hneed_le hls' htail0l hml
              refine hQ rc wws' ml hwl' hm_re fun h1 => ?_
              have hz := hrc h1
              refine ⟨nVarsBv.toNat, hs, ws, pIdx.toNat, hp2, ?_, by omega, hvars, hnn,
                hst1 hst_eq1, fun v hv => by rw [← (hacc v hv).2.2]; exact hz v hv⟩
              rw [← hnh_nat, ← hh_eq]; exact hdec
    · intro Jguard hJguard
      wp_unfold
      refine ⟨fun hfl_nz => ⟨fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)),
          fun hml_nz => ⟨fun _ => hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide)),
            fun hml_le => hJguard () mem ⟨rfl, lfk_bn_guard_bounds (hac1 hfl_nz) hml_nz hml_le⟩⟩⟩,
        fun hfl0 => hJguard () mem ⟨rfl, by rw [hac0 hfl0]; decide, by rw [hac0 hfl0]; decide⟩⟩
  · intro Jac hJac
    wp_unfold
    exact ⟨fun hfl0 => hJac (4#64, ()) mem ⟨rfl, fun _ => rfl, fun h => absurd hfl0 h⟩,
      fun hfl_nz => hJac (maxLimbsBv + 2#64, ()) mem
        ⟨rfl, fun h => absurd h hfl_nz, fun _ => rfl⟩⟩

/-! ## 3. `lfk_check_words_wp` & `lfk_check_bytes_wp` -/

/-- `lfk_check_words` satisfies `lfkCheckWordsSpec`. -/
public theorem lfk_check_words_wp (Γ : Env)
    (hI128 : Γ.Has "lfk_accum_i128" lfkAccumI128Spec)
    (hBn : Γ.Has "lfk_accum_bn" lfkAccumBnSpec) :
    ∀ xs m Q X, lfkCheckWordsSpec xs m Q X → Func.wp Γ lfk_check_words_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hpfit, hcfit, hwfit, hQ⟩
  unfold Func.wp lfk_check_words_body
  wp_unfold
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
  refine ⟨fun _ => hret0, fun hp2_ok => ⟨fun _ => hret0, fun hc2_ok => ?_⟩⟩
  have hp2 : 2 ≤ pws.length := by simp [BitVec.ult] at hp2_ok; omega
  have hc2 : 2 ≤ cws.length := by simp [BitVec.ult] at hc2_ok; omega
  have hm_p : (array64 probPtr pws ⋆ (array64 certPtr cws ⋆ array64 workPtr wws ⋆ R)) mem := by
    framecalc using hm
  have hm_c : (array64 certPtr cws ⋆ (array64 probPtr pws ⋆ array64 workPtr wws ⋆ R)) mem := by
    framecalc using hm
  have hld_p0 : loadVal mem i64 (probPtr + 0 * 8) = some (pws[0]'(by omega)) := by
    rw [addr_mul8 probPtr 0 0 rfl]; exact loadVal_array64 (by omega) hm_p
  have hld_p1 : loadVal mem i64 (probPtr + 1 * 8) = some (pws[1]'(by omega)) := by
    rw [addr_mul8 probPtr 1 1 rfl]; exact loadVal_array64 (by omega) hm_p
  have hld_c0 : loadVal mem i64 (certPtr + 0 * 8) = some (cws[0]'(by omega)) := by
    rw [addr_mul8 certPtr 0 0 rfl]; exact loadVal_array64 (by omega) hm_c
  have hld_c1 : loadVal mem i64 (certPtr + 1 * 8) = some (cws[1]'(by omega)) := by
    rw [addr_mul8 certPtr 1 1 rfl]; exact loadVal_array64 (by omega) hm_c
  let nVarsBv := (pws[0]'(by omega)) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'(by omega)) &&& (4294967295 : BitVec 64)
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 := by
    simp [nVarsBv, lfk_getElem_getD0, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    simp only [nHypsBv, lfk_getElem_getD0, BitVec.toNat_and,
      show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod _ 32
  refine ⟨pws[0]'(by omega), hld_p0, fun _ => hret0, fun _ => ?_⟩
  refine ⟨pws[1]'(by omega), hld_p1, fun _ => hret0, fun hnv_nz =>
    ⟨fun _ => hret0, fun _ => ⟨fun _ => hret0, fun h1 =>
      ⟨fun _ => hret0, fun h2 => ⟨fun _ => hret0, fun _ =>
        ⟨fun _ => hret0, fun _ => ⟨cws[0]'(by omega), hld_c0,
          fun _ => hret0, fun _ => ⟨cws[1]'(by omega), hld_c1, ?_⟩⟩⟩⟩⟩⟩⟩⟩
  have hnv_pos : 0 < nVarsBv.toNat :=
    Nat.pos_of_ne_zero (fun h0 => hnv_nz (BitVec.eq_of_toNat_eq h0))
  have hnv_le : nVarsBv.toNat ≤ 0x100000 := by
    have : ¬ (1048576 : BitVec 64).toNat < nVarsBv.toNat := by simpa [BitVec.ult, nVarsBv] using h1
    have : (1048576 : BitVec 64).toNat = 0x100000 := by decide
    omega
  have hnh_le : nHypsBv.toNat ≤ 0x100000 := by
    have : ¬ (1048576 : BitVec 64).toNat < nHypsBv.toNat := by simpa [BitVec.ult, nHypsBv] using h2
    have : (1048576 : BitVec 64).toNat = 0x100000 := by decide
    omega
  refine ⟨fun hfl0 => ⟨fun _ => hret0, fun hcl_eq => ?_⟩,
    fun hfl_nz => ⟨fun _ => ?_, fun _ => hret0⟩⟩
  · have hcl_nat : cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32 := by
      have h1' : clenW.toNat = (2 + nHypsBv).toNat := congrArg BitVec.toNat hcl_eq
      have h2' : (2 + nHypsBv).toNat = 2 + nHypsBv.toNat := bv_add2_toNat (by omega)
      omega
    refine ⟨fun r m3 => ∃ wws3 : List (BitVec 64), wws3.length = wws.length ∧
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws3 ⋆ R) m3 ∧
        (r.1 = 1#64 → LfkUnsatWitness pws),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hI128 _ mem _ X ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit,
        hwfit, by omega, by omega, by omega, hcl_nat,
        fun rc wws3 m3 hwl3 hm3 hrc => ⟨wws3, hwl3, hm3, hrc⟩⟩
    · rintro ⟨st, ⟨⟩⟩ m3 ⟨wws3, hwl3, hm3, hst⟩
      wp_unfold
      refine ⟨fun _ => ?_, fun _ => hQ st wws3 m3 hwl3 hm3 hst⟩
      refine ⟨fun r m4 => ∃ wws4 : List (BitVec 64), wws4.length = wws.length ∧
          (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws4 ⋆ R) m4 ∧
          (r.1 = 1#64 → LfkUnsatWitness pws),
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · exact hBn _ m3 _ X ⟨pws, cws, wws3, R, hm3, hpl, hcl, hwl.trans hwl3.symm, hp2, hc2, hpfit,
          hcfit, by rw [hwl3]; exact hwfit, by omega, by omega, by omega, fun _ => hcl_nat,
          fun rc wws4 m4 hwl4 hm4 hrc => ⟨wws4, hwl4.trans hwl3, hm4, hrc⟩⟩
      · rintro ⟨rc, ⟨⟩⟩ m4 ⟨wws4, hwl4, hm4, hrc⟩
        wp_unfold; exact hQ rc wws4 m4 hwl4 hm4 hrc
  · refine ⟨fun r m3 => ∃ wws3 : List (BitVec 64), wws3.length = wws.length ∧
        (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws3 ⋆ R) m3 ∧
        (r.1 = 1#64 → LfkUnsatWitness pws),
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hBn _ mem _ X ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit,
        hwfit, by omega, by omega, by omega,
        fun hc0 => absurd (by rw [lfk_getElem_getD0]; exact hc0) hfl_nz,
        fun rc wws3 m3 hwl3 hm3 hrc => ⟨wws3, hwl3, hm3, hrc⟩⟩
    · rintro ⟨rc, ⟨⟩⟩ m3 ⟨wws3, hwl3, hm3, hrc⟩
      wp_unfold; exact hQ rc wws3 m3 hwl3 hm3 hrc

/-- `lfk_check_bytes` satisfies `lfkCheckBytesSpec`. -/
public theorem lfk_check_bytes_wp (Γ : Env)
    (hWords : Γ.Has "lfk_check_words" lfkCheckWordsSpec) :
    ∀ xs m Q X, lfkCheckBytesSpec xs m Q X → Func.wp Γ lfk_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb, hcb, hwb, hQ⟩
  let wn := wb.length / 8
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp lfk_check_bytes_body
  wp_unfold
  refine ⟨fun _ => hret0, fun hp8_ok => ⟨fun _ => hret0, fun hc8_ok => ?_⟩⟩
  have hp8 := Common.toNat_mod8_of_and7 probLen hp8_ok
  have hc8 := Common.toNat_mod8_of_and7 certLen hc8_ok
  obtain ⟨pws, hpws, hpbEq⟩ := exists_words (pb.length / 8) pb (by omega)
  obtain ⟨cws, hcws, hcbEq⟩ := exists_words (cb.length / 8) cb (by omega)
  obtain ⟨wws, hwws, hwbEq⟩ := exists_words wn (wb.take (8 * wn))
    (by rw [List.length_take]; omega)
  have hm_sp := hm
  rw [Common.bytes_split_at workPtr wb (8 * wn) (by omega) (by omega)] at hm_sp
  have hm' : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆
      (bytes (workPtr + BitVec.ofNat 64 (8 * wn)) (wb.drop (8 * wn)) ⋆ R)) mem := by
    rw [array64_eq_bytes probPtr pws (by omega), array64_eq_bytes certPtr cws (by omega),
      array64_eq_bytes workPtr wws (by omega), hpbEq, hcbEq, hwbEq]
    framecalc using hm_sp
  refine ⟨fun r m' => ∃ wws' : List (BitVec 64), wws'.length = wn ∧
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆
        (bytes (workPtr + BitVec.ofNat 64 (8 * wn)) (wb.drop (8 * wn)) ⋆ R)) m' ∧
      (r.1 = 1#64 → LfkUnsatWitness pws),
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hWords _ mem _ X ⟨pws, cws, wws, _, hm',
      by change (probLen >>> (3 : Nat)).toNat = pws.length
         rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega,
      by change (certLen >>> (3 : Nat)).toNat = cws.length
         rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega,
      by change (workLen >>> (3 : Nat)).toNat = wws.length
         rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega,
      by omega, by omega, by omega,
      fun rc wws' m' hwl' hm_out hrc => ⟨wws', hwl'.trans hwws, hm_out, hrc⟩⟩
  · rintro ⟨rc, ⟨⟩⟩ m' ⟨wws', hwl', hm_out, hrc⟩
    wp_unfold
    let wb' := bytes64 wws' ++ wb.drop (8 * wn)
    have hlen_w : (bytes64 wws').length = 8 * wn := by rw [bytes64_length_eq, hwl']
    have hwb'len : wb'.length = wb.length := by simp [wb', hlen_w]; omega
    have hm_fin : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
      have hsp := Common.bytes_split_at workPtr wb' (8 * wn) (by omega) (by omega)
      have htk : wb'.take (8 * wn) = bytes64 wws' := by
        dsimp only [wb']; rw [← hlen_w, List.take_left]
      have hdr : wb'.drop (8 * wn) = wb.drop (8 * wn) := by
        dsimp only [wb']; rw [← hlen_w, List.drop_left]
      rw [hsp, htk, hdr]
      rw [array64_eq_bytes probPtr pws (by omega), array64_eq_bytes certPtr cws (by omega),
        array64_eq_bytes workPtr wws' (by omega), hpbEq, hcbEq] at hm_out
      framecalc using hm_out
    exact hQ rc wb' m' hwb'len hm_fin fun h1 => ⟨pws, hpbEq, hrc h1⟩

/-! ## 4. Verified Self-Contained Module (`lfkModule_ok`) -/

private theorem lfkModule_acyclic : lfkModule.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `lfkModule` (7 `LcnfC0BigNum` primitives + 10 `lfk_*` functions) is
well-formed and satisfies its contract in `lfkEnv` (`<= std3`, zero externs). -/
public theorem lfkModule_ok : ModuleOk lfkEnv lfkModule := by
  refine Module.moduleOk_of_checkAcyclic lfkModule_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wf
    · exact bn_copy_wf
    · exact bn_zero_wf
    · exact bn_cmp_fixed_wf
    · exact bn_cmp_wf
    · exact bn_add_wf
    · exact bn_mul_wf
    · exact lfk_add128_pair_wf
    · exact lfk_accum_hyp_i128_wf
    · exact lfk_check_eq_i128_wf
    · exact lfk_accum_i128_wf
    · exact lfk_bn_add_acc_wf
    · exact lfk_accum_hyp_bn_wf
    · exact lfk_check_eq_bn_wf
    · exact lfk_accum_bn_wf
    · exact lfk_check_words_wf
    · exact lfk_check_bytes_wf
  · simp only [lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wp lfkEnv
    · exact bn_copy_wp lfkEnv
    · exact bn_zero_wp lfkEnv
    · exact bn_cmp_fixed_wp lfkEnv
    · exact bn_cmp_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bn_add_wp lfkEnv (fun _ _ _ _ h => h)
    · exact bn_mul_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_add128_pair_wp lfkEnv
    · exact lfk_accum_hyp_i128_wp lfkEnv (fun _ _ _ _ h => h)
    · exact lfk_check_eq_i128_wp lfkEnv
    · exact lfk_accum_i128_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact lfk_bn_add_acc_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_accum_hyp_bn_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_eq_bn_wp lfkEnv (fun _ _ _ _ h => h)
    · exact lfk_accum_bn_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_words_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_bytes_wp lfkEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.Linarith
