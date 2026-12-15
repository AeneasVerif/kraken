/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
import LeanQbe.T.LeanLCNF.Runtime.Spec.Core
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_free_obj` (`Runtime.Proofs.Rt.lcnf_free_obj`)

Proves `lcnf_free_obj_wp` for `lcnf_free_obj.body` against `lcnfFreeObjSpec` (`Γ`-parametric,
`framecalc.check true`, `0` legacy or hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
open scoped LeanQbe.T.FC

/-! ## 1. Free-Object Layout Splitting & State Update Helpers -/

private def rtWithFreeSmall (st : RtC0State) (cls : Nat) (o : BitVec 64) : RtC0State :=
  { st with
    freeList := st.freeList.set cls o
    smallPools := fun i => if i = cls then o :: st.smallPools i else st.smallPools i
    freeListLen := by rw [List.length_set]; exact st.freeListLen }

private def rtWithFreeLarge (st : RtC0State) (o : BitVec 64) (bytes : Nat) : RtC0State :=
  { st with hdr := { st.hdr with s_large_free := o }, largeNodes := (o, bytes) :: st.largeNodes }

private def freeObjBody (o : BitVec 64) (bytes : Nat) (hdr : BitVec 64) : Mem 64 → Prop :=
  let tag := (hdr >>> 56).toNat
  if tag = arrayTag then fun m =>
    ∃ w16, w16.toNat ≤ 33554428 ∧ bytes = 24 + 8 * w16.toNat ∧
      (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m
  else if tag = sarrayTag then fun m =>
    ∃ w16, w16.toNat ≤ 268435455 ∧
      bytes = align8 (24 + ((hdr >>> 48).toNat % 128) * w16.toNat) ∧
      (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m
  else if tag = stringTag then fun m =>
    ∃ w16, w16.toNat ≤ 268435415 ∧ bytes = align8 (32 + w16.toNat) ∧
      (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m
  else if tag = mpzTag then fun m =>
    ∃ w8, (w8 &&& 4294967295#64).toNat ≤ 33554429 ∧
      bytes = 16 + 8 * (w8 &&& 4294967295#64).toNat ∧
      (cell64 (o + 8#64) w8 ⋆ region (o + 16#64) (bytes - 16)) m
  else fun m =>
    (hdr >>> 32 &&& 65535#64).toNat = bytes ∧ region (o + 8#64) (bytes - 8) m

private theorem freeObjLayout_to_cell_body {o : BitVec 64} {bytes : Nat} {hdr : BitVec 64}
    {m : Mem 64} (hm : freeObjLayout o bytes hdr m) :
    (cell64 o hdr ⋆ freeObjBody o bytes hdr) m := by
  have wrap : ∀ {P : BitVec 64 → Mem 64 → Prop} {φ1 φ2 : BitVec 64 → Prop},
      (∃ w, φ1 w ∧ φ2 w ∧ (cell64 o hdr ⋆ P w) m) →
      (cell64 o hdr ⋆ (fun m0 => ∃ w, φ1 w ∧ φ2 w ∧ P w m0)) m := by
    rintro P φ1 φ2 ⟨w, hw1, hw2, hmem⟩
    have h' : ((fun m0 => ∃ w, φ1 w ∧ φ2 w ∧ P w m0) ⋆ cell64 o hdr) m := by
      sep_frame hmem; exact fun _ hb => ⟨w, hw1, hw2, hb⟩
    fperm h'
  unfold freeObjLayout at hm; unfold freeObjBody
  split at hm
  · rename_i ht; simp only [ht, ↓reduceIte]
    rcases hm with ⟨w, hw1, hw2, hmem⟩
    exact wrap ⟨w, hw1, hw2, fperm!% hmem⟩
  · rename_i ht; simp only [ht, ↓reduceIte]
    split at hm
    · rename_i ht2; simp only [ht2, ↓reduceIte]
      rcases hm with ⟨w, hw1, hw2, hmem⟩
      exact wrap ⟨w, hw1, hw2, fperm!% hmem⟩
    · rename_i ht2; simp only [ht2, ↓reduceIte]
      split at hm
      · rename_i ht3; simp only [ht3, ↓reduceIte]
        rcases hm with ⟨w, hw1, hw2, hmem⟩
        exact wrap ⟨w, hw1, hw2, fperm!% hmem⟩
      · rename_i ht3; simp only [ht3, ↓reduceIte]
        split at hm
        · rename_i ht4; simp only [ht4, ↓reduceIte]
          rcases hm with ⟨w, hw1, hw2, hmem⟩
          exact wrap ⟨w, hw1, hw2, fperm!% hmem⟩
        · rename_i ht4; simp only [ht4, ↓reduceIte]
          have h' : ((fun m0 => (hdr >>> 32 &&& 65535#64).toNat = bytes ∧
              region (o + 8#64) (bytes - 8) m0) ⋆ cell64 o hdr) m := by
            sep_frame hm.2; exact fun _ hb => ⟨hm.1, hb⟩
          fperm h'

private theorem region_pop8_cell {a : BitVec 64} {n : Nat} (h8 : 8 ≤ n) (hfit : n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region a n ⋆ R) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ region (a + 8#64) (n - 8) ⋆ R) m := by
  rw [← region_merge_eq (a := a) (n1 := 8) (n2 := n - 8) (Nat.add_sub_of_le h8) hfit] at hm
  obtain ⟨m1, mR, rfl, hdR, h1, hR⟩ := sep_iff.mp hm
  obtain ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩ := sep_iff.mp h1
  obtain ⟨v, hv⟩ := region_to_cell64 h1a
  exact ⟨v, sep_iff.mpr ⟨_, mR, rfl, hdR, sep_iff.mpr ⟨_, _, rfl, hd1, hv, h1b⟩, hR⟩⟩

private theorem free_obj_tri_split_small {o w16 : BitVec 64} {bytes : Nat} {m : Mem 64}
    (hmax : bytes < rtMaxObjBytes)
    (hm : (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m)
    (h24 : 24 ≤ bytes) :
    ∃ v8 : BitVec 64, (cell64 (o + 8#64) v8 ⋆ region (o + 16#64) (bytes - 16)) m := by
  unfold rtMaxObjBytes at hmax
  rw [sep_assoc] at hm
  obtain ⟨m1, m23, rfl, hd, h1, h23⟩ := sep_iff.mp hm
  obtain ⟨v8, hv8⟩ := region_to_cell64 h1
  have h23' := sep_mono (fun _ hc => cell64_to_region hc) h23
  have hsub24 : 8 + (bytes - 24) = bytes - 16 := by
    rw [show (24 : Nat) = 16 + 8 from rfl, ← Nat.sub_sub,
      Nat.add_sub_of_le (Nat.le_sub_of_add_le h24)]
  rw [show o + 24#64 = o + 16#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
    region_merge_eq (a := o + 16#64) (n1 := 8) (n2 := bytes - 24) (n := bytes - 16)
      hsub24 (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.le_of_lt hmax) (by decide)))] at h23'
  exact ⟨v8, sep_iff.mpr ⟨m1, m23, rfl, hd, hv8, h23'⟩⟩

private theorem free_obj_tri_split_large {o w16 : BitVec 64} {bytes : Nat} {m : Mem 64}
    (hm : (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m) :
    ∃ v8 v16 : BitVec 64,
      ((cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16) ⋆ region (o + 24#64) (bytes - 24)) m := by
  obtain ⟨m12, m3, rfl, hd3, h12, h3⟩ := sep_iff.mp hm
  obtain ⟨m1, m2, rfl, hd12, h1, h2⟩ := sep_iff.mp h12
  obtain ⟨v8, hv8⟩ := region_to_cell64 h1
  exact ⟨v8, w16, sep_iff.mpr ⟨_, m3, rfl, hd3, sep_iff.mpr ⟨_, _, rfl, hd12, hv8, h2⟩, h3⟩⟩

private theorem freeObjBody_split_small {o hdr : BitVec 64} {bytes : Nat} {m : Mem 64}
    (hmin : rtMinObjBytes ≤ bytes) (hmax : bytes < rtMaxObjBytes)
    (hm : freeObjBody o bytes hdr m) :
    ∃ v8 : BitVec 64, (cell64 (o + 8#64) v8 ⋆ region (o + 16#64) (bytes - 16)) m := by
  unfold freeObjBody at hm; unfold rtMinObjBytes at hmin; unfold rtMaxObjBytes at hmax
  split at hm
  · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_small hmax hm (by omega)
  · split at hm
    · rcases hm with ⟨_, _, hby, hm⟩
      exact free_obj_tri_split_small hmax hm (by unfold align8 at hby; omega)
    · split at hm
      · rcases hm with ⟨_, _, hby, hm⟩
        exact free_obj_tri_split_small hmax hm (by unfold align8 at hby; omega)
      · split at hm
        · rcases hm with ⟨w8, _, _, hm⟩; exact ⟨w8, hm⟩
        · rcases hm with ⟨_, hm⟩
          obtain ⟨v8, hm1⟩ := region_pop8_cell (Nat.le_sub_of_add_le hmin)
            (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.le_of_lt hmax) (by decide)))
            (fperm!% hm : (_ ⋆ emp) m)
          exact ⟨v8, fperm!% hm1⟩

private theorem freeObjBody_split_large {o hdr : BitVec 64} {bytes : Nat} {m : Mem 64}
    (h24 : 24 ≤ bytes) (hmax : bytes ≤ 2 ^ 64) (hm : freeObjBody o bytes hdr m) :
    ∃ v8 v16 : BitVec 64,
      ((cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16) ⋆ region (o + 24#64) (bytes - 24)) m := by
  unfold freeObjBody at hm
  split at hm
  · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_large hm
  · split at hm
    · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_large hm
    · split at hm
      · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_large hm
      · split at hm
        · rcases hm with ⟨w8, _, _, hm⟩
          obtain ⟨v16, hm1⟩ := region_pop8_cell (Nat.le_sub_of_add_le h24)
            (Nat.le_trans (Nat.sub_le _ _) hmax)
            (fperm!% hm : (region (o + 16#64) (bytes - 16) ⋆ _) m)
          exact ⟨w8, v16, fperm!% hm1⟩
        · rcases hm with ⟨_, hm⟩
          obtain ⟨v8, hm0⟩ := region_pop8_cell
            (Nat.le_sub_of_add_le (Nat.le_trans (by decide) h24))
            (Nat.le_trans (Nat.sub_le _ _) hmax) (fperm!% hm : (_ ⋆ emp) m)
          obtain ⟨v16, hm1⟩ := region_pop8_cell (Nat.le_sub_of_add_le h24)
            (Nat.le_trans (Nat.sub_le _ _) hmax)
            (fperm!% hm0 : (region (o + 16#64) (bytes - 16) ⋆ _) m)
          exact ⟨v8, v16, fperm!% hm1⟩

private theorem bv64_shr3_eq {bytes : Nat} (hb : bytes < 2 ^ 64) :
    BitVec.ofNat 64 bytes >>> (3 : BitVec 64) = BitVec.ofNat 64 (bytes / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem tag_bv_eq {hdr : BitVec 64} {n : Nat}
    (ht : (hdr >>> 56).toNat = n) (hn : n < 2 ^ 64) : hdr >>> 56 = BitVec.ofNat 64 n := by wnf_omega

private theorem tag_ne_of_bv_eq {hdr : BitVec 64} {n : Nat}
    (hne : (hdr >>> 56).toNat ≠ n) (hn : n < 2 ^ 64)
    (heq : hdr >>> 56 = BitVec.ofNat 64 n) : False := by wnf_omega

private theorem free_sarray_szEq {hdr w16 : BitVec 64} {bytes : Nat}
    (hw : w16.toNat ≤ 268435455)
    (hby : bytes = align8 (24 + ((hdr >>> 48).toNat % 128) * w16.toNat)) :
    (24#64 + (hdr >>> BitVec.signExtend 64 48#32 &&& 127#64) * w16 + 7#64 &&&
      18446744073709551608#64) = BitVec.ofNat 64 bytes := by
  have hmask : (hdr >>> BitVec.signExtend 64 48#32 &&& 127#64) =
      BitVec.ofNat 64 ((hdr >>> 48).toNat % 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [show BitVec.signExtend 64 48#32 = 48#64 from by decide, BitVec.toNat_and,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 127 < 2 ^ 64),
      show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp [BitVec.toNat_ushiftRight]; omega
  have hle : ((hdr >>> 48).toNat % 128) * w16.toNat ≤ 127 * 268435455 :=
    Nat.mul_le_mul (by omega) hw
  rw [hmask, show 24#64 + BitVec.ofNat 64 ((hdr >>> 48).toNat % 128) * w16 =
    BitVec.ofNat 64 (24 + (hdr >>> 48).toNat % 128 * w16.toNat) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]]
  simpa [hby] using
    bv64_align8_ofNat (n := 24 + (hdr >>> 48).toNat % 128 * w16.toNat) (by omega)

private theorem free_mpz_szEq {w8 : BitVec 64} {bytes : Nat} (_hlt : bytes < 2 ^ 64)
    (hby : bytes = 16 + 8 * (w8 &&& 4294967295#64).toNat) :
    16#64 + 8#64 * (w8 &&& 4294967295#64) = BitVec.ofNat 64 bytes := by wnf_omega

/-! ## 2. `lcnf_free_obj_wp` -/

section
attribute [local framecalc →] freeObjLayout_to_cell_body

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_free_obj`. -/
public theorem lcnf_free_obj_wp (Γ : Env) :
    ∀ (xs : Tup Val lcnf_free_obj.as) (m : Mem 64) (Q : Post lcnf_free_obj.rs) (X : XPost),
    lcnfFreeObjSpec xs m Q X → Func.wp Γ lcnf_free_obj.body xs m Q X := by
  dsimp [lcnf_free_obj]
  rintro ⟨rt, o, ⟨⟩⟩ m Q X hspec
  dsimp [Func.wp, lcnf_free_obj_body]
  dsimp [lcnfFreeObjSpec] at hspec
  split at hspec
  · rcases hspec with ⟨st, R, hm, hQ⟩
    sym =>
      fsteps
      all_goals ftactic =>
        first | exact hQ | (exfalso; c0_grind)
  · rcases hspec with ⟨st, hdr, bytes, R, hoNz, hoAl, hmin, hmax, hmod, hm, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
          (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m') ?_ ?_
        · intro _ () m1 hm1
          refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) ?_
          intro _J0 _hJ0
          sym =>
            fsteps_nogrp
            ftactic =>
              exfalso; unfold rtMaxObjBytes at hmax
              have h7 : (BitVec.ofNat 64 bytes &&& 7#64) = 0#64 :=
                bv_and7_eq_zero_of_mod8 (by simp [hmod])
              c0_grind
            ftactic =>
              exfalso
              unfold rtMinObjBytes at hmin; unfold rtMaxObjBytes at hmax
              have : bytes < 2 ^ 64 := by omega
              c0_grind
            ftactic =>
              exfalso
              unfold rtMaxObjBytes at hmax
              have : bytes < 2 ^ 64 := by omega
              c0_grind
            ftactic =>
              rename_i mZero hmZero
              refine wp_join_state0
                (fun (stTmp : RtC0State) (m2 : Mem 64) =>
                  stTmp.PreservesMeta st ∧ stTmp.rem = st.rem ∧ stTmp.workBuf = st.workBuf ∧
                  (rtC0Inv rt stTmp ⋆ R) m2) ?_ ?_
              · intro _ stTmp m2 ⟨hMeta, hRem, hWb, hmem⟩
                have hmF := rtC0Inv_focus_hdr hmem
                clear hmem
                sym =>
                  fsteps
                  ftactic =>
                    rename_i mEnd hmEnd
                    refine hQ { stTmp with hdr := { stTmp.hdr with
                        s_st_frees := stTmp.hdr.s_st_frees + 1#64
                        s_st_live := stTmp.hdr.s_st_live - 1#64 } } mEnd
                      (by simp only [RtC0State.PreservesMeta] at hMeta ⊢; exact hMeta) hRem hWb ?_
                    simp only [toRtHdrRec_set_s_st_frees, toRtHdrRec_set_s_st_live] at hmEnd
                    exact rtC0Inv_withHdr_rec (st := stTmp) (hm := by fperm hmEnd)
              · intro Jepi hJepi
                have hBody :
                    (freeObjBody o bytes hdr ⋆ (cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R)) mZero := by
                  fperm hmZero
                clear hmZero
                have hb : bytes < 2 ^ 64 := by unfold rtMaxObjBytes at hmax; omega
                by_cases hsmall : bytes / 8 < 64
                · obtain ⟨v8, hmSm0⟩ :=
                    sep_extract_ex (fun _ => freeObjBody_split_small hmin hmax) hBody
                  change ((cell64 (o + 8#64) v8 ⋆ region (o + 16#64) (bytes - 16)) ⋆
                    (cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R)) mZero at hmSm0
                  let R_sm : Mem 64 → Prop :=
                    array64 rt st.extraArgs ⋆
                    array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
                    LcnfC0Rt.At rt st.hdr ⋆ array64 st.hdr.s_work st.workBuf ⋆
                    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                    largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                    region st.hdr.s_cur st.rem ⋆ cell64 o 0#64 ⋆
                    region (o + 16#64) (bytes - 16) ⋆ R
                  have hmSm : (cell64 (o + 8#64) v8 ⋆ array64 (rt + 33024#64) st.freeList ⋆
                      R_sm) mZero := by dsimp only [R_sm]; unfold rtC0Inv at hmSm0; fperm hmSm0
                  clear hBody hmSm0
                  have hcls2 : 2 ≤ bytes / 8 := by unfold rtMinObjBytes at hmin; omega
                  have hflLen : st.freeList.length = rtNumClasses := st.freeListLen
                  have hclsLtN : bytes / 8 < rtNumClasses := by unfold rtNumClasses; omega
                  have hlen : bytes / 8 < st.freeList.length := by rw [hflLen]; exact hclsLtN
                  have hclsBv : BitVec.ofNat 64 bytes >>> (3 : BitVec 64) =
                      BitVec.ofNat 64 (bytes / 8) := bv64_shr3_eq hb
                  have hclsNat : (BitVec.ofNat 64 bytes >>> (3 : BitVec 64)).toNat = bytes / 8 := by
                    rw [hclsBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hgetOld :
                      st.freeList.getD (bytes / 8) 0#64 = st.freeList[bytes / 8]'hlen := by
                    simp [List.getD_eq_getElem?_getD, hlen]
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i mSmEnd pk hpk _ hmSmEnd
                      subst hpk
                      refine hJepi (rtWithFreeSmall st (bytes / 8) o) mSmEnd
                        ⟨preservesMeta_refl st, rfl, rfl, ?_⟩
                      have hidxEq :
                          (BitVec.ofNat 64 bytes >>> (OfNat.ofNat 3 : Nat) * 8#64).toNat / 8 =
                          bytes / 8 := by
                        change (BitVec.ofNat 64 bytes >>> (3 : BitVec 64) * 8#64).toNat / 8 =
                          bytes / 8
                        rw [hclsBv]
                        exact (RtCommon.u64_mul8_div8 (by wnf_omega)).trans (by wnf_omega)
                      simp only [hidxEq] at hmSmEnd
                      have hmIn : (((region o 8 ⋆ cell64 (o + 8#64) (st.freeList[bytes / 8]'hlen)) ⋆
                          region (o + 16#64) (8 * (bytes / 8) - 16)) ⋆
                          (smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                            (rtCore rt st (st.freeList.set (bytes / 8) o) st.hdr ⋆
                              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                              region st.hdr.s_cur st.rem ⋆ R))) mSmEnd := by
                        have h0 : (cell64 o 0#64 ⋆
                            (cell64 (o + 8#64) (st.freeList[bytes / 8]'hlen) ⋆
                              region (o + 16#64) (bytes - 16) ⋆
                              smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                              rtCore rt st (st.freeList.set (bytes / 8) o) st.hdr ⋆
                              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                              region st.hdr.s_cur st.rem ⋆ R)) mSmEnd := by
                          dsimp only [R_sm] at hmSmEnd; rw [← largeFreeList_eq] at hmSmEnd
                          unfold rtCore; fperm hmSmEnd
                        have h1 : (region o 8 ⋆
                            (cell64 (o + 8#64) (st.freeList[bytes / 8]'hlen) ⋆
                              region (o + 16#64) (bytes - 16) ⋆
                              smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                              rtCore rt st (st.freeList.set (bytes / 8) o) st.hdr ⋆
                              largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                              region st.hdr.s_cur st.rem ⋆ R)) mSmEnd := by
                          sep_frame h0
                          exact fun _ hx => cell64_to_region hx
                        rw [align8_div8_mul8 hmod]; fperm h1
                      have hre := smallPoolsAt_push_head (pools' :=
                          (rtWithFreeSmall st (bytes / 8) o).smallPools)
                        hflLen hclsLtN hcls2 hoNz hoAl hgetOld
                        (list_getD_set_self st.freeList o 0#64 hlen)
                        (by simp [rtWithFreeSmall])
                        (fun i hi => list_getD_set_ne hi.symm)
                        (fun i hi => by simp [rtWithFreeSmall, hi]) hmIn
                      unfold rtC0Inv rtWithFreeSmall
                      fperm [rtCore] hre
                · have h512 : 512 ≤ bytes := by omega
                  obtain ⟨v8, hspLg0⟩ :=
                    sep_extract_ex (fun _ => freeObjBody_split_large (by omega) (by omega)) hBody
                  obtain ⟨v16, hspLg⟩ := sep_ex_l.mp hspLg0
                  change (((cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16) ⋆
                    region (o + 24#64) (bytes - 24)) ⋆
                    (cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R)) mZero at hspLg
                  clear hBody hspLg0
                  have hOldHd : st.hdr.s_large_free = largeSegNext 0#64 st.largeNodes := by
                    have hlg0 : (largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                        (rtCore rt st st.freeList st.hdr ⋆
                          smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                          region st.hdr.s_cur st.rem ⋆ cell64 o 0#64 ⋆
                          cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16 ⋆
                          region (o + 24#64) (bytes - 24) ⋆ R)) mZero := by
                      fperm! [rtC0Inv, rtCore] hspLg
                    exact sep_extract_pure (fun _ => largeSeg_hd_eq_next) hlg0
                  let R_lgBase : Mem 64 → Prop :=
                    rtNonHdrRest rt st ⋆ cell64 o 0#64 ⋆ region (o + 24#64) (bytes - 24) ⋆ R
                  have hmLg : (LcnfC0Rt.At rt st.hdr ⋆ cell64 (o + 8#64) v8 ⋆
                      cell64 (o + 16#64) v16 ⋆ R_lgBase) mZero := by
                    rw [rtC0Inv_eq_hdr_rest] at hspLg
                    dsimp only [R_lgBase]; fperm hspLg
                  clear hspLg
                  have hclsBv : BitVec.ofNat 64 bytes >>> (3 : BitVec 64) =
                      BitVec.ofNat 64 (bytes / 8) := bv64_shr3_eq hb
                  have hclsNat : (BitVec.ofNat 64 bytes >>> (OfNat.ofNat 3 : Nat)).toNat =
                      bytes / 8 := by
                    change (BitVec.ofNat 64 bytes >>> (3 : BitVec 64)).toNat = bytes / 8
                    rw [hclsBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i mLgEnd hmLgEnd
                      refine hJepi (rtWithFreeLarge st o bytes) mLgEnd
                        ⟨by simp [rtWithFreeLarge, RtC0State.PreservesMeta], rfl, rfl, ?_⟩
                      simp only [toRtHdrRec_set_s_large_free] at hmLgEnd
                      have hmLgEnd' : (LcnfC0Rt.At rt { st.hdr with s_large_free := o } ⋆
                          (cell64 (o + 8#64) st.hdr.s_large_free ⋆
                            (cell64 (o + 16#64) (BitVec.ofNat 64 bytes) ⋆ R_lgBase))) mLgEnd := by
                        rw [LcnfC0Rt_At_eq_RtHdrRec_At]; exact hmLgEnd
                      let R_lg : Mem 64 → Prop :=
                        rtCore rt st st.freeList { st.hdr with s_large_free := o } ⋆
                        smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                        region st.hdr.s_cur st.rem ⋆ R
                      have hmNode : ((largeFreeNode bytes o st.hdr.s_large_free ⋆
                          largeFreeList st.hdr.s_large_free st.largeNodes) ⋆ R_lg) mLgEnd := by
                        have h0 : (cell64 o 0#64 ⋆
                            (cell64 (o + 8#64) st.hdr.s_large_free ⋆
                              cell64 (o + 16#64) (BitVec.ofNat 64 bytes) ⋆
                              region (o + 24#64) (bytes - 24) ⋆
                              largeFreeList st.hdr.s_large_free st.largeNodes ⋆ R_lg)) mLgEnd := by
                          dsimp only [R_lgBase] at hmLgEnd'; unfold rtNonHdrRest at hmLgEnd'
                          unfold R_lg rtCore; fperm hmLgEnd'
                        have h1 : (region o 8 ⋆
                            (cell64 (o + 8#64) st.hdr.s_large_free ⋆
                              cell64 (o + 16#64) (BitVec.ofNat 64 bytes) ⋆
                              region (o + 24#64) (bytes - 24) ⋆
                              largeFreeList st.hdr.s_large_free st.largeNodes ⋆ R_lg)) mLgEnd := by
                          sep_frame h0
                          exact fun _ hx => cell64_to_region hx
                        unfold largeFreeNode; fperm h1
                      have hlg : (largeFreeList o ((o, bytes) :: st.largeNodes) ⋆ R_lg) mLgEnd := by
                        sep_frame hmNode
                        intro _ hx
                        rw [largeFreeList_eq, largeSeg.eq_2]
                        exact ⟨rfl, hoNz, hoAl, h512, hmax, hmod, hOldHd ▸ hx⟩
                      unfold rtC0Inv rtWithFreeLarge
                      change (array64 rt st.extraArgs ⋆
                        array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
                        array64 (rt + 33024#64) st.freeList ⋆
                        LcnfC0Rt.At rt { st.hdr with s_large_free := o } ⋆
                        array64 st.hdr.s_work st.workBuf ⋆
                        smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                        largeFreeList o ((o, bytes) :: st.largeNodes) ⋆
                        region st.hdr.s_cur st.rem ⋆ R) mLgEnd
                      dsimp only [R_lg] at hlg; unfold rtCore at hlg; fperm hlg
        · intro Jsw hJsw
          rename_i hmOuter
          clear hmOuter
          have hFinish := hJsw () m hm
          by_cases ht246 : (hdr >>> 56).toNat = arrayTag
          · have hTag := tag_bv_eq ht246 (by decide)
            unfold freeObjLayout at hm; rw [ite_eq_left ht246] at hm
            obtain ⟨w16, _, hby, h1⟩ := sep_mid_exists_pure hm
            have hm1 : (cell64 (o + 16#64) w16 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                region (o + 8#64) 8 ⋆ region (o + 24#64) (bytes - 24) ⋆ R)) m := by fperm h1
            clear hm h1
            sym =>
              fsteps_nogrp
              all_goals ftactic =>
                first
                  | (have hby24 : 24#64 + 8#64 * w16 = BitVec.ofNat 64 bytes := by wnf_omega
                     rw [hby24]; exact hFinish)
                  | (exfalso; first | exact absurd hTag (by assumption) | omega)
          · sym =>
              fsteps_nogrp
              ftactic => exfalso; exact tag_ne_of_bv_eq ht246 (by decide) (by assumption)
              ftactic =>
                refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
                  (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m')
                  (fun _ () m' h => hJsw () m' h) ?_
                intro Jsw hJsw
                have hFinish := hJsw () m hm
                by_cases ht248 : (hdr >>> 56).toNat = sarrayTag
                · have hTag := tag_bv_eq ht248 (by decide)
                  unfold freeObjLayout at hm
                  rw [ite_eq_right ht246, ite_eq_left ht248] at hm
                  obtain ⟨w16, hw1, hby, h1⟩ := sep_mid_exists_pure hm
                  have hm1 : (cell64 (o + 16#64) w16 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                      region (o + 8#64) 8 ⋆ region (o + 24#64) (bytes - 24) ⋆ R)) m := by fperm h1
                  clear hm h1
                  sym =>
                    fsteps_nogrp
                    all_goals ftactic =>
                      first
                        | (rw [show (hdr >>> OfNat.ofNat 48 : BitVec 64) =
                              hdr >>> BitVec.signExtend 64 48#32 from rfl,
                            free_sarray_szEq hw1 hby]
                           exact hFinish)
                        | (exfalso; first | exact absurd hTag (by assumption) | omega)
                · sym =>
                    fsteps_nogrp
                    ftactic => exfalso; exact tag_ne_of_bv_eq ht248 (by decide) (by assumption)
                    ftactic =>
                      refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
                        (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m')
                        (fun _ () m' h => hJsw () m' h) ?_
                      intro Jsw hJsw
                      have hFinish := hJsw () m hm
                      by_cases ht249 : (hdr >>> 56).toNat = stringTag
                      · have hTag := tag_bv_eq ht249 (by decide)
                        unfold freeObjLayout at hm
                        rw [ite_eq_right ht246, ite_eq_right ht248, ite_eq_left ht249] at hm
                        obtain ⟨w16, _, hby, h1⟩ := sep_mid_exists_pure hm
                        have hm1 : (cell64 (o + 16#64) w16 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                            region (o + 8#64) 8 ⋆ region (o + 24#64) (bytes - 24) ⋆ R)) m := by
                          fperm h1
                        clear hm h1
                        sym =>
                          fsteps_nogrp
                          all_goals ftactic =>
                            first
                              | (rw [show 32#64 + w16 =
                                     BitVec.ofNat 64 (32 + w16.toNat) by wnf_omega,
                                  show (18446744073709551608#64 : BitVec 64) = ~~~7#64 from
                                    by decide,
                                  bv64_align8_ofNat (by omega), ← hby]
                                 exact hFinish)
                              | (exfalso; first | exact absurd hTag (by assumption) | omega)
                      · sym =>
                          fsteps_nogrp
                          ftactic =>
                            exfalso; exact tag_ne_of_bv_eq ht249 (by decide) (by assumption)
                          ftactic =>
                            refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
                              (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m')
                              (fun _ () m' h => hJsw () m' h) ?_
                            intro Jsw hJsw
                            have hFinish := hJsw () m hm
                            by_cases ht250 : (hdr >>> 56).toNat = mpzTag
                            · have hTag := tag_bv_eq ht250 (by decide)
                              unfold freeObjLayout at hm
                              rw [ite_eq_right ht246, ite_eq_right ht248, ite_eq_right ht249,
                                ite_eq_left ht250] at hm
                              obtain ⟨w8, _, hby, h1⟩ := sep_mid_exists_pure hm
                              have hm1 : (cell64 (o + 8#64) w8 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                                  region (o + 16#64) (bytes - 16) ⋆ R)) m := by fperm h1
                              clear hm h1
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic =>
                                  first
                                    | (rw [free_mpz_szEq
                                         (by unfold rtMaxObjBytes at hmax; omega) hby]
                                       exact hFinish)
                                    | (exfalso; first | exact absurd hTag (by assumption) | omega)
                            · unfold freeObjLayout at hm
                              rw [ite_eq_right ht246, ite_eq_right ht248, ite_eq_right ht249,
                                ite_eq_right ht250] at hm
                              have hby : (hdr >>> 32 &&& 65535#64).toNat = bytes := by
                                have hm' : ((fun m => (hdr >>> 32 &&& 65535#64).toNat = bytes ∧
                                    (cell64 o hdr ⋆ region (o + 8#64) (bytes - 8)) m) ⋆
                                    (rtC0Inv rt st ⋆ R)) m := by fperm hm
                                exact (sep_pure_l.mp hm').1
                              sym =>
                                fsteps_nogrp
                                all_goals ftactic =>
                                  first
                                    | (rw [show (hdr >>> 32 &&& 65535#64) = BitVec.ofNat 64 bytes by
                                         unfold rtMaxObjBytes at hmax; wnf_omega]
                                       exact hFinish)
                                    | (exfalso
                                       exact tag_ne_of_bv_eq ht250 (by decide) (by assumption))

end

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
