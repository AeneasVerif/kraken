/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.L1Helpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtAccessors
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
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
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open scoped LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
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
  unfold freeObjLayout at hm; unfold freeObjBody
  by_cases ht : (hdr >>> 56).toNat = arrayTag
  · simp only [ht, ↓reduceIte] at hm ⊢
    rcases hm with ⟨w, hw1, hw2, hmem⟩
    exact sep_mono_r (fun _ hb => ⟨w, hw1, hw2, hb⟩) (by framecalc using hmem)
  · simp only [ht, ↓reduceIte] at hm ⊢
    by_cases ht2 : (hdr >>> 56).toNat = sarrayTag
    · simp only [ht2, ↓reduceIte] at hm ⊢
      rcases hm with ⟨w, hw1, hw2, hmem⟩
      exact sep_mono_r (fun _ hb => ⟨w, hw1, hw2, hb⟩) (by framecalc using hmem)
    · simp only [ht2, ↓reduceIte] at hm ⊢
      by_cases ht3 : (hdr >>> 56).toNat = stringTag
      · simp only [ht3, ↓reduceIte] at hm ⊢
        rcases hm with ⟨w, hw1, hw2, hmem⟩
        exact sep_mono_r (fun _ hb => ⟨w, hw1, hw2, hb⟩) (by framecalc using hmem)
      · simp only [ht3, ↓reduceIte] at hm ⊢
        by_cases ht4 : (hdr >>> 56).toNat = mpzTag
        · simp only [ht4, ↓reduceIte] at hm ⊢
          rcases hm with ⟨w, hw1, hw2, hmem⟩
          exact sep_mono_r (fun _ hb => ⟨w, hw1, hw2, hb⟩) (by framecalc using hmem)
        · simp only [ht4, ↓reduceIte] at hm ⊢
          exact sep_mono_r (fun _ hb => ⟨hm.1, hb⟩) hm.2

private theorem free_obj_tri_split_small {o w16 : BitVec 64} {bytes : Nat} {m : Mem 64}
    (hmax : bytes < rtMaxObjBytes)
    (hm : (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m)
    (h24 : 24 ≤ bytes) :
    ∃ v8 : BitVec 64, (cell64 (o + 8#64) v8 ⋆ region (o + 16#64) (bytes - 16)) m := by
  unfold rtMaxObjBytes at hmax; framecalc

private theorem free_obj_tri_split_large {o w16 : BitVec 64} {bytes : Nat} {m : Mem 64}
    (hm : (region (o + 8#64) 8 ⋆ cell64 (o + 16#64) w16 ⋆ region (o + 24#64) (bytes - 24)) m) :
    ∃ v8 v16 : BitVec 64,
      ((cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16) ⋆ region (o + 24#64) (bytes - 24)) m := by
  framecalc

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
        · rcases hm with ⟨_, hm⟩; framecalc

private theorem freeObjBody_split_large {o hdr : BitVec 64} {bytes : Nat} {m : Mem 64}
    (h24 : 24 ≤ bytes) (hmax : bytes < rtMaxObjBytes) (hm : freeObjBody o bytes hdr m) :
    ∃ v8 v16 : BitVec 64,
      ((cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16) ⋆ region (o + 24#64) (bytes - 24)) m := by
  unfold freeObjBody at hm; unfold rtMaxObjBytes at hmax
  split at hm
  · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_large hm
  · split at hm
    · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_large hm
    · split at hm
      · rcases hm with ⟨_, _, _, hm⟩; exact free_obj_tri_split_large hm
      · split at hm
        · rcases hm with ⟨w8, _, _, hm⟩; framecalc
        · rcases hm with ⟨_, hm⟩; framecalc

private theorem tag_bv_eq {hdr : BitVec 64} {n : Nat}
    (ht : (hdr >>> 56).toNat = n) (hn : n < 2 ^ 64) : hdr >>> 56 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact ht)

private theorem tag_ne_of_bv_eq {hdr : BitVec 64} {n : Nat}
    (hne : (hdr >>> 56).toNat ≠ n) (hn : n < 2 ^ 64)
    (heq : hdr >>> 56 = BitVec.ofNat 64 n) : False :=
  hne (by rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])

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
    simp [BitVec.toNat_ushiftRight]
  have hle : ((hdr >>> 48).toNat % 128) * w16.toNat ≤ 127 * 268435455 :=
    Nat.mul_le_mul (by omega) hw
  rw [hmask, show 24#64 + BitVec.ofNat 64 ((hdr >>> 48).toNat % 128) * w16 =
    BitVec.ofNat 64 (24 + (hdr >>> 48).toNat % 128 * w16.toNat) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]]
  simpa [hby] using
    bv64_align8_ofNat (n := 24 + (hdr >>> 48).toNat % 128 * w16.toNat) (by omega)

private theorem free_mpz_szEq {w8 : BitVec 64} {bytes : Nat} (hlt : bytes < 2 ^ 64)
    (hby : bytes = 16 + 8 * (w8 &&& 4294967295#64).toNat) :
    16#64 + 8#64 * (w8 &&& 4294967295#64) = BitVec.ofNat 64 bytes := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (w8 &&& 4294967295#64).toNat = w8.toNat &&& 4294967295 := rfl
  have h8m : (8 : Nat) % 2 ^ 64 = 8 := rfl
  have h16m : (16 : Nat) % 2 ^ 64 = 16 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h8m, h16m, hmask,
    Nat.mod_eq_of_lt hlt]
  omega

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
  · rcases hspec with ⟨st, R, hm, hQ⟩; c0_hsteps; exact hQ
  · rcases hspec with ⟨st, hdr, bytes, R, hoNz, hoAl, hmin, hmax, hmod, hm, hQ⟩
    have hm0 : (cell64 o hdr ⋆ (rtC0Inv rt st ⋆ freeObjBody o bytes hdr ⋆ R)) m := by
      framecalc using hm
    c0_hsteps_nogrp
    · refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
        (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m') ?_ ?_
      · intro _ () m1 hm1
        refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) ?_
        intro _J0 _hJ0
        have hm0' : (cell64 o hdr ⋆ (rtC0Inv rt st ⋆ freeObjBody o bytes hdr ⋆ R)) m1 := by
          framecalc using hm1
        c0_hsteps_nogrp
        · exfalso; unfold rtMaxObjBytes at hmax
          exact hc (bv_and7_eq_zero_of_mod8 (by simp [hmod]))
        · exfalso; unfold rtMinObjBytes rtMaxObjBytes at *
          simp only [Nat.mod_eq_of_lt (by omega : bytes < 2 ^ 64)] at hc; omega
        · exfalso; unfold rtMaxObjBytes at *
          simp only [Nat.mod_eq_of_lt (by omega : bytes < 2 ^ 64)] at hc; omega
        refine wp_join_state0
          (fun (stTmp : RtC0State) (m2 : Mem 64) =>
            stTmp.PreservesMeta st ∧ stTmp.rem = st.rem ∧ stTmp.workBuf = st.workBuf ∧
            (rtC0Inv rt stTmp ⋆ R) m2) ?_ ?_
        · intro _ stTmp m2 ⟨hMeta, hRem, hWb, hmem⟩
          unfold rtC0Inv at hmem; c0_hsteps
          refine hQ { stTmp with hdr := { stTmp.hdr with
              s_st_frees := stTmp.hdr.s_st_frees + 1#64
              s_st_live := stTmp.hdr.s_st_live - 1#64 } } _
            (by state_frame; all_goals exact ‹_›) hRem hWb ?_
          unfold rtC0Inv; exact sep_cast ‹_› (by ac_rfl)
        · intro Jepi hJepi
          have hBody : (freeObjBody o bytes hdr ⋆ (cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R)) _ :=
            sep_cast ‹_› (by ac_rfl)
          have hb : bytes < 2 ^ 64 := by unfold rtMaxObjBytes at hmax; omega
          by_cases hsmall : bytes / 8 < 64
          · obtain ⟨v8, hmSm0⟩ :=
              sep_ex_l.mp (sep_mono (fun _ hB => freeObjBody_split_small hmin hmax hB) hBody)
            change ((cell64 (o + 8#64) v8 ⋆ region (o + 16#64) (bytes - 16)) ⋆
              (cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R)) _ at hmSm0
            have hmSm : (cell64 (o + 8#64) v8 ⋆ region (o + 16#64) (bytes - 16) ⋆
                cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R) _ :=
              sep_cast hmSm0 (by ac_rfl)
            unfold rtC0Inv at hmSm
            have hclsLt : (BitVec.ofNat 64 bytes >>> 3).ult 64#64 = true := by
              simp [BitVec.ult, Nat.shiftRight_eq_div_pow]; exact hsmall
            have hcls2 : 2 ≤ bytes / 8 := by unfold rtMinObjBytes at hmin; omega
            have hflLen : st.freeList.length = rtNumClasses := st.freeListLen
            have hclsLtN : bytes / 8 < rtNumClasses := by unfold rtNumClasses; omega
            have hlen : bytes / 8 < st.freeList.length := by rw [hflLen]; exact hclsLtN
            have hidxNat : (BitVec.ofNat 64 bytes >>> 3).toNat = bytes / 8 :=
              bv64_shr3_toNat bytes hb
            have hclsBv : BitVec.ofNat 64 bytes >>> (OfNat.ofNat 3 : BitVec 64) =
                BitVec.ofNat 64 (bytes / 8) := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            have hclsBvNat : BitVec.ofNat 64 bytes >>> (3 : Nat) =
                BitVec.ofNat 64 (bytes / 8) := by
              apply BitVec.eq_of_toNat_eq
              simp [Nat.shiftRight_eq_div_pow]
            have hflLt : (BitVec.ofNat 64 (bytes / 8)).toNat < st.freeList.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen
            have hgetOld : st.freeList.getD (bytes / 8) 0#64 = st.freeList[bytes / 8]'hlen := by
              simp [List.getD_eq_getElem?_getD, hlen]
            (try dsimp only [rtCore] at *); c0_hsteps
            · try rw [hclsBv]
              try rw [hclsBvNat]
              (try dsimp only [rtCore] at *); c0_hsteps
              refine hJepi (rtWithFreeSmall st (bytes / 8) o) m ⟨by state_frame, rfl, rfl, ?_⟩
              have hmIn : (((region o 8 ⋆ cell64 (o + 8#64) (st.freeList[bytes / 8]'hlen)) ⋆
                  region (o + 16#64) (8 * (bytes / 8) - 16)) ⋆
                  (smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                    (rtCore rt st (st.freeList.set (bytes / 8) o) st.hdr ⋆
                      largeFreeList st.hdr.s_large_free st.largeNodes ⋆
                      region st.hdr.s_cur st.rem ⋆ R))) m := by
                rw [align8_div8_mul8 hmod]; unfold largeFreeList rtCore at *
                framecalc using hm
              have hre := smallPoolsAt_push_head (pools' :=
                  (rtWithFreeSmall st (bytes / 8) o).smallPools)
                hflLen hclsLtN hcls2 hoNz hoAl hgetOld
                (list_getD_set_self st.freeList o 0#64 hlen)
                (by simp [rtWithFreeSmall])
                (fun i hi => list_getD_set_ne hi.symm)
                (fun i hi => by simp [rtWithFreeSmall, hi]) hmIn
              unfold rtC0Inv rtWithFreeSmall
              exact sep_cast hre (by unfold rtCore; ac_rfl)
            · exfalso
              rw [Nat.mod_eq_of_lt hb, show (64 : Nat) % 2 ^ 64 = 64 from rfl,
                show (2 : Nat) ^ (OfNat.ofNat 3 : Nat) = 8 from rfl] at hc; omega
          · have h512 : 512 ≤ bytes := by omega
            obtain ⟨v8, hspLg0⟩ := sep_ex_l.mp
              (sep_mono (fun _ hB => freeObjBody_split_large (by omega) hmax hB) hBody)
            obtain ⟨v16, hspLg⟩ := sep_ex_l.mp hspLg0
            change (((cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16) ⋆
              region (o + 24#64) (bytes - 24)) ⋆
              (cell64 o 0#64 ⋆ rtC0Inv rt st ⋆ R)) _ at hspLg
            unfold rtC0Inv at hspLg
            have hmLg : (largeSeg st.hdr.s_large_free 0#64 st.largeNodes ⋆
                (cell64 (o + 8#64) v8 ⋆ cell64 (o + 16#64) v16 ⋆
                  region (o + 24#64) (bytes - 24) ⋆ cell64 o 0#64 ⋆
                  rtCore rt st st.freeList st.hdr ⋆
                  smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                  region st.hdr.s_cur st.rem ⋆ R)) m := by
              unfold rtCore largeFreeList at *; framecalc using hspLg
            have hOldHd : st.hdr.s_large_free = largeSegNext 0#64 st.largeNodes :=
              (sep_pure_l.mp (sep_mono
                (P' := fun _ => st.hdr.s_large_free = largeSegNext 0#64 st.largeNodes ∧ True)
                (fun _ h => ⟨largeSeg_hd_eq_next h, trivial⟩) hmLg)).1
            have hnotSmall : (BitVec.ofNat 64 bytes >>> 3).ult 64#64 = false := by
              simp [BitVec.ult, Nat.shiftRight_eq_div_pow]; omega
            (try dsimp only [rtCore] at *); c0_hsteps
            · exfalso
              rw [Nat.mod_eq_of_lt hb, show (64 : Nat) % 2 ^ 64 = 64 from rfl,
                show (2 : Nat) ^ (OfNat.ofNat 3 : Nat) = 8 from rfl] at hc; omega
            · refine hJepi (rtWithFreeLarge st o bytes) _ ⟨by state_frame, rfl, rfl, ?_⟩
              let R_lg : Mem 64 → Prop :=
                rtCore rt st st.freeList { st.hdr with s_large_free := o } ⋆
                smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
                region st.hdr.s_cur st.rem ⋆ R
              have hmNode : ((largeFreeNode bytes o st.hdr.s_large_free ⋆
                  largeFreeList st.hdr.s_large_free st.largeNodes) ⋆ R_lg) m := by
                unfold largeFreeNode R_lg rtCore largeFreeList at *
                framecalc using hm
              unfold rtC0Inv; rw [show (rtWithFreeLarge st o bytes).rem = st.rem from rfl]
              unfold rtWithFreeLarge largeFreeList; dsimp only
              have hlg := sep_mono (P' := largeSeg o 0#64 ((o, bytes) :: st.largeNodes))
                (fun _ hx => by
                  rw [largeSeg.eq_2]
                  exact ⟨rfl, hoNz, hoAl, h512, hmax, hmod, hOldHd ▸ hx⟩) hmNode
              dsimp only [R_lg] at hlg; unfold rtCore at hlg; framecalc using hlg
      · intro Jsw hJsw
        by_cases ht246 : (hdr >>> 56).toNat = arrayTag
        · have hmKeep := hm; unfold freeObjLayout at hm; rw [ite_eq_left ht246] at hm
          obtain ⟨w16, _, hby, h1⟩ := sep_mid_exists_pure hm
          have hm1 : (cell64 (o + 16#64) w16 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
              region (o + 8#64) 8 ⋆ region (o + 24#64) (bytes - 24) ⋆ R)) m :=
            sep_cast h1 (by ac_rfl)
          c0_hsteps_nogrp
          · have hby24 : 24#64 + 8#64 * w16 = BitVec.ofNat 64 bytes := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_mul, hby]
            rw [hby24]; exact hJsw () _ hmKeep
          · exfalso; exact absurd (tag_bv_eq ht246 (by decide)) hc
        · c0_hsteps_nogrp
          · exfalso; exact tag_ne_of_bv_eq ht246 (by decide) hc
          · refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
              (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m')
              (fun _ () m' h => hJsw () m' h) ?_
            intro Jsw hJsw
            by_cases ht248 : (hdr >>> 56).toNat = sarrayTag
            · have hmKeep := hm; unfold freeObjLayout at hm
              rw [ite_eq_right ht246, ite_eq_left ht248] at hm
              obtain ⟨w16, hw1, hby, h1⟩ := sep_mid_exists_pure hm
              have hm1 : (cell64 (o + 16#64) w16 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                  region (o + 8#64) 8 ⋆ region (o + 24#64) (bytes - 24) ⋆ R)) m :=
                sep_cast h1 (by ac_rfl)
              c0_hsteps_nogrp
              · rw [show (hdr >>> OfNat.ofNat 48 : BitVec 64) = hdr >>> BitVec.signExtend 64 48#32
                  from rfl, free_sarray_szEq hw1 hby]
                exact hJsw () _ hmKeep
              · exfalso; exact absurd (tag_bv_eq ht248 (by decide)) hc
            · c0_hsteps_nogrp
              · exfalso; exact tag_ne_of_bv_eq ht248 (by decide) hc
              · refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
                  (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m')
                  (fun _ () m' h => hJsw () m' h) ?_
                intro Jsw hJsw
                by_cases ht249 : (hdr >>> 56).toNat = stringTag
                · have hmKeep := hm; unfold freeObjLayout at hm
                  rw [ite_eq_right ht246, ite_eq_right ht248, ite_eq_left ht249] at hm
                  obtain ⟨w16, _, hby, h1⟩ := sep_mid_exists_pure hm
                  have hm1 : (cell64 (o + 16#64) w16 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                      region (o + 8#64) 8 ⋆ region (o + 24#64) (bytes - 24) ⋆ R)) m :=
                    sep_cast h1 (by ac_rfl)
                  c0_hsteps_nogrp
                  · rw [show 32#64 + w16 = BitVec.ofNat 64 (32 + w16.toNat) by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add],
                      show (18446744073709551608#64 : BitVec 64) = ~~~7#64 from by decide,
                      bv64_align8_ofNat (by omega), ← hby]
                    exact hJsw () _ hmKeep
                  · exfalso; exact absurd (tag_bv_eq ht249 (by decide)) hc
                · c0_hsteps_nogrp
                  · exfalso; exact tag_ne_of_bv_eq ht249 (by decide) hc
                  · refine wp_join_state1 (fun _ : Unit => BitVec.ofNat 64 bytes)
                      (fun () m' => (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m')
                      (fun _ () m' h => hJsw () m' h) ?_
                    intro Jsw hJsw
                    by_cases ht250 : (hdr >>> 56).toNat = mpzTag
                    · have hmKeep := hm; unfold freeObjLayout at hm
                      rw [ite_eq_right ht246, ite_eq_right ht248, ite_eq_right ht249,
                        ite_eq_left ht250] at hm
                      obtain ⟨w8, _, hby, h1⟩ := sep_mid_exists_pure hm
                      have hm1 : (cell64 (o + 8#64) w8 ⋆ (rtC0Inv rt st ⋆ cell64 o hdr ⋆
                          region (o + 16#64) (bytes - 16) ⋆ R)) m := sep_cast h1 (by ac_rfl)
                      c0_hsteps_nogrp
                      · rw [free_mpz_szEq (by unfold rtMaxObjBytes at hmax; omega) hby]
                        exact hJsw () _ hmKeep
                      · exfalso; exact absurd (tag_bv_eq ht250 (by decide)) hc
                    · have hmKeep := hm; unfold freeObjLayout at hm
                      rw [ite_eq_right ht246, ite_eq_right ht248, ite_eq_right ht249,
                        ite_eq_right ht250] at hm
                      have hby : (hdr >>> 32 &&& 65535#64).toNat = bytes := by
                        have hm' : ((fun m => (hdr >>> 32 &&& 65535#64).toNat = bytes ∧
                            (cell64 o hdr ⋆ region (o + 8#64) (bytes - 8)) m) ⋆
                            (rtC0Inv rt st ⋆ R)) m := sep_cast hm (by ac_rfl)
                        exact (sep_pure_l.mp hm').1
                      c0_hsteps_nogrp
                      · exfalso; exact tag_ne_of_bv_eq ht250 (by decide) hc
                      · rw [show (hdr >>> 32 &&& 65535#64) = BitVec.ofNat 64 bytes by
                          apply BitVec.eq_of_toNat_eq; unfold rtMaxObjBytes at hmax
                          rw [hby, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
                        exact hJsw () _ hmKeep

end

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt
