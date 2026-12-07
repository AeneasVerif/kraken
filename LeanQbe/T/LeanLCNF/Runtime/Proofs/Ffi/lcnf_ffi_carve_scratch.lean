/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.lcnf_ffi_carve_scratch
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi.Basic
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lcnf_ffi_carve_scratch` (`Runtime.Proofs.Ffi.lcnf_ffi_carve_scratch`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open LeanQbe.T
open scoped LeanQbe.T.FC LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FcRec
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-- Canonical `Γ`-parametric WP soundness proof for `lcnf_ffi_carve_scratch`. -/
public theorem lcnf_ffi_carve_scratch_wp (Γ : Env) :
    ∀ xs m Q X, ffiCarveScratchSpec xs m Q X →
      Func.wp Γ lcnf_ffi_carve_scratch_body xs m Q X := by
  intro ⟨rt, reqBytes, ⟨⟩⟩ m Q X ⟨st, R, hm, hPost⟩
  dsimp only [Func.wp, lcnf_ffi_carve_scratch_body]
  change LeanQbe.T.wp _ _ _ _ _
  by_cases hvalid : reqBytes = 0#64 ∨ 18446744073709551608#64 < reqBytes
  · have hnotOk : ¬ ffiCarveOk st reqBytes := by
      intro ⟨hnz, hhi, _⟩
      rcases hvalid with h0 | hgt
      · exact hnz h0
      · rw [BitVec.lt_def] at hgt
        have hval : (18446744073709551608#64 : BitVec 64).toNat = 2 ^ 64 - 8 := by decide
        omega
    rw [dite_eq_right (fun h => hnotOk h)] at hPost
    sym =>
      fsteps
      all_goals ftactic =>
        first
          | exact hPost
          | (exfalso
             rcases hvalid with rfl | hgt
             · exact ‹(0#64 : BitVec 64) ≠ 0› rfl
             · rw [BitVec.lt_def] at hgt
               have : ¬ (18446744073709551608#64 : BitVec 64).toNat < reqBytes.toNat :=
                 by assumption
               exact this hgt)
  · have hnz : reqBytes ≠ 0#64 := fun h => hvalid (Or.inl h)
    have hhi : reqBytes.toNat ≤ 2 ^ 64 - 8 := by
      by_cases h : reqBytes.toNat ≤ 2 ^ 64 - 8
      · exact h
      · exfalso
        apply hvalid
        right
        rw [BitVec.lt_def,
          show (18446744073709551608#64 : BitVec 64).toNat = 2 ^ 64 - 8 by decide]
        exact Nat.lt_of_not_le h
    have hwcapBv := ffiCarveWcap_bv_eq hhi
    have hwcapLt : ffiCarveWcap reqBytes < 2 ^ 64 := by unfold ffiCarveWcap align8; omega
    have hwcapToNat : ((reqBytes + 7 &&& 18446744073709551608 : BitVec 64)).toNat =
        ffiCarveWcap reqBytes := by
      rw [show (7 : BitVec 64) = 7#64 from rfl,
        show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl, hwcapBv,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
    by_cases hfit : st.hdr.s_cur.toNat ≤ (ffiCarveWend st.hdr.s_end).toNat ∧
        ffiCarveWcap reqBytes ≤ (ffiCarveWend st.hdr.s_end).toNat - st.hdr.s_cur.toNat
    · have hok : ffiCarveOk st reqBytes := ⟨hnz, hhi, hfit.1, hfit.2⟩
      rw [dite_eq_left hok] at hPost
      have hwprops := ffiCarveWptr_props hok
      have hcurLeWptr := hwprops.2.2.2.2.1
      have hwptrNz := hwprops.2.2.2.2.2.1
      have hwptrMod := hwprops.2.2.2.2.2.2.1
      have hsplit := rtC0Inv_carve_top_split hok
      have hwcapGe : reqBytes.toNat ≤ ffiCarveWcap reqBytes := by
        unfold ffiCarveWcap align8; omega
      have hwptrEq : (st.hdr.s_end &&& 18446744073709551608) -
          (reqBytes + 7 &&& 18446744073709551608) = ffiCarveWptr st reqBytes := by
        rw [show (7 : BitVec 64) = 7#64 from rfl,
          show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl,
          hwcapBv]
        rfl
      have hwptrEq' : (st.hdr.s_end &&& 18446744073709551608#64) -
          (reqBytes + 7#64 &&& 18446744073709551608#64) = ffiCarveWptr st reqBytes := by
        rw [hwcapBv]; rfl
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | (exfalso
               have hwendLt : (ffiCarveWend st.hdr.s_end).toNat < st.hdr.s_cur.toNat :=
                 by assumption
               omega)
            | (exfalso
               have hc : (2 ^ 64 - st.hdr.s_cur.toNat +
                   (ffiCarveWend st.hdr.s_end).toNat) % 2 ^ 64 < ffiCarveWcap reqBytes := by
                 rw [← hwcapToNat]
                 exact (by assumption : _)
               have hltEnd := (ffiCarveWend st.hdr.s_end).isLt
               omega)
            | (try rw [hwptrEq]
               refine hPost _ hwptrNz hwptrMod hwcapGe hsplit.2.2 rfl ?_
               apply ffi_rtC0Inv_withEnd_eq hsplit.1
               rw [LcnfC0Rt_At_eq_RtHdrRec_At]
               dsimp only [RtC0State.withEnd]
               simp only [toRtHdrRec_set_s_end, hwptrEq', Std.ExtHashMap.sep_assoc] at *
               assumption)
    · have hnotOk : ¬ ffiCarveOk st reqBytes := fun h => hfit ⟨h.2.2.1, h.2.2.2⟩
      rw [dite_eq_right (fun h => hnotOk h)] at hPost
      sym =>
        fsteps
        all_goals ftactic =>
          first
            | exact hPost
            | (exfalso
               have hc : ¬ (ffiCarveWend st.hdr.s_end).toNat < st.hdr.s_cur.toNat := by assumption
               have hle : st.hdr.s_cur.toNat ≤ (ffiCarveWend st.hdr.s_end).toNat := by omega
               have hhc : ¬ (2 ^ 64 - st.hdr.s_cur.toNat +
                   (ffiCarveWend st.hdr.s_end).toNat) % 2 ^ 64 <
                   ((reqBytes + 7 &&& 18446744073709551608 : BitVec 64)).toNat := by assumption
               rw [hwcapToNat] at hhc
               have hltEnd := (ffiCarveWend st.hdr.s_end).isLt
               exact hfit ⟨hle, by omega⟩)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
