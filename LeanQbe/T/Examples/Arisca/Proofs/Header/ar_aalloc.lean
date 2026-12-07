/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `ar_aalloc` (`Arisca.Proofs.Header.ar_aalloc`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Header

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Src.Header

/-- WP soundness proof for `ar_aalloc` against `arAallocSpec`. -/
public theorem ar_aalloc_wp (Γ : Env) :
    ∀ xs m Q X, arAallocSpec xs m Q X → Func.wp Γ ar_aalloc_body xs m Q X := by
  rintro ⟨cx, nbytes, ⟨⟩⟩ m Q X ⟨s, R, hwpos, htop, hfit, hm, hQ⟩
  ar_hstraight
  ar_hsplit
  · exact absurd (by c0_bv_omega [hc] : s.wlen.toNat < s.top.toNat) (by omega)
  · clear hc
    ar_hstraight
    ar_hsplit
    · ar_hstraight; exact hQ 0#64 s m (Or.inl ⟨rfl, rfl, hm⟩)
    · have hpad_nat :
          ((8 - (s.top &&& 7)) &&& 7 : BitVec 64).toNat = (8 - s.top.toNat % 8) % 8 := by
        have h1 : (s.top &&& 7 : BitVec 64).toNat = s.top.toNat % 8 := by
          rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
          exact Nat.and_two_pow_sub_one_eq_mod s.top.toNat 3
        have h2 : (8 - (s.top &&& 7) : BitVec 64).toNat = 8 - s.top.toNat % 8 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; show _ ≤ 8; omega)), h1]
          rfl
        rw [BitVec.toNat_and, h2, show (7 : BitVec 64).toNat = 7 from rfl]
        exact Nat.and_two_pow_sub_one_eq_mod _ 3
      have hpad_le : (8 - s.top.toNat % 8) % 8 ≤ s.wlen.toNat - s.top.toNat := by
        c0_bv_omega [hc, hpad_nat, htop]
      clear hc
      ar_hstraight
      ar_hsplit
      · ar_hstraight; exact hQ 0#64 s m (Or.inl ⟨rfl, rfl, hm⟩)
      · have hfit_bytes :
            (8 - s.top.toNat % 8) % 8 + nbytes.toNat ≤ s.wlen.toNat - s.top.toNat := by
          c0_bv_omega [hc, hpad_nat, htop, hpad_le]
        clear hc
        ar_hstraight
        let pad := (8 - s.top.toNat % 8) % 8
        let t := s.top.toNat + pad
        have hsplit1 : region (s.w + s.top) (s.wlen.toNat - s.top.toNat) =
            (region (s.w + s.top) pad ⋆
             region (s.w + BitVec.ofNat 64 t) (s.wlen.toNat - t)) := by
          have heq : s.wlen.toNat - s.top.toNat = pad + (s.wlen.toNat - t) := by omega
          rw [heq, region_split (by omega), BitVec.add_assoc]
          congr 2; apply BitVec.eq_of_toNat_eq; c0_bv_omega [htop, hfit, hpad_le]
        have hsplit2 : region (s.w + BitVec.ofNat 64 t) (s.wlen.toNat - t) =
            (region (s.w + BitVec.ofNat 64 t) nbytes.toNat ⋆
             region (s.w + BitVec.ofNat 64 (t + nbytes.toNat))
               (s.wlen.toNat - (t + nbytes.toNat))) := by
          have heq : s.wlen.toNat - t = nbytes.toNat + (s.wlen.toNat - (t + nbytes.toNat)) := by
            omega
          rw [heq, region_split (by omega), ptr_add_ofNat]
        have hadr1 : s.top + ((8 - (s.top &&& 7)) &&& 7) = BitVec.ofNat 64 t := by
          apply BitVec.eq_of_toNat_eq; c0_bv_omega [hpad_nat, htop, hfit, hpad_le]
        have htop_eq : s.top + ((8 - (s.top &&& 7)) &&& 7) + nbytes =
            BitVec.ofNat 64 (t + nbytes.toNat) := by
          apply BitVec.eq_of_toNat_eq; c0_bv_omega [hpad_nat, htop, hfit, hpad_le, hfit_bytes]
        have hret_eq : s.w + (s.top + ((8 - (s.top &&& 7)) &&& 7)) =
            s.w + BitVec.ofNat 64 t := by
          rw [hadr1]
        have hret_ne : s.w + BitVec.ofNat 64 t ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; c0_bv_omega [hwpos, htop, hfit, hpad_le]
        have hm'' : (arCtxMem cx { s with top := BitVec.ofNat 64 (t + nbytes.toNat) } ⋆
            region (s.w + s.top) pad ⋆
            region (s.w + BitVec.ofNat 64 t) nbytes.toNat ⋆
            region (s.w + BitVec.ofNat 64 (t + nbytes.toNat))
              (s.wlen.toNat - (t + nbytes.toNat)) ⋆ R) m := by
          rw [htop_eq] at hm
          rw [hsplit1, hsplit2] at hm
          framecalc
        rw [hret_eq]
        exact hQ (s.w + BitVec.ofNat 64 t) { s with top := BitVec.ofNat 64 (t + nbytes.toNat) } m
          (Or.inr ⟨hret_ne, by omega, rfl, rfl, hm''⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Header
