/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_step
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.Logic.C0Step

/-!
# WP Soundness Proof for `r2b_utf8_decode_step` (`Runtime.Proofs.Strings.r2b_utf8_decode_step`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; c0_steps))

@[local c0_load] private theorem r2b_c0_load_bytes_bv {a i : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (bytes a bs ⋆ R) m) (hi : i.toNat < bs.length)
    (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i) = some (BitVec.ofNat 8 bs[i.toNat].toNat) :=
  r2_load_bytes_bv h hi hlen

/-- `Γ`-parametric WP soundness proof for `r2b_utf8_decode_step`. -/
public theorem r2b_utf8_decode_step_wp (Γ : Env) :
    ∀ xs m Q X, r2bUtf8DecodeStepSpec xs m Q X →
      Func.wp Γ r2b_utf8_decode_step_body xs m Q X := by
  intro ⟨data, sz, idx, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, r2b_utf8_decode_step_body, r2bUtf8DecodeStepSpec] at hPre ⊢
  rcases hPre with ⟨bs, R, hLen, hm, hQ⟩
  unfold utf8DecodeStepAt at hQ
  by_cases hge : sz.toNat ≤ idx.toNat
  · rw [ite_eq_left (by omega)] at hQ
    r2b_steps
    exact hQ
  · rw [ite_eq_right (by omega)] at hQ
    have hlt : idx.toNat < bs.length := by omega
    rw [getElem!_pos bs idx.toNat hlt] at hQ
    have _ := r2_load_bytes_bv hm hlt (by omega)
    have hsub : (sz - idx).toNat = sz.toNat - idx.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
    r2b_steps
    all_goals first
      | (have hb0 : (bs[idx.toNat].toNat &&& 0x80) = 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) = 0#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         simpa [hb0] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have hb0 : (bs[idx.toNat].toNat &&& 0xe0) = 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) = 192#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         have hlt1 : idx.toNat + 1 < bs.length := by
           have hc : (1#64).toNat < (sz - idx).toNat := by assumption
           rw [hsub] at hc; change 1 < sz.toNat - idx.toNat at hc; omega
         simpa [h1, hb0, hlt1] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have hb0 : (bs[idx.toNat].toNat &&& 0xe0) = 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) = 192#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         have hge1 : ¬ idx.toNat + 1 < bs.length := by
           have hc : ¬ (1#64).toNat < (sz - idx).toNat := by assumption
           rw [hsub] at hc; change ¬ 1 < sz.toNat - idx.toNat at hc; omega
         simpa [h1, hb0, hge1] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h2 : (bs[idx.toNat].toNat &&& 0xe0) ≠ 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) ≠ 192#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have hb0 : (bs[idx.toNat].toNat &&& 0xf0) = 0xe0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) = 224#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         have hlt2 : idx.toNat + 2 < bs.length := by
           have hc : (2#64).toNat < (sz - idx).toNat := by assumption
           rw [hsub] at hc; change 2 < sz.toNat - idx.toNat at hc; omega
         simpa [h1, h2, hb0, hlt2] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h2 : (bs[idx.toNat].toNat &&& 0xe0) ≠ 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) ≠ 192#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have hb0 : (bs[idx.toNat].toNat &&& 0xf0) = 0xe0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) = 224#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         have hge2 : ¬ idx.toNat + 2 < bs.length := by
           have hc : ¬ (2#64).toNat < (sz - idx).toNat := by assumption
           rw [hsub] at hc; change ¬ 2 < sz.toNat - idx.toNat at hc; omega
         simpa [h1, h2, hb0, hge2] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h2 : (bs[idx.toNat].toNat &&& 0xe0) ≠ 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) ≠ 192#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h3 : (bs[idx.toNat].toNat &&& 0xf0) ≠ 0xe0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) ≠ 224#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have hb0 : (bs[idx.toNat].toNat &&& 0xf8) = 0xf0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 248#64) = 240#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         have hlt3 : idx.toNat + 3 < bs.length := by
           have hc : (3#64).toNat < (sz - idx).toNat := by assumption
           rw [hsub] at hc; change 3 < sz.toNat - idx.toNat at hc; omega
         simpa [h1, h2, h3, hb0, hlt3] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h2 : (bs[idx.toNat].toNat &&& 0xe0) ≠ 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) ≠ 192#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h3 : (bs[idx.toNat].toNat &&& 0xf0) ≠ 0xe0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) ≠ 224#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have hb0 : (bs[idx.toNat].toNat &&& 0xf8) = 0xf0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 248#64) = 240#64 := by
             assumption
           have htn := congrArg BitVec.toNat hc
           rw [bv8_zext_mask_eq] at htn; exact htn
         have hge3 : ¬ idx.toNat + 3 < bs.length := by
           have hc : ¬ (3#64).toNat < (sz - idx).toNat := by assumption
           rw [hsub] at hc; change ¬ 3 < sz.toNat - idx.toNat at hc; omega
         simpa [h1, h2, h3, hb0, hge3] using hQ)
      | (have h1 : (bs[idx.toNat].toNat &&& 0x80) ≠ 0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 128#64) ≠ 0#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h2 : (bs[idx.toNat].toNat &&& 0xe0) ≠ 0xc0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 224#64) ≠ 192#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h3 : (bs[idx.toNat].toNat &&& 0xf0) ≠ 0xe0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 240#64) ≠ 224#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         have h4 : (bs[idx.toNat].toNat &&& 0xf8) ≠ 0xf0 := by
           have hc :
               (BitVec.setWidth 64 (BitVec.ofNat 8 bs[idx.toNat].toNat) &&& 248#64) ≠ 240#64 := by
             assumption
           intro h0; apply hc; apply BitVec.eq_of_toNat_eq
           rw [bv8_zext_mask_eq]; exact h0
         simpa [h1, h2, h3, h4] using hQ)

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
