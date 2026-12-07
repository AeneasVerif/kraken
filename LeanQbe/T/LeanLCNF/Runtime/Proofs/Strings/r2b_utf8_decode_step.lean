/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_step
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.C0MemTactics

/-!
# WP Soundness Proof for `r2b_utf8_decode_step` (`Runtime.Proofs.Strings.r2b_utf8_decode_step`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "r2b_steps" : tactic => `(tactic| (try change LeanQbe.T.wp _ _ _ _ _; lc_hsteps))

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
    have hsubRaw : (2 ^ 64 - idx.toNat + sz.toNat) % 2 ^ 64 = sz.toNat - idx.toNat := by
      have := sz.isLt; omega
    have hm1 : BitVec.toNat (1 : BitVec 64) < sz.toNat - idx.toNat ↔ idx.toNat + 1 < bs.length := by
      change 1 < _ ↔ _; omega
    have hm2 : BitVec.toNat (2 : BitVec 64) < sz.toNat - idx.toNat ↔ idx.toNat + 2 < bs.length := by
      change 2 < _ ↔ _; omega
    have hm3 : BitVec.toNat (3 : BitVec 64) < sz.toNat - idx.toNat ↔ idx.toNat + 3 < bs.length := by
      change 3 < _ ↔ _; omega
    r2b_steps
    all_goals
      simp only [bv8_zext_mask_iff, hsubRaw, hm1, hm2, hm3,
        show (128 : BitVec 64).toNat = 128 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        show (224 : BitVec 64).toNat = 224 from rfl, show (192 : BitVec 64).toNat = 192 from rfl,
        show (240 : BitVec 64).toNat = 240 from rfl,
        show (248 : BitVec 64).toNat = 248 from rfl] at *
      all_goals
        simp_all
        try (split at hQ <;> first | exact hQ | (exfalso; omega))

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
