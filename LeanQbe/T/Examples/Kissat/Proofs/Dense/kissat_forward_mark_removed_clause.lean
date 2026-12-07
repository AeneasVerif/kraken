/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_forward_mark_removed_clause
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_forward_mark_removed_clause`
(`Proofs.Dense.kissat_forward_mark_removed_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem fmr_idx_mul4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fmr_idx_add2_mul4 (cref : BitVec 32) (_hc : cref.toNat + 2 < 2 ^ 61) :
    ((cref.setWidth 64 + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 := by
  have hc64 := bv32_setWidth64_toNat cref
  rw [BitVec.toNat_mul, BitVec.toNat_add, hc64,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fmr_idx_add3_zext_mul4 (cref i : BitVec 32)
    (_hc : cref.toNat + 3 + i.toNat < 2 ^ 61) :
    ((cref.setWidth 64 + 3#64 + i.setWidth 64) * 4#64).toNat / 4 =
      cref.toNat + 3 + i.toNat := by
  have hc64 := bv32_setWidth64_toNat cref
  have hi64 := bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hc64, hi64,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fmr_shl1_toNat (uv : BitVec 32) (_huv : uv.toNat < 2 ^ 61) :
    (uv.setWidth 64 <<< (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat).toNat = 2 * uv.toNat := by
  have h1 : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
  rw [h1]
  have huv64 := bv32_setWidth64_toNat uv
  rw [BitVec.toNat_shiftLeft, huv64, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem fmr_or16_mask (x : BitVec 32) :
    ((x ||| 16#32) &&& ~~~0x00000010#32) = (x &&& ~~~0x00000010#32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
  rw [show (16#32 : BitVec 32) = 0x00000010#32 from rfl]
  cases hx : x.getLsbD j <;> cases h0 : (0x00000010#32 : BitVec 32).getLsbD j <;> simp

private theorem fmr_lt_of_mod {ar : List (BitVec 32)} {n c : Nat} (hn : n < 2 ^ 61)
    (hb : n < ar.length)
    (hlt : (ar[n % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
        rw [show n % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n by omega]; exact hb) >>>
        1#32).toNat % 2 ^ 64 < c) :
    (ar[n]'hb >>> 1#32).toNat < c := by
  have hmod : n % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by omega
  simp only [hmod,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2 ^ 32 < 2 ^ 64))] at hlt
  exact hlt

private theorem fmr_set_mask (fl flL : List (BitVec 32)) (j v mx : Nat)
    (hj : j < flL.length) (hv : v < mx)
    (hmask : ∀ k < mx, (flL[k]?.getD 0#32 &&& ~~~0x00000010#32) =
      (fl[k]?.getD 0#32 &&& ~~~0x00000010#32)) :
    ((flL.set j (flL[j]'hj ||| 16#32))[v]?.getD 0#32 &&& ~~~0x00000010#32) =
      (fl[v]?.getD 0#32 &&& ~~~0x00000010#32) := by
  by_cases hjv : j = v
  · subst hjv
    rw [List.getElem?_set_self hj, Option.getD_some, fmr_or16_mask]
    have h := hmask j hv
    rwa [List.getElem?_eq_getElem hj, Option.getD_some] at h
  · rw [List.getElem?_set_ne hjv]
    exact hmask v hv

/-- Small-footprint WP soundness proof for `kissat_forward_mark_removed_clause`. -/
public theorem kissat_forward_mark_removed_clause_wp (Γ : Env) :
    ∀ a m Q X, forwardMarkRemovedClauseSpec a m Q X →
      Func.wp Γ kissat_forward_mark_removed_clause_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X
    ⟨h, ar, vals, fl, R, hmv_lt, hac_lt, hcv_le, hal_le, har_len, hvals_len, hfl_len,
      hcref2_lt, hcl_bound, hm0, hQ⟩
  unfold dimacsBound at hmv_lt hac_lt
  have hcr64 : (cref.setWidth 64).toNat = cref.toNat := bv32_setWidth64_toNat cref
  have hidx_cr := fmr_idx_mul4 (cref.setWidth 64) (by omega)
  have hidx_cr2 := fmr_idx_add2_mul4 cref (by omega)
  have hcref_ar : cref.toNat < ar.length := by omega
  unfold Func.wp kissat_forward_mark_removed_clause_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ fl m rfl (fun _ _ => rfl) hm0
    · ftactic =>
        have hbits : (ar[cref.toNat]'hcref_ar &&& 0x00480000#32) = 0#32 := by
          have h0 : (ar[cref.toNat]'hcref_ar &&& (524288#32 ||| 4194304#32)) = 0#32 := by
            assumption
          have hmask : (524288#32 ||| 4194304#32 : BitVec 32) = 0x00480000#32 := by decide
          rwa [hmask] at h0
        rw [List.getElem?_eq_getElem hcref_ar, Option.getD_some] at hcl_bound
        have hbd_sz := hcl_bound hbits
        rw [List.getElem?_eq_getElem hcref2_lt, Option.getD_some] at hbd_sz
        let sz := ar[((cref.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
          rw [hidx_cr2]; exact hcref2_lt)
        have hsz_eq : sz.toNat = (ar[cref.toNat + 2]'hcref2_lt).toNat := by
          dsimp only [sz]; simp only [hidx_cr2]
        have hsz_bd : cref.toNat + 3 + sz.toNat ≤ ar.length := by omega
        let St := BitVec 32 × List (BitVec 32)
        let Inv : St → Mem 64 → Prop := fun (i, flL) ml =>
          i.toNat ≤ sz.toNat ∧ flL.length = fl.length ∧
          (∀ v < h.max_vars.toNat,
            (flL[v]?.getD 0#32 &&& ~~~0x00000010#32) =
              (fl[v]?.getD 0#32 &&& ~~~0x00000010#32)) ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.flags flL ⋆ R) ml
        refine wp_while_state1 (α := St) (fun st => st.1)
          (fun st => sz.toNat - st.1.toNat) Inv ?_ ?_
        · intro _ hLoop
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hLoop (0#32, fl) m ⟨Nat.zero_le _, rfl, fun _ _ => rfl, hm0⟩
        · rintro _ ⟨i, flL⟩ ml ⟨hi_le, hflL_len, hmaskL, hmL⟩ hLoop
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hi_lt : i.toNat < sz.toNat := by
                  have hlt : i.toNat < (ar[((cref.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
                      rw [hidx_cr2]; exact hcref2_lt)).toNat := by assumption
                  exact hlt
                have hi_inc : (i + 1#32).toNat = i.toNat + 1 := by
                  have hsz32 := sz.isLt
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hdec : sz.toNat - (i + 1#32).toNat < sz.toNat - i.toNat := by omega
                have hidx_lit := fmr_idx_add3_zext_mul4 cref i (by omega)
                have hlit_ar : cref.toNat + 3 + i.toNat < ar.length := by omega
                let lk := ar[((cref.setWidth 64 + 3#64 + i.setWidth 64) * 4#64).toNat / 4]'(by
                  rw [hidx_lit]; exact hlit_ar)
                let uv := lk >>> 1#32
                have huv64 : (uv.setWidth 64).toNat = uv.toNat := bv32_setWidth64_toNat uv
                refine wp_join_group (ts := []) (fun _ mN =>
                  ∃ flN, flN.length = fl.length ∧
                    (∀ v < h.max_vars.toNat,
                      (flN[v]?.getD 0#32 &&& ~~~0x00000010#32) =
                        (fl[v]?.getD 0#32 &&& ~~~0x00000010#32)) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                      array (t := i8) h.values vals ⋆ array (t := i32) h.flags flN ⋆ R) mN) ?_ ?_
                · rintro _ ⟨⟩ mN ⟨flN, hflN_len, hmaskN, hmN⟩
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hLoop (i + 1#32, flN) mN hdec
                        ⟨by omega, hflN_len, hmaskN, hmN⟩
                · intro _ hNext
                  have hshl := fmr_shl1_toNat uv (by have := uv.isLt; omega)
                  have hidx_uv := fmr_idx_mul4 (uv.setWidth 64) (by have := uv.isLt; omega)
                  sym =>
                    fstep; fstep; fstep
                    · ftactic =>
                        have huv_lt : uv.toNat < h.cur_vars.toNat := by
                          have hlt : (ar[(cref.toNat + 3 + i.toNat) % 2 ^ 64 *
                              (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by
                                rw [show (cref.toNat + 3 + i.toNat) % 2 ^ 64 *
                                    (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                    cref.toNat + 3 + i.toNat by omega]
                                exact hlit_ar) >>> 1#32).toNat % 2 ^ 64 <
                              h.cur_vars.toNat := by assumption
                          simpa only [uv, lk, hidx_lit] using fmr_lt_of_mod (by omega) hlit_ar hlt
                        have huv_bd : uv.toNat < flL.length := by omega
                        have hvals_bd : 2 * uv.toNat < vals.length := by omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i m1 pk1 hpk1 _ hm1
                              refine ⟨pk1, ?_, ?_, ?_⟩
                              · rw [hpk1, List.length_set, hflL_len]
                              · intro v hv
                                rw [hpk1]
                                exact fmr_set_mask fl flL _ v h.max_vars.toNat
                                  huv_bd hv hmaskL
                              · simpa only [sep_assoc] using hm1
                          · ftactic => exact ⟨flL, hflL_len, hmaskL, hmL⟩
                    · ftactic => exact hNext () _ ⟨flL, hflL_len, hmaskL, hmL⟩
            · ftactic =>
                exact hQ flL ml hflL_len hmaskL hmL

end LeanQbe.T.Examples.Kissat.Proofs.Dense
