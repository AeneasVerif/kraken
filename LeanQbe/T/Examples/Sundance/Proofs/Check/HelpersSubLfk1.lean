/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.SubCcLfk
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
public import LeanQbe.T.Examples.Sundance.Proofs.Check.FastWp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# FrameCalc WP Proofs: LFK Mul, Constant Reader & VMap Validator (`HelpersSubLfk1`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the first 3
arithmetic helpers in `Sundance/Check/SubCcLfk.lean`:
- `sc_lin_mul_i64`
- `sc_lin_read_const`
- `sc_validate_vmap`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubCcLfk
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure BitVec / Arity / Typing Helpers -/

theorem arityCode_eq_of_u16_eq {a : ArityCode} {k : Nat}
    (hk : a.toUInt16.toNat = k) :
    (k = 1 → a = .inline1) ∧ (k = 2 → a = .inline2) ∧
    (k = 3 → a = .pooled) ∧ (k = 4 → a = .literal) := by
  cases a <;> simp [ArityCode.toUInt16] at hk <;> subst hk <;>
    exact ⟨(fun h => by first | rfl | cases h), (fun h => by first | rfl | cases h),
           (fun h => by first | rfl | cases h), (fun h => by first | rfl | cases h)⟩

theorem sortKind_eq_of_u32_eq {sk : SortKind} {k : Nat}
    (hk : sk.toUInt32.toNat = k) :
    (k = 1 → sk = .int) ∧ (k = 2 → sk = .real) := by
  cases sk <;> simp [SortKind.toUInt32] at hk <;> subst hk <;>
    exact ⟨(fun h => by first | rfl | cases h), (fun h => by first | rfl | cases h)⟩

theorem int_mul_bound_2_28 {a b : Int}
    (ha1 : -0x10000000 < a) (ha2 : a < 0x10000000)
    (hb1 : -0x10000000 < b) (hb2 : b < 0x10000000) :
    -(2 ^ 56 : Int) ≤ a * b ∧ a * b < 2 ^ 56 := by
  have ha : a.natAbs < 2 ^ 28 := by omega
  have hb : b.natAbs < 2 ^ 28 := by omega
  have hab : (a * b).natAbs < 2 ^ 28 * 2 ^ 28 := by
    rw [Int.natAbs_mul]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  omega

theorem lin_const_unpack {x : BitVec 64} (hx : x.toNat < 0x20000000000000) :
    ((1#64 ||| (x <<< (1 : BitVec 64))) >>> (1 : BitVec 64)).toNat = x.toNat := by
  change ((1#64 ||| (x <<< (1 : Nat))) >>> (1 : Nat)).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hx2 : x.toNat * 2 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hx2]
  have hor : 1 ||| x.toNat * 2 = x.toNat * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      have h1 : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit_lt_two_pow]; exact Nat.one_lt_two_pow (by omega)
      rw [h1, Bool.false_or]
      have h2 : x.toNat * 2 + 1 = 2 * x.toNat + 1 := by omega
      rw [h2, show x.toNat * 2 = 2 * x.toNat by omega]
      simp [Nat.testBit_succ, show (2 * x.toNat + 1) / 2 = x.toNat by omega]
  change (1 ||| x.toNat * 2) / 2 = x.toNat
  rw [hor]; omega

theorem bv64_signed_shift_off {num : BitVec 64}
    (hlo : -0x10000000000000 < num.toInt) (hhi : num.toInt < 0x10000000000000) :
    (num + 0x10000000000000#64).toNat < 0x20000000000000 ∧
    ((num + 0x10000000000000#64).toNat : Int) - 0x10000000000000 = num.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢
  rw [BitVec.toNat_add]
  change (num.toNat + 0x10000000000000) % 2 ^ 64 < 0x20000000000000 ∧
    (((num.toNat + 0x10000000000000) % 2 ^ 64 : Nat) : Int) - 0x10000000000000 = _
  split at hlo <;> split at hhi <;> simp_all <;> omega

theorem bv64_add_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 62) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_mul_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2 ^ 62) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_neg_toInt_exact {a : BitVec 64}
    (hlo : -(2 ^ 62 : Int) < a.toInt) (hhi : a.toInt < 2 ^ 62) :
    (-a).toInt = -a.toInt := by
  rw [BitVec.toInt_neg]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_sub_off_toInt {r : BitVec 64} (hr : r.toNat < 0x20000000000000) :
    (r - 0x10000000000000#64).toInt = (r.toNat : Int) - 0x10000000000000 := by
  rw [BitVec.toInt_sub]
  have h1 : r.toInt = (r.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have h2 : (0x10000000000000#64 : BitVec 64).toInt = 0x10000000000000 := by decide
  rw [h1, h2]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bv64_toInt_gt_neg_of_sle_false {x : BitVec 64}
    (h : BitVec.sle x (-268435456#64) = false) : -0x10000000 < x.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ x.toInt ≤ -268435456 at h; omega

theorem bv64_toInt_lt_pos_of_sle_false {x : BitVec 64}
    (h : BitVec.sle 268435456#64 x = false) : x.toInt < 0x10000000 := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ 268435456 ≤ x.toInt at h; omega

theorem bv64_toInt_gt_neg52_of_sle_false {x : BitVec 64}
    (h : BitVec.sle x (-4503599627370496#64) = false) : -0x10000000000000 < x.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ x.toInt ≤ -4503599627370496 at h; omega

theorem bv64_toInt_lt_pos52_of_sle_false {x : BitVec 64}
    (h : BitVec.sle 4503599627370496#64 x = false) : x.toInt < 0x10000000000000 := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ 4503599627370496 ≤ x.toInt at h; omega

theorem probTyped_lit_kind {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : Nat} {nd : NodeRec} (hlt : tid < prob.nodes.size)
    (hnd : prob.nodes[tid]? = some nd) (har : nd.ar = .literal) :
    ∃ sr : SortRec, prob.sorts[nd.sortId.toNat]? = some sr ∧
      ((nd.op = NodeOp.intPos.toUInt16 ∨ nd.op = NodeOp.intNeg.toUInt16) → sr.kind = .int) ∧
      (nd.op = NodeOp.realLit.toUInt16 → sr.kind = .real) := by
  obtain ⟨n', hn', sr, hsr, hbody⟩ := htyp.2 tid hlt
  rw [hnd, Option.some.injEq] at hn'; subst hn'
  rw [har] at hbody
  refine ⟨sr, hsr, ?_, ?_⟩
  · intro ho
    rcases hbody.2 with ⟨_, hi⟩ | ⟨_, hi, _⟩ | ⟨hb, _⟩ | ⟨hr, _, _⟩
    · exact hi
    · exact hi
    · rcases ho with h | h <;> (rw [h] at hb; cases hb)
    · rcases ho with h | h <;> (rw [h] at hr; cases hr)
  · intro ho
    rcases hbody.2 with ⟨hp, _⟩ | ⟨hn, _, _⟩ | ⟨hb, _⟩ | ⟨_, hr, _⟩
    · rw [ho] at hp; cases hp
    · rw [ho] at hn; cases hn
    · rw [ho] at hb; cases hb
    · exact hr

theorem probTyped_toReal_child {prob : SundanceProb} (htyp : ProbTyped prob)
    {tid : Nat} {nd : NodeRec} (hlt : tid < prob.nodes.size)
    (hnd : prob.nodes[tid]? = some nd) (har : nd.ar = .inline1)
    (hop : nd.op = NodeOp.toReal.toUInt16) :
    nd.a0.toNat < prob.nodes.size ∧
    ∃ c0 : NodeRec, prob.nodes[nd.a0.toNat]? = some c0 ∧
    ∃ sk0 : SortRec, prob.sorts[c0.sortId.toNat]? = some sk0 ∧ sk0.kind = .int := by
  obtain ⟨n', hn', _, _, hbody⟩ := htyp.2 tid hlt
  rw [hnd, Option.some.injEq] at hn'; subst hn'; rw [har] at hbody
  obtain ⟨c0, hc0, sk0, hsk0, hty⟩ := hbody
  rw [hop, NodeOp.ofUInt16?_toUInt16] at hty
  have ha0Lt : nd.a0.toNat < prob.nodes.size := by
    cases Nat.lt_or_ge nd.a0.toNat prob.nodes.size with
    | inl h => exact h | inr h => rw [Array.getElem?_eq_none h] at hc0; cases hc0
  exact ⟨ha0Lt, c0, hc0, sk0, hsk0, hty.1⟩

/-! ## 2. `sc_lin_mul_i64_wp` -/

theorem sc_lin_mul_i64_wp (Γ : Env) :
    ∀ xs m Q X, scLinMulI64Spec xs m Q X →
      Func.wp Γ sc_lin_mul_i64_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp sc_lin_mul_i64_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hret0
    ftactic =>
      have haLo : -0x10000000000000 < a.toInt := bv64_toInt_gt_neg52_of_sle_false (by assumption)
      have haHi : a.toInt < 0x10000000000000 := bv64_toInt_lt_pos52_of_sle_false (by assumption)
      have hbLo : -0x10000000000000 < b.toInt := bv64_toInt_gt_neg52_of_sle_false (by assumption)
      have hbHi : b.toInt < 0x10000000000000 := bv64_toInt_lt_pos52_of_sle_false (by assumption)
      refine wp_join_grp_mem (fun (prod, ()) =>
        -0x10000000000000 < prod.toInt ∧ prod.toInt < 0x10000000000000 ∧
        prod.toInt = a.toInt * b.toInt) ?_ ?_
    · ftactic => rintro ⟨prod, ⟨⟩⟩ ⟨hpLo, hpHi, hpEq⟩
      fsteps
      tactic =>
        apply hQ; intro _
        obtain ⟨hshLt, hshEq⟩ := bv64_signed_shift_off hpLo hpHi
        have hu : ((1#64 ||| ((prod + 0x10000000000000#64) <<< (1 : BitVec 64))) >>>
            (1 : BitVec 64)).toNat = (prod + 0x10000000000000#64).toNat :=
          lin_const_unpack hshLt
        change -0x10000000000000 < (((1#64 ||| ((prod +
          0x10000000000000#64) <<< (1 : BitVec 64))) >>>
            (1 : BitVec 64)).toNat : Int) - 0x10000000000000 ∧
          (((1#64 ||| ((prod + 0x10000000000000#64) <<< (1 : BitVec 64))) >>>
            (1 : BitVec 64)).toNat : Int) - 0x10000000000000 < 0x10000000000000 ∧
          ((1#64 ||| ((prod + 0x10000000000000#64) <<< (1 : BitVec 64))) >>>
            (1 : BitVec 64)).toNat < 0x20000000000000 ∧
          (((1#64 ||| ((prod + 0x10000000000000#64) <<< (1 : BitVec 64))) >>>
            (1 : BitVec 64)).toNat : Int) - 0x10000000000000 = a.toInt * b.toInt
        rw [hu, hshEq, hpEq]
        exact ⟨by omega, by omega, hshLt, rfl⟩
    · ftactic => rintro Jp hJp
      fsteps_nogrp
      · tactic =>
          have ha1 : a = 1#64 := by assumption
          have h1 : a.toInt = 1 := by rw [ha1]; decide
          exact ⟨hbLo, hbHi, by rw [h1, Int.one_mul]⟩
      · ftactic =>
          refine wp_join_grp (fun xs m' => Jp xs m') (fun _ _ h => h) fun Jp1 hJp1 => ?_
          sym =>
            fsteps_nogrp
            · tactic =>
                have haN : a = (-1#64) := by assumption
                have hN : a.toInt = -1 := by rw [haN]; decide
                have hneg := bv64_neg_toInt_exact (a := b) (by omega) (by omega)
                exact ⟨by omega, by omega, by rw [hneg, hN]; omega⟩
            · ftactic =>
                refine wp_join_grp (fun xs m' => Jp1 xs m') (fun _ _ h => h) fun Jp2 hJp2 => ?_
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hb1 : b = 1#64 := by assumption
                      have h1 : b.toInt = 1 := by rw [hb1]; decide
                      exact ⟨haLo, haHi, by rw [h1, Int.mul_one]⟩
                  · ftactic =>
                      refine wp_join_grp (fun xs m' => Jp2 xs m') (fun _ _ h => h) fun Jp3 hJp3 =>
                        ?_
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hbN : b = (-1#64) := by assumption
                            have hN : b.toInt = -1 := by rw [hbN]; decide
                            have hneg := bv64_neg_toInt_exact (a := a) (by omega) (by omega)
                            exact ⟨by omega, by omega, by rw [hneg, hN]; omega⟩
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic =>
                            have ha28L : -0x10000000 < a.toInt :=
                              bv64_toInt_gt_neg_of_sle_false (by
                                assumption : BitVec.sle a (-268435456#64) = false)
                            have ha28H : a.toInt < 0x10000000 :=
                              bv64_toInt_lt_pos_of_sle_false (by
                                assumption : BitVec.sle 268435456#64 a = false)
                            have hb28L : -0x10000000 < b.toInt :=
                              bv64_toInt_gt_neg_of_sle_false (by
                                assumption : BitVec.sle b (-268435456#64) = false)
                            have hb28H : b.toInt < 0x10000000 :=
                              bv64_toInt_lt_pos_of_sle_false (by
                                assumption : BitVec.sle 268435456#64 b = false)
                            have ⟨hmLo, hmHi⟩ := int_mul_bound_2_28 ha28L ha28H hb28L hb28H
                            have hmul := bv64_mul_toInt_exact (a := a) (b :=
                              b) (by omega) (by omega)
                            have hpLo := bv64_toInt_gt_neg52_of_sle_false
                              (by assumption : BitVec.sle (a * b) (-4503599627370496#64) = false)
                            have hpHi := bv64_toInt_lt_pos52_of_sle_false
                              (by assumption : BitVec.sle 4503599627370496#64 (a * b) = false)
                            exact ⟨hpLo, hpHi, hmul⟩

/-! ## 3. `sc_lin_read_const_wp` -/

theorem sc_lin_read_const_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec) :
    ∀ xs m Q X, scLinReadConstSpec xs m Q X →
      Func.wp Γ sc_lin_read_const_body xs m Q X := by
  rintro ⟨probPtr, nodeOff, litOff, nLit, tid, arithSort, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hwf, htyp, hnoEq, hloEq, hnlEq, htidLt, hasLe, hQ⟩
  unfold Func.wp sc_lin_read_const_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (fun h => absurd h (by decide))
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hnodeB := hpv.node_bound; have hlitB := hpv.lit_bound
  obtain ⟨nd0, hnd0, hnd0a0, hnd0a1, hnd0op, hnd0ar, _⟩ := hpv.node_get tid.toNat htidLt
  have hnr0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := tid) (by omega)
  have hnr4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := tid) (k := 4#64) (by bv_omega)
  have hnr8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := tid) (k := 8#64) (by bv_omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hm hplen60
        (by change (nodeOff + tid * 16#64).toNat + 4 ≤ _; rw [hnr0]; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hm hplen60
        (by change (nodeOff + tid * 16#64 + 4#64).toNat + 4 ≤ _
            rw [hnr4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
    fsteps_nogrp
    ftactic =>
      refine wp_rd32_at hRd32 hm hplen60
        (by change (nodeOff + tid * 16#64 + 8#64).toNat + 4 ≤ _
            rw [hnr8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
      have ha0E0 := rd32Bv64_u32_of_off (nodeOff + tid * 16#64) (by rw [hnr0]; omega) hnd0a0
      have ha1E0 := rd32Bv64_u32_of_off (nodeOff + tid * 16#64 + 4#64)
        (by rw [hnr4]; change _ + _ + 4 = _; omega) hnd0a1
      have hopE0 := rd32Bv64_u16_of_off (nodeOff + tid * 16#64 + 8#64)
        (by rw [hnr8]; change _ + _ + 8 = _; omega) hnd0op
      have harE0 := rd32Bv64_hi16_u16_of_off (nodeOff + tid * 16#64 + 8#64)
        (by rw [hnr8]; change _ + _ + 8 = _; omega) hnd0ar
      generalize hg0 : rd32Bv64 probBytes (nodeOff + tid * 16).toNat = a0Bv0
      generalize hg1 : rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat = a1Bv0
      generalize hg2 : rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat = w2Bv0
      change (rd32Bv64 probBytes (nodeOff + tid * 16).toNat).toNat = _ at ha0E0
      change (rd32Bv64 probBytes (nodeOff + tid * 16 + 4).toNat).toNat = _ at ha1E0
      change (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat &&& 65535#64).toNat = _ at hopE0
      change (rd32Bv64 probBytes (nodeOff + tid * 16 + 8).toNat >>> (16 : BitVec 64)).toNat =
        _ at harE0
      rw [hg0] at ha0E0; rw [hg1] at ha1E0; rw [hg2] at hopE0 harE0
      clear hg0 hg1 hg2
      refine wp_join_grp_mem (fun (_recBv, a0Bv, a1Bv, _w2Bv, opBv, arBv, ()) =>
        ∃ curTid : Nat, curTid < prob.nodes.size ∧
        ∃ nd : NodeRec, prob.nodes[curTid]? = some nd ∧
          a0Bv.toNat = nd.a0.toNat ∧ a1Bv.toNat = nd.a1.toNat ∧
          opBv.toNat = nd.op.toNat ∧ arBv.toNat = nd.ar.toUInt16.toNat ∧
          (arithSort = 0#64 → curTid = tid.toNat) ∧
          (arithSort ≠ 0#64 → ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
            evalRealNode prob M ρ tid.toNat = evalRealNode prob M ρ curTid)) ?_ ?_
    · ftactic =>
        rintro ⟨_recBv, a0Bv, a1Bv, _w2Bv, opBv, arBv, ⟨⟩⟩
          ⟨curTid, hcurLt, nd, hnd, ha0E, ha1E, hopE, harE, hcur0, hcurR⟩
        refine wp_let_cmp_ne_imm_ret0 hret0 fun har4 => ?_
        dsimp only at har4
        have harLit : nd.ar = .literal :=
          (arityCode_eq_of_u16_eq (by rw [← harE, har4]; rfl)).2.2.2 rfl
        obtain ⟨sr, hsr, hsrInt, hsrReal⟩ := probTyped_lit_kind htyp hcurLt hnd harLit
        refine wp_join_grp_mem (fun _ => True) ?_ ?_
      · ftactic =>
          rintro _ _
          refine wp_join_grp_mem (fun _ => True) ?_ ?_
        -- fallthrough after INT_POS/INT_NEG 1-limb: if arith_sort == 0 return 0; REAL_LIT ...
        · ftactic =>
            rintro _ _
            refine wp_let_cmp_eq_imm_ret0 hret0 fun hasNe => ?_
            refine wp_join_grp_mem (fun _ => True) ?_ ?_
          · ftactic => rintro _ _
            fsteps_nogrp
            all_goals ftactic => try exact hret0
            ftactic =>
              have hopR : nd.op = NodeOp.realLit.toUInt16 :=
                u16_eq_of_toNat (by change nd.op.toNat = 62; bv_omega)
              have ha1Eq : nd.a1.toNat = 3 := by bv_omega
              have ha0Le : nd.a0.toNat + 3 ≤ prob.lits.size := by bv_omega
              have hl0O := bv64_add_mul8_toNat_fast (b := litOff) (p := a0Bv) (by bv_omega)
              have hl1O := bv64_add_add_mul8_toNat_fast (b := litOff) (p := a0Bv) (k :=
                1#64) (by bv_omega)
              have hl2O := bv64_add_add_mul8_toNat_fast (b := litOff) (p := a0Bv) (k :=
                2#64) (by bv_omega)
              refine wp_rd64_at hRd64 hm hplen60
                (by change (litOff + a0Bv * 8#64).toNat + 8 ≤ _; rw [hl0O]; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd64_at hRd64 hm hplen60
                (by change (litOff + (a0Bv + 1#64) * 8#64).toNat + 8 ≤ _
                    rw [hl1O]; change _ + 8 * (_ + 1) + 8 ≤ _; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd64_at hRd64 hm hplen60
                (by change (litOff + (a0Bv + 2#64) * 8#64).toNat + 8 ≤ _
                    rw [hl2O]; change _ + 8 * (_ + 2) + 8 ≤ _; omega) ?_
              have hhdrR := rd64Bv64_eq_rd64Bs_of_off probBytes (litOff + a0Bv * 8#64)
                (prob.hdr.layout.litOff + 8 * nd.a0.toNat) (by rw [hl0O]; omega)
              have hmagR := rd64Bv64_eq_rd64Bs_of_off probBytes (litOff + (a0Bv + 1#64) * 8#64)
                (prob.hdr.layout.litOff + 8 * (nd.a0.toNat + 1))
                (by rw [hl1O]; change _ + 8 * (_ + 1) = _; omega)
              have hdenR := rd64Bv64_eq_rd64Bs_of_off probBytes (litOff + (a0Bv + 2#64) * 8#64)
                (prob.hdr.layout.litOff + 8 * (nd.a0.toNat + 2))
                (by rw [hl2O]; change _ + 8 * (_ + 2) = _; omega)
              generalize ghdr : rd64Bv64 probBytes (litOff + a0Bv * 8).toNat = hdrBv
              generalize gmag : rd64Bv64 probBytes (litOff + (a0Bv + 1) * 8).toNat = magBv
              generalize gden : rd64Bv64 probBytes (litOff + (a0Bv + 2) * 8).toNat = denBv
              change rd64Bv64 probBytes (litOff + a0Bv * 8).toNat = _ at hhdrR
              change rd64Bv64 probBytes (litOff + (a0Bv + 1) * 8).toNat = _ at hmagR
              change rd64Bv64 probBytes (litOff + (a0Bv + 2) * 8).toNat = _ at hdenR
              rw [ghdr] at hhdrR; rw [gmag] at hmagR; rw [gden] at hdenR
              clear ghdr gmag gden
              refine wp_join_grp_mem (fun _ => hdrBv = 2#64 ∨ hdrBv = 3#64) ?_ ?_
            · ftactic => rintro _ hhdr23
              fsteps_nogrp
              all_goals ftactic => try exact hret0
              ftactic => refine wp_ret_val_grp fun J hJ => ?_
              fsteps_nogrp
              · tactic =>
                  apply hQ; intro _
                  have hmagPos : 0 < magBv.toNat := by bv_omega
                  have hmagLt : magBv.toNat < 0x10000000000000 := by bv_omega
                  have hsh : (magBv + 0x10000000000000#64).toNat = magBv.toNat + 0x10000000000000 :=
                    by
                    rw [BitVec.toNat_add]
                    change (magBv.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
                  have hu : (((1 : BitVec 64) ||| ((magBv +
                    0x10000000000000) <<< OfNat.ofNat 1)) >>>
                      (1 : BitVec 64)).toNat = magBv.toNat + 0x10000000000000 := by
                    change ((1#64 ||| ((magBv + 0x10000000000000#64) <<< (1 : BitVec 64))) >>>
                      (1 : BitVec 64)).toNat = _
                    rw [lin_const_unpack (by omega), hsh]
                  have hl0 := hpv.lit_get nd.a0.toNat (by omega)
                  have hl1 := hpv.lit_get (nd.a0.toNat + 1) (by omega)
                  have hl2 := hpv.lit_get (nd.a0.toNat + 2) (by omega)
                  have hhdr2 : rd64Bs probBytes (prob.hdr.layout.litOff + 8 * nd.a0.toNat) = 2 := by
                    have h2 : hdrBv = 2#64 := by bv_omega
                    apply UInt64.eq_of_toBitVec_eq; rw [← hhdrR, h2]; rfl
                  have hden1 : rd64Bs probBytes
                      (prob.hdr.layout.litOff + 8 * (nd.a0.toNat + 2)) = 1 := by
                    have hd1 : denBv = 1#64 := by bv_omega
                    apply UInt64.eq_of_toBitVec_eq; rw [← hdenR, hd1]; rfl
                  have hmagN : (rd64Bs probBytes
                      (prob.hdr.layout.litOff + 8 * (nd.a0.toNat + 1))).toNat = magBv.toNat := by
                    have := congrArg BitVec.toNat hmagR; simpa using this.symm
                  rw [hhdr2] at hl0; rw [hden1] at hl2
                  dsimp only
                  refine ⟨by rw [hu]; simp only [Int.natCast_add]; omega,
                    by rw [hu]; simp only [Int.natCast_add]; omega,
                    by rw [hu]; omega, fun M ρ => ?_⟩
                  split
                  · exact absurd (by assumption) hasNe
                  · rw [hcurR hasNe M ρ,
                      evalRealNode_lit_canon3 M ρ hnd hopR harLit ha1Eq hsr (hsrReal hopR)
                        hl0 hl1 hl2 (Or.inl rfl) (by omega), hmagN, hu]
                    apply congrArg RealField.ofInt; simp only [Int.natCast_add]; simp
              · tactic =>
                  apply hQ; intro _
                  have hmagPos : 0 < magBv.toNat := by bv_omega
                  have hmagLt : magBv.toNat < 0x10000000000000 := by bv_omega
                  have hsh : (0x10000000000000#64 - magBv).toNat = 0x10000000000000 - magBv.toNat :=
                    by
                    rw [BitVec.toNat_sub]
                    change (2 ^ 64 - magBv.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
                  have hu :
                    (((1 : BitVec 64) ||| ((0x10000000000000 - magBv) <<< OfNat.ofNat 1)) >>>
                      (1 : BitVec 64)).toNat = 0x10000000000000 - magBv.toNat := by
                    change ((1#64 ||| ((0x10000000000000#64 - magBv) <<< (1 : BitVec 64))) >>>
                      (1 : BitVec 64)).toNat = _
                    rw [lin_const_unpack (by omega), hsh]
                  have h3 : hdrBv = 3#64 := hhdr23.resolve_left (by assumption)
                  have hl0 := hpv.lit_get nd.a0.toNat (by omega)
                  have hl1 := hpv.lit_get (nd.a0.toNat + 1) (by omega)
                  have hl2 := hpv.lit_get (nd.a0.toNat + 2) (by omega)
                  have hhdr3 : rd64Bs probBytes (prob.hdr.layout.litOff + 8 * nd.a0.toNat) = 3 := by
                    apply UInt64.eq_of_toBitVec_eq; rw [← hhdrR, h3]; rfl
                  have hden1 : rd64Bs probBytes
                      (prob.hdr.layout.litOff + 8 * (nd.a0.toNat + 2)) = 1 := by
                    have hd1 : denBv = 1#64 := by bv_omega
                    apply UInt64.eq_of_toBitVec_eq; rw [← hdenR, hd1]; rfl
                  have hmagN : (rd64Bs probBytes
                      (prob.hdr.layout.litOff + 8 * (nd.a0.toNat + 1))).toNat = magBv.toNat := by
                    have := congrArg BitVec.toNat hmagR; simpa using this.symm
                  rw [hhdr3] at hl0; rw [hden1] at hl2
                  dsimp only
                  refine ⟨by
                      rw [hu]
                      simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]
                      omega,
                    by
                      rw [hu]
                      simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]
                      omega,
                    by rw [hu]; omega, fun M ρ => ?_⟩
                  split
                  · exact absurd (by assumption) hasNe
                  · rw [hcurR hasNe M ρ,
                      evalRealNode_lit_canon3 M ρ hnd hopR harLit ha1Eq hsr (hsrReal hopR)
                        hl0 hl1 hl2 (Or.inr rfl) (by omega), hmagN]
                    apply congrArg RealField.ofInt; rw [hu]
                    simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]
                    simp; omega
            · ftactic => rintro Jh hJh
              fsteps_nogrp
              · tactic => exact hret0
              · tactic => exact Or.inr (by assumption)
              · tactic => exact Or.inl (by assumption)
          · ftactic => rintro Jr0 hJr0
            fsteps_nogrp
            · tactic =>
                apply hQ; intro _
                have hopR : nd.op = NodeOp.realLit.toUInt16 :=
                  u16_eq_of_toNat (by change nd.op.toNat = 62; bv_omega)
                have ha1Z : nd.a1.toNat = 0 := by bv_omega
                have ha0Le : nd.a0.toNat ≤ prob.lits.size := by bv_omega
                refine ⟨by decide, by decide, by decide, fun M ρ => ?_⟩
                split
                · exact absurd (by assumption) hasNe
                · rw [hcurR hasNe M ρ,
                    evalRealNode_lit_zero M ρ hnd hopR harLit ha1Z ha0Le hsr (hsrReal hopR)]
                  rfl
            all_goals tactic => exact trivial
        · ftactic =>
            rintro Jfall hJfall
            refine wp_join_grp_mem (fun _ => opBv = 4#64 ∨ opBv = 5#64) ?_ ?_
          · ftactic => rintro _ hop45
            fsteps_nogrp
            · ftactic =>
                have ha1Eq : nd.a1.toNat = 1 := by bv_omega
                have ha0Lt : nd.a0.toNat < prob.lits.size := by bv_omega
                have hlO := bv64_add_mul8_toNat_fast (b := litOff) (p := a0Bv) (by bv_omega)
                refine wp_rd64_at hRd64 hm hplen60
                  (by change (litOff + a0Bv * 8#64).toNat + 8 ≤ _; rw [hlO]; omega) ?_
                have hmagR := rd64Bv64_eq_rd64Bs_of_off probBytes (litOff + a0Bv * 8#64)
                  (prob.hdr.layout.litOff + 8 * nd.a0.toNat) (by rw [hlO]; omega)
                generalize hgm : rd64Bv64 probBytes (litOff + a0Bv * 8).toNat = magBv
                change rd64Bv64 probBytes (litOff + a0Bv * 8).toNat = _ at hmagR
                rw [hgm] at hmagR; clear hgm
                refine wp_join_grp_mem (fun _ => opBv = 5#64 → 0 < magBv.toNat) ?_ ?_
              · ftactic => rintro _ hnegPos
                fsteps_nogrp
                all_goals ftactic => try exact hret0
                ftactic => refine wp_ret_val_grp fun J hJ => ?_
                fsteps_nogrp
                · tactic =>
                    apply hQ; intro _
                    have hmagLt : magBv.toNat < 0x10000000000000 := by bv_omega
                    have hsh : (magBv + 0x10000000000000#64).toNat = magBv.toNat +
                      0x10000000000000 := by
                      rw [BitVec.toNat_add]
                      change (magBv.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
                    have hu : (((1 : BitVec 64) ||| ((magBv +
                      0x10000000000000) <<< OfNat.ofNat 1)) >>>
                        (1 : BitVec 64)).toNat = magBv.toNat + 0x10000000000000 := by
                      change ((1#64 ||| ((magBv + 0x10000000000000#64) <<< (1 : BitVec 64))) >>>
                        (1 : BitVec 64)).toNat = _
                      rw [lin_const_unpack (by omega), hsh]
                    have hopP : nd.op = NodeOp.intPos.toUInt16 :=
                      u16_eq_of_toNat (by change nd.op.toNat = 4; bv_omega)
                    have hlit := hpv.lit_get nd.a0.toNat ha0Lt
                    have hmagN : (rd64Bs probBytes (prob.hdr.layout.litOff +
                      8 * nd.a0.toNat)).toNat =
                        magBv.toNat := by
                      have := congrArg BitVec.toNat hmagR; simpa using this.symm
                    dsimp only
                    refine ⟨by rw [hu]; simp only [Int.natCast_add]; omega,
                      by rw [hu]; simp only [Int.natCast_add]; omega,
                      by rw [hu]; omega, fun M ρ => ?_⟩
                    split
                    · rename_i has0; have hc0 := hcur0 has0; rw [hc0] at hnd
                      rw [(evalIntNode_lit M ρ hnd harLit ha1Eq hsr (hsrInt
                        (Or.inl hopP)) hlit).1 hopP,
                        hmagN, hu]; simp only [Int.natCast_add]; omega
                    · rename_i hasNe
                      rw [hcurR hasNe M ρ,
                        evalRealNode_of_typed_int hwf htyp M ρ hnd hsr (hsrInt (Or.inl hopP)),
                        (evalIntNode_lit M ρ hnd harLit ha1Eq hsr (hsrInt
                          (Or.inl hopP)) hlit).1 hopP,
                        hmagN, hu]
                      apply congrArg RealField.ofInt; simp only [Int.natCast_add]; omega
                · tactic =>
                    apply hQ; intro _
                    have hmagLt : magBv.toNat < 0x10000000000000 := by bv_omega
                    have hsh : (0x10000000000000#64 - magBv).toNat =
                      0x10000000000000 - magBv.toNat := by
                      rw [BitVec.toNat_sub]
                      change (2 ^ 64 - magBv.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
                    have hu :
                      (((1 : BitVec 64) ||| ((0x10000000000000 - magBv) <<< OfNat.ofNat 1)) >>>
                        (1 : BitVec 64)).toNat = 0x10000000000000 - magBv.toNat := by
                      change ((1#64 ||| ((0x10000000000000#64 - magBv) <<< (1 : BitVec 64))) >>>
                        (1 : BitVec 64)).toNat = _
                      rw [lin_const_unpack (by omega), hsh]
                    have h5 : opBv = 5#64 := hop45.resolve_left (by assumption)
                    have hmagPos : 0 < magBv.toNat := hnegPos h5
                    have hopN : nd.op = NodeOp.intNeg.toUInt16 :=
                      u16_eq_of_toNat (by change nd.op.toNat = 5; rw [← hopE, h5]; rfl)
                    have hlit := hpv.lit_get nd.a0.toNat ha0Lt
                    have hmagN : (rd64Bs probBytes (prob.hdr.layout.litOff +
                      8 * nd.a0.toNat)).toNat =
                        magBv.toNat := by
                      have := congrArg BitVec.toNat hmagR; simpa using this.symm
                    dsimp only
                    refine ⟨by
                        rw [hu]
                        simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]
                        omega,
                      by
                        rw [hu]
                        simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]
                        omega,
                      by rw [hu]; omega, fun M ρ => ?_⟩
                    split
                    · rename_i has0; have hc0 := hcur0 has0; rw [hc0] at hnd
                      rw [(evalIntNode_lit M ρ hnd harLit ha1Eq hsr (hsrInt
                        (Or.inr hopN)) hlit).2 hopN
                        (by omega), hmagN, hu]
                      simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]; omega
                    · rename_i hasNe
                      rw [hcurR hasNe M ρ,
                        evalRealNode_of_typed_int hwf htyp M ρ hnd hsr (hsrInt (Or.inr hopN)),
                        (evalIntNode_lit M ρ hnd harLit ha1Eq hsr (hsrInt
                          (Or.inr hopN)) hlit).2 hopN
                        (by omega), hmagN, hu]
                      apply congrArg RealField.ofInt
                      simp only [Int.natCast_sub (by omega : magBv.toNat ≤ 0x10000000000000)]; omega
              · ftactic => rintro Jnz hJnz
                fsteps_nogrp
                · tactic => exact hret0
                · tactic => intro _; bv_omega
                · tactic => intro h5; exact absurd h5 (by assumption)
            · tactic => exact trivial
            · tactic => exact trivial
          · ftactic => rintro Jp hJp
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (by assumption)
            · tactic => exact trivial
      · ftactic => rintro J0 hJ0
        fsteps_nogrp
        · tactic =>
            apply hQ; intro _
            have hopP : nd.op = NodeOp.intPos.toUInt16 :=
              u16_eq_of_toNat (by change nd.op.toNat = 4; bv_omega)
            have ha1Z : nd.a1.toNat = 0 := by bv_omega
            have ha0Le : nd.a0.toNat ≤ prob.lits.size := by bv_omega
            refine ⟨by decide, by decide, by decide, fun M ρ => ?_⟩
            split
            · rename_i has0; have hc0 := hcur0 has0; rw [hc0] at hnd
              rw [evalIntNode_lit_zero M ρ hnd hopP harLit ha1Z ha0Le hsr (hsrInt (Or.inl hopP))]
              rfl
            · rename_i hasNe
              rw [hcurR hasNe M ρ,
                evalRealNode_of_typed_int hwf htyp M ρ hnd hsr (hsrInt (Or.inl hopP)),
                evalIntNode_lit_zero M ρ hnd hopP harLit ha1Z ha0Le hsr (hsrInt (Or.inl hopP))]
              rfl
        all_goals tactic => exact trivial
    · ftactic => rintro Jtr hJtr
      fsteps_nogrp
      · ftactic => -- arith_sort != 0 && ar == INLINE1 && op == TO_REAL
          have har1 : nd0.ar = .inline1 := (arityCode_eq_of_u16_eq (by
            have h1 : w2Bv0 >>> (16 : BitVec 64) = 1#64 := by assumption
            rw [← harE0, h1]; rfl)).1 rfl
          have hopTR : nd0.op = NodeOp.toReal.toUInt16 := u16_eq_of_toNat (by
            have h1 : w2Bv0 &&& 65535#64 = 48#64 := by assumption
            rw [← hopE0, h1]; rfl)
          obtain ⟨ha0Lt, _, _, _, _, _⟩ := probTyped_toReal_child htyp htidLt hnd0 har1 hopTR
          obtain ⟨nd1, hnd1, hnd1a0, hnd1a1, hnd1op, hnd1ar, _⟩ := hpv.node_get nd0.a0.toNat ha0Lt
          have h1r0 := bv64_add_mul16_toNat_fast (b := nodeOff) (i := a0Bv0) (by omega)
          have h1r4 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := a0Bv0) (k :=
            4#64) (by bv_omega)
          have h1r8 := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := a0Bv0) (k :=
            8#64) (by bv_omega)
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hm hplen60
                (by change (nodeOff + a0Bv0 * 16#64).toNat + 4 ≤ _; rw [h1r0]; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hm hplen60
                (by change (nodeOff + a0Bv0 * 16#64 + 4#64).toNat + 4 ≤ _
                    rw [h1r4]; change _ + _ + 4 + 4 ≤ _; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd32_at hRd32 hm hplen60
                (by change (nodeOff + a0Bv0 * 16#64 + 8#64).toNat + 4 ≤ _
                    rw [h1r8]; change _ + _ + 8 + 4 ≤ _; omega) ?_
            fsteps
            tactic =>
              refine ⟨nd0.a0.toNat, ha0Lt, nd1, hnd1,
                rd32Bv64_u32_of_off (nodeOff + a0Bv0 * 16#64) (by rw [h1r0]; omega) hnd1a0,
                rd32Bv64_u32_of_off (nodeOff + a0Bv0 * 16#64 + 4#64)
                  (by rw [h1r4]; change _ + _ + 4 = _; omega) hnd1a1,
                rd32Bv64_u16_of_off (nodeOff + a0Bv0 * 16#64 + 8#64)
                  (by rw [h1r8]; change _ + _ + 8 = _; omega) hnd1op,
                rd32Bv64_hi16_u16_of_off (nodeOff + a0Bv0 * 16#64 + 8#64)
                  (by rw [h1r8]; change _ + _ + 8 = _; omega) hnd1ar,
                fun h0 => absurd h0 (by assumption),
                fun _ M ρ => evalRealNode_toReal hwf htyp M ρ hnd0 har1 hopTR⟩
      · tactic => exact ⟨tid.toNat, htidLt, nd0, hnd0, ha0E0, ha1E0, hopE0, harE0, fun _ => rfl,
          fun _ _ _ => rfl⟩
      · tactic => exact ⟨tid.toNat, htidLt, nd0, hnd0, ha0E0, ha1E0, hopE0, harE0, fun _ => rfl,
          fun _ _ _ => rfl⟩
      · tactic => exact ⟨tid.toNat, htidLt, nd0, hnd0, ha0E0, ha1E0, hopE0, harE0, fun _ => rfl,
          fun _ _ _ => rfl⟩

/-! ## 4. `sc_validate_vmap_wp` -/

private def ValidateVmapInv (prob : SundanceProb) (vmapBytes : List UInt8)
    (nVars startIdx arithSort : BitVec 64) (mem : Mem 64) : Tup Val [i64] → Mem 64 → Prop :=
  fun (v, ()) m =>
    m = mem ∧ startIdx.toNat ≤ v.toNat ∧ v.toNat ≤ nVars.toNat ∧
    ∀ j, startIdx.toNat ≤ j → j < v.toNat →
      let vt := (rd32Bs vmapBytes (4 * (1 + j))).toNat
      vt < prob.nodes.size ∧
      ∃ vn : NodeRec, prob.nodes[vt]? = some vn ∧
      ∃ vsr : SortRec, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort.toNat vsr.kind

theorem sc_validate_vmap_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scValidateVmapSpec xs m Q X →
      Func.wp Γ sc_validate_vmap_body xs m Q X := by
  rintro ⟨probPtr, vmapPtr, nVars, startIdx, arithSort, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, vmapBytes, R, hm, hprob, hwf, hnvLe, hstLe, hasLe, hvLen, hQ⟩
  unfold Func.wp sc_validate_vmap_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hnodeB := hpv.node_bound; have hsortB := hpv.sort_bound
  have hvm60 : vmapBytes.length < 2 ^ 60 := by omega
  have hpbEx : ∃ Rpb, (bytes probPtr probBytes ⋆ Rpb) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rpb, hpbMem⟩ := hpbEx
  have hvmEx : ∃ Rvm, (bytes vmapPtr vmapBytes ⋆ Rvm) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Rvm, hvmMem⟩ := hvmEx
  sym =>
    ftactic =>
      refine wp_rd32_imm hRd32 hpbMem hplen60 (by change 16 + 4 ≤ _; omega) ?_
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      have hnnE := rd32Bv64_eq_of_off (16 : BitVec 64) rfl hpv.nNodes_eq
      have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64)
        (by change prob.hdr.layout.sortOff < 2 ^ 64; omega)
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64)
        (by change prob.hdr.layout.nodeOff < 2 ^ 64; omega)
      generalize hgnn : rd32Bv64 probBytes (16 : BitVec 64).toNat = nNodes
      generalize hgso : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      generalize hgno : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      rw [hgnn] at hnnE; rw [hgso] at hsoEq; rw [hgno] at hnoEq
      clear hgnn hgso hgno
      change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      refine wp_loop_inv (ts := [i64])
        (ValidateVmapInv prob vmapBytes nVars startIdx arithSort mem)
        (fun (v, ()) _ => nVars.toNat - v.toNat) ?_ ?_
    · ftactic => rintro Jv hJv
      fsteps
      tactic => exact ⟨rfl, le_refl _, hstLe, fun _ h1 h2 => by omega⟩
    · ftactic =>
        rintro Jv ⟨v, ⟨⟩⟩ mlV ⟨rfl, hstV, hvLe, hallV⟩ ihV
        try dsimp only [Blocks.get]
        refine wp_let_cmp_ult_split (fun hvLt => ?_) (fun hvGe => ?_)
      · fsteps_nogrp
        ftactic =>
          have hvO : ((1#64 + v) * 4#64).toNat = 4 * (1 + v.toNat) := by
            simp only [BitVec.toNat_mul, BitVec.toNat_add]
            change (1 + v.toNat) % 2 ^ 64 * 4 % 2 ^ 64 = _; omega
          refine wp_rd32_at hRd32 hvmMem hvm60
            (by change ((1#64 + v) * 4#64).toNat + 4 ≤ _; rw [hvO]; omega) ?_
          have htidR := rd32Bv64_eq_rd32Bs_of_off vmapBytes ((1#64 + v) * 4#64)
            (4 * (1 + v.toNat)) hvO
          generalize hgt : rd32Bv64 vmapBytes ((1 + v) * 4).toNat = tidBv
          change (rd32Bv64 vmapBytes ((1 + v) * 4).toNat).toNat = _ at htidR
          rw [hgt] at htidR; clear hgt
          refine wp_let_cmp_uge_ret0 hret0 fun htidLt0 => ?_
          have htidLt : tidBv.toNat < prob.nodes.size := by rw [← hnnE]; exact htidLt0
          obtain ⟨vn, hvn, _, _, _, _, hvnsid⟩ := hpv.node_get tidBv.toNat htidLt
          have hsidLt : vn.sortId.toNat < prob.sorts.size :=
            (hwf.1.2 tidBv.toNat htidLt vn hvn).2.1
          have hnsO := bv64_add_mul16_add_toNat_fast (b := nodeOff) (i := tidBv) (k :=
            12#64) (by bv_omega)
        fsteps_nogrp
        ftactic =>
          refine wp_rd32_at hRd32 hpbMem hplen60
            (by change (nodeOff + tidBv * 16#64 + 12#64).toNat + 4 ≤ _
                rw [hnsO]; change _ + _ + 12 + 4 ≤ _; omega) ?_
          have hsidE := rd32Bv64_u32_of_off (nodeOff + tidBv * 16#64 + 12#64)
            (by rw [hnsO]; change _ + _ + 12 = _; omega) hvnsid
          generalize hgs : rd32Bv64 probBytes (nodeOff + tidBv * 16 + 12).toNat = sidBv
          change (rd32Bv64 probBytes (nodeOff + tidBv * 16 + 12).toNat).toNat = _ at hsidE
          rw [hgs] at hsidE; clear hgs
          obtain ⟨vsr, hvsr, hvsk, _⟩ := hpv.sort_get vn.sortId.toNat hsidLt
          have hskO := bv64_add_mul16_add_toNat_fast (b := sortOff) (i := sidBv) (k :=
            4#64) (by bv_omega)
        fsteps_nogrp
        ftactic =>
          refine wp_rd32_at hRd32 hpbMem hplen60
            (by change (sortOff + sidBv * 16#64 + 4#64).toNat + 4 ≤ _
                rw [hskO]; change _ + _ + 4 + 4 ≤ _; omega) ?_
          have hskE := rd32Bv64_u32_of_off (sortOff + sidBv * 16#64 + 4#64)
            (by rw [hskO]; change _ + _ + 4 = _; omega) hvsk
          generalize hgsk : rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat = skBv
          change (rd32Bv64 probBytes (sortOff + sidBv * 16 + 4).toNat).toNat = _ at hskE
          rw [hgsk] at hskE; clear hgsk
          refine wp_join_grp_mem (fun _ => ArithSortKindOk arithSort.toNat vsr.kind) ?_ ?_
        · ftactic => rintro _ hskOk
          fsteps_nogrp
          · tactic =>
              have hv1 := bv64_toNat_add_one (x := v) (by omega)
              rw [show (v + 1 : BitVec 64) = v + 1#64 from rfl, hv1]; omega
          · tactic =>
              have hv1 := bv64_toNat_add_one (x := v) (by omega)
              change ValidateVmapInv prob vmapBytes nVars startIdx arithSort mlV (v + 1#64, ()) mlV
              refine ⟨rfl, by rw [hv1]; omega, by rw [hv1]; omega, fun j h1 h2 => ?_⟩
              rw [hv1] at h2
              by_cases hjv : j < v.toNat
              · exact hallV j h1 hjv
              · have : j = v.toNat := by omega
                subst this
                have hvt : (rd32Bs vmapBytes (4 * (1 + v.toNat))).toNat = tidBv.toNat := htidR.symm
                exact ⟨by omega, vn, by rwa [hvt], vsr, hvsr, hskOk⟩
        · ftactic => rintro Js hJs
          fsteps_nogrp
          · tactic => exact hret0
          · tactic =>
              have h1 : arithSort = 0#64 := by assumption
              have ha0 : arithSort.toNat = 0 := by rw [h1]; rfl
              have h2 : skBv = 1#64 := by assumption
              have hsk1 : vsr.kind = .int := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).1 rfl
              simp [ArithSortKindOk, ha0, hsk1]
          · tactic => exact hret0
          · tactic =>
              have haNe : arithSort.toNat ≠ 0 := by
                intro hz; apply (by assumption : ¬ arithSort = 0#64)
                exact BitVec.eq_of_toNat_eq hz
              have h2 : skBv = 2#64 := by assumption
              have hsk2 : vsr.kind = .real :=
                (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).2 rfl
              simp [ArithSortKindOk, haNe, hsk2]
          · tactic =>
              have haNe : arithSort.toNat ≠ 0 := by
                intro hz; apply (by assumption : ¬ arithSort = 0#64)
                exact BitVec.eq_of_toNat_eq hz
              have h2 : skBv = 1#64 := by assumption
              have hsk1 : vsr.kind = .int := (sortKind_eq_of_u32_eq (by rw [← hskE, h2]; rfl)).1 rfl
              simp [ArithSortKindOk, haNe, hsk1]
      · tactic =>
          simp only [wp]
          have hvEq : v.toNat = nVars.toNat := Nat.le_antisymm hvLe hvGe
          rw [hvEq] at hallV
          exact hQ 1#64 (Or.inr rfl) (fun _ => hallV)

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
