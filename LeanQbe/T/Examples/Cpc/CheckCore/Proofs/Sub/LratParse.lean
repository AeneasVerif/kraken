/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega
/-!
# Shared LRAT Parser, LitMap, & Pool-Read WP Proofs (`Cpc.CheckCore.Proofs.Sub.LratParse`)
Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
Split from `Sub.Lrat`; proves `<= std3` FrameCalc WP soundness for LRAT parsing & litmap helpers:
Verifies: `cpc_lrat_is_ws_wp`, `cpc_lrat_skip_ws_comments_wp`, `cpc_lrat_parse_nat_wp`,
  `cpc_lrat_parse_clause_wp`, `cpc_lrat_lit_in_clause_wp`, and `lrat_wp_litmap_loop`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
/-! ## 1. Pure DIMACS Scanner, Clause-Code, & `array` Access Helpers -/
public theorem lrat_wp_load_array_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg
    Val i64} {k : Val i64 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs
    ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q
    X (.load i64 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm
public theorem lrat_wp_store_array_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {v : Arg
    Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t :=
    i64) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hcont : ∀ m', (array (t :=
    i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont
public theorem lrat_wp_load_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {a : Arg
    Val i64} {k : Val i32 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i32) base xs
    ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q
    X (.load i32 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi) ?_ hk
  rw [ha]; exact loadVal_array (t := i32) (by decide) hi hm
private theorem wp_call_rd_u8_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) {aPtr aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val
    Cont rs} {base : BitVec 64} {bs : List UInt8} (idx : Nat) {R : Mem 64 → Prop} (hm : (bytes base
    bs ⋆ R) m) (hptr : aPtr.val = base + BitVec.ofNat 64 idx) (hoff : aOff.val = 0#64) (hfit :
    base.toNat + bs.length < 2 ^ 64) (hlt : idx < bs.length) (hk : wp Γ Q X (k (BitVec.ofNat 64
    (bs.getD idx 0).toNat, ())) m) : wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32])
    "cpc_rd_u8" (aPtr, aOff, ()) fun p => Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.fst, ())) k) m
    := by
  apply wp_call_of_spec; dsimp only [vals]
  refine hRdU8 _ m _ X ⟨base, bs, idx, R, hptr, hfit, by rw [hoff]; simpa using hlt, hm, ?_⟩
  dsimp only; c0_hstraight
  have heq : BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (idx + aOff.val.toNat) 0).toNat) =
      BitVec.ofNat 64 (bs.getD idx 0).toNat := by
    rw [hoff]; have hb := (bs.getD idx 0).toNat_lt; apply BitVec.eq_of_toNat_eq
    simp only [show (0#64).toNat = 0 from rfl, Nat.add_zero,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rwa [heq]
private theorem ptr_lt_iff_nat {base : BitVec 64} {k len : Nat} (hfit : base.toNat + len < 2 ^ 64)
    (hk : k ≤ len) : (base + BitVec.ofNat 64 k).toNat < (base + BitVec.ofNat 64 len).toNat ↔ k <
    len := by
  rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega
private theorem ptr_add1_eq {base : BitVec 64} {k : Nat} : base + BitVec.ofNat 64 k + 1#64 = base +
    BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
private theorem dimacs_isWs_iff (b : UInt8) : (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) ↔
    isDimacsWs b = true := by
  unfold isDimacsWs; constructor
  · intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases h with h32 | ⟨h9, h13⟩
    · left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h32)
    · right; change 9 ≤ b.toNat ∧ b.toNat ≤ 13; exact ⟨h9, h13⟩
  · intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with rfl | ⟨h9, h13⟩
    · left; rfl
    · right; exact ⟨h9, h13⟩
private theorem dimacs_isDigit_iff (b : UInt8) : (48 ≤ b.toNat ∧ b.toNat ≤ 57) ↔ isDimacsDigit b =
    true := by
  unfold isDimacsDigit; simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
private theorem decodeLratClCode_encode {v : Nat} {isNeg : BitVec 64} (hv : v < 2 ^ 63) (h01 :
    isNeg = 0#64 ∨ isNeg = 1#64) : decodeLratClCode ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| isNeg) =
    (v, isNeg == 0#64) := by
  have hsh : (BitVec.ofNat 64 v <<< (1 : Nat)).toNat = 2 * v := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hor : ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| isNeg).toNat = 2 * v + isNeg.toNat := by
    rw [BitVec.toNat_or, hsh]; rcases h01 with rfl | rfl
    · simp
    · apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or]; cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k' =>
        have h1 : (1 : Nat).testBit (k' + 1) = false := Nat.testBit_lt_two_pow (by
          calc (1 : Nat) < 2 ^ 1 := by decide
            _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : (2 * v + 1).testBit (k' + 1) = (2 * v).testBit (k' + 1) := by
          simp only [Nat.testBit_succ]; congr 1; omega
        rw [show (1#64).toNat = 1 from rfl, h1, h2, Bool.or_false]
  unfold decodeLratClCode; rcases h01 with rfl | rfl
  · apply Prod.ext
    · dsimp only; rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]
      show (2 * v + 0) / 2 = v; omega
    · dsimp only
      have hand0 : (((BitVec.ofNat 64 v <<< (1 : Nat)) ||| 0#64) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hor]; change (2 * v + 0) &&& 1 = 0
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      simpa using congrArg (· == 0#64) hand0
  · apply Prod.ext
    · dsimp only; rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow]
      show (2 * v + 1) / 2 = v; omega
    · dsimp only
      have hand1 : (((BitVec.ofNat 64 v <<< (1 : Nat)) ||| 1#64) &&& 1#64) = 1#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hor]; change (2 * v + 1) &&& 1 = 1
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      simpa using congrArg (· == 0#64) hand1
private theorem list_take_set_snoc {α : Type} (xs : List α) (n : Nat) (x : α) (hn : n < xs.length)
    : (xs.set n x).take (n + 1) = xs.take n ++ [x] := by
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro k hk1 _; simp only [List.getElem_take, List.getElem_set]; by_cases hkn : k = n
    · subst hkn; simp only [↓reduceIte]
      rw [List.getElem_append_right
        (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
      simp [List.length_take_of_le (by omega : k ≤ xs.length)]
    · have hklt : k < n := by simp [List.length_take] at hk1; omega
      simp [Ne.symm hkn, List.getElem_append_left,
        List.length_take_of_le (by omega : n ≤ xs.length), hklt]
private theorem parseNat_cons_digit {b : UInt8} {bs : List UInt8} (hd : isDimacsDigit b = true) :
    parseNat (b :: bs) = parseDigitsAux (b.toNat - 48) bs := by
  simp [parseNat, hd]
private theorem parseDigitsAux_cons_digit {acc : Nat} {b : UInt8} {bs : List UInt8} (hd :
    isDimacsDigit b = true) (hbnd : acc * 10 + (b.toNat - 48) < dimacsBound) : parseDigitsAux acc
    (b :: bs) = parseDigitsAux (acc * 10 + (b.toNat - 48)) bs := by
  dsimp only [parseDigitsAux]; rw [Dimacs.parseDigitsAux.eq_2]
  have hd' : Dimacs.isDimacsDigit b = true := hd
  have hbnd' : acc * 10 + (b.toNat - 48) < Dimacs.dimacsBound := hbnd; simp [hd', hbnd']
private theorem parseDigitsAux_cons_ws {acc : Nat} {b : UInt8} {bs : List UInt8} (hws : isDimacsWs
    b = true) : parseDigitsAux acc (b :: bs) = some (acc, b :: bs) := by
  have hnd : Dimacs.isDimacsDigit b = false := by
    cases hd : Dimacs.isDimacsDigit b with
    | false => rfl
    | true =>
      have h1 := (dimacs_isDigit_iff b).mpr hd; have h2 := (dimacs_isWs_iff b).mpr hws; omega
  unfold parseDigitsAux Dimacs.parseDigitsAux; have hws' : Dimacs.isDimacsWs b = true := hws
  simp [hnd, hws']
/-! ## 2. `cpc_lrat_is_ws_wp` & `cpc_lrat_skip_ws_comments_wp` -/
public theorem cpc_lrat_is_ws_wp (Γ : Env) : ∀ xs m Q X, cpcLratIsWsSpec xs m Q X → Func.wp Γ
    cpc_lrat_is_ws_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ; unfold cpcLratIsWsSpec at hQ; unfold Func.wp cpc_lrat_is_ws_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have h : b.toNat = 32 := (by bv_omega)
        simpa [h] using hQ
    · tactic =>
        have h : 9 ≤ b.toNat ∧ b.toNat ≤ 13 := ⟨by bv_omega, by bv_omega⟩
        simpa [h] using hQ
    · tactic =>
        have h : ¬ (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) := (by bv_omega)
        simpa [h] using hQ
    · tactic =>
        have h : ¬ (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) := (by bv_omega)
        simpa [h] using hQ
public theorem cpc_lrat_skip_ws_comments_wp (Γ : Env) (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) (hWs
    : Γ.Has "cpc_lrat_is_ws" cpcLratIsWsSpec) : ∀ xs m Q X, cpcLratSkipWsCommentsSpec xs m Q X →
    Func.wp Γ cpc_lrat_skip_ws_comments_body xs m Q X := by
  rintro ⟨ptr0, endPtr, ⟨⟩⟩ m Q X ⟨basePtr, bs, i, R, hfit, hiLe, hptr0, hend, hm, hQ⟩
  subst hptr0; subst hend; unfold Func.wp cpc_lrat_skip_ws_comments_body
  refine wp_loop_inv (ts := [i64, i64]) (fun (ptrBv, inCBv, ()) ml => ml = m ∧ ∃ k, i ≤ k ∧ k ≤
    bs.length ∧ ptrBv = basePtr + BitVec.ofNat 64 k ∧ (inCBv = 0#64 ∨ inCBv = 1#64) ∧
    skipWsCommentsAux (inCBv == 1#64) (bs.drop k) = skipWsComments (bs.drop i)) (fun (ptrBv, _, ())
    _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound; exact hJ (basePtr + BitVec.ofNat 64 i, 0#64, ()) m
        ⟨rfl, i, Nat.le_refl _, hiLe, rfl, Or.inl rfl, rfl⟩)
    (fun J (ptrBv, inCBv, ()) ml ⟨hml, k, hik, hkLe, hptrEq, h01, hsk⟩ ih => ?_)
  subst ml; subst hptrEq
  have hmeas : ∀ k', k < k' → k' ≤ bs.length → (basePtr + BitVec.ofNat 64 bs.length).toNat -
      (basePtr + BitVec.ofNat 64 k').toNat < (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr
      + BitVec.ofNat 64 k).toNat := by
    intro k' hlt hle
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_add_toNat
      (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_add_toNat
      (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega
  c0_hstraight; refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : (basePtr + BitVec.ofNat 64 k).toNat <
        (basePtr + BitVec.ofNat 64 bs.length).toNat := by
      dsimp only [Arg.val] at hltB; simpa [BitVec.ult] using hltB
    have hkLt : k < bs.length := (ptr_lt_iff_nat hfit hkLe).mp hlt
    have hdrop : bs.drop k = bs.getD k 0 :: bs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hkLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkLt, Option.getD_some]
    refine wp_call_rd_u8_0 hRdU8 k hm rfl rfl hfit hkLt ?_
    let b := bs.getD k 0; have hbLt : b.toNat < 256 := b.toNat_lt; c0_hstraight
    refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) (fun p m' => m' = m ∧
      p.1 = basePtr + BitVec.ofNat 64 (k + 1) ∧ (p.2 = 0#64 ∨ p.2 = 1#64) ∧ skipWsCommentsAux (p.2
      == 1#64) (bs.drop (k + 1)) = skipWsComments (bs.drop i))
      (fun _ p m' ⟨hm', hpN, hic01, hskN⟩ => by
        subst m'; c0_hfast_nogrp_nobound; exact ih (p.1, p.2, ()) m
          (by dsimp only; rw [hpN]; exact hmeas (k + 1) (by omega) (by omega))
          ⟨rfl, k + 1, by omega, by omega, hpN, hic01, hskN⟩)
      (fun Jstep hJstep => ?_)
    refine wp_jnz_split' (fun hic1B => ?_) (fun hicNe1B => ?_)
    · have hic1 : inCBv = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hic1B; exact hic1B)
      rw [hic1] at hsk
      have hsk' : skipWsCommentsAux true (b :: bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
        rwa [← hdrop]
      rw [skipWsCommentsAux_true_cons] at hsk'; c0_hstraight; refine wp_join_state
        (fun icN : BitVec 64 => (icN, ()))
        (fun icN m' => m' = m ∧ (icN = 0#64 ∨ icN = 1#64) ∧
          skipWsCommentsAux (icN == 1#64) (bs.drop (k + 1)) = skipWsComments (bs.drop i))
        (fun _ icN m' ⟨hm', hic01, hskN⟩ => by
          subst m'; c0_hfast_nogrp_nobound
          exact hJstep (basePtr + BitVec.ofNat 64 k + 1#64, icN) m ⟨rfl, ptr_add1_eq, hic01, hskN⟩)
        (fun Jic hJic => ?_)
      refine wp_jnz_split' (fun hb10B => ?_) (fun hbNe10B => ?_)
      · c0_hfast_nogrp_nobound
        have hb10 : b = 10 := by
          have heq : BitVec.ofNat 64 b.toNat = 10#64 :=
            of_decide_eq_true (by dsimp [Arg.val] at hb10B; exact hb10B)
          have hn := congrArg BitVec.toNat heq; rw [bv64_ofNat_toNat_of_lt (by omega)] at hn
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
        exact hJic 0#64 m ⟨rfl, Or.inl rfl, by simpa [hb10] using hsk'⟩
      · c0_hfast_nogrp_nobound
        have hbNe10 : b ≠ 10 := by
          intro h10
          have hne : BitVec.ofNat 64 b.toNat ≠ 10#64 :=
            of_decide_eq_false (by dsimp [Arg.val] at hbNe10B; exact hbNe10B)
          exact hne (by rw [h10]; rfl)
        exact hJic inCBv m ⟨rfl, h01, by rw [hic1]; simpa [hbNe10] using hsk'⟩
    · have hicNe1 : inCBv ≠ 1#64 :=
        of_decide_eq_false (by dsimp [Arg.val] at hicNe1B; exact hicNe1B)
      have hic0 : inCBv = 0#64 := h01.resolve_right hicNe1; rw [hic0] at hsk
      have hsk' : skipWsCommentsAux false (b :: bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
        rwa [← hdrop]
      rw [skipWsCommentsAux_false_cons] at hsk'; refine wp_join_state
        (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p m' => Jstep (p.1, p.2, ()) m')
        (fun _ p m' hJ => by c0_hfast_nogrp_nobound; exact hJ)
        (fun Jstep2 hJstep2 => ?_)
      try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hWs
      unfold cpcLratIsWsSpec; c0_hstraight
      have hbNat64 : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := bv64_ofNat_toNat_of_lt (by omega)
      refine wp_jnz_split' (fun hws1B => ?_) (fun hwsNe1B => ?_)
      · c0_hfast_nogrp_nobound
        have hwsEq : (if (BitVec.ofNat 64 b.toNat).toNat = 32 ∨ (9 ≤ (BitVec.ofNat 64
            b.toNat).toNat ∧ (BitVec.ofNat 64 b.toNat).toNat ≤ 13) then 1#64 else 0#64) = 1#64 :=
          of_decide_eq_true (by dsimp [Arg.val] at hws1B; exact hws1B)
        have hbWs : isDimacsWs b = true := (dimacs_isWs_iff b).mp (by
          rw [hbNat64] at hwsEq; split at hwsEq <;> first | assumption | contradiction)
        exact hJstep2 (basePtr + BitVec.ofNat 64 k + 1#64, inCBv) m
          (hJstep (basePtr + BitVec.ofNat 64 k + 1#64, inCBv) m
            ⟨rfl, ptr_add1_eq, h01, by rw [hic0]; simpa [hbWs] using hsk'⟩)
      · have hwsNe : (if (BitVec.ofNat 64 b.toNat).toNat = 32 ∨
            (9 ≤ (BitVec.ofNat 64 b.toNat).toNat ∧ (BitVec.ofNat 64 b.toNat).toNat ≤ 13)
            then 1#64 else 0#64) ≠ 1#64 :=
          of_decide_eq_false (by dsimp [Arg.val] at hwsNe1B; exact hwsNe1B)
        have hbNws : isDimacsWs b = false := by
          cases hw : isDimacsWs b with
          | false => rfl
          | true =>
            have hc := (dimacs_isWs_iff b).mpr hw; rw [← hbNat64] at hc
            have hite : (if (BitVec.ofNat 64 b.toNat).toNat = 32 ∨ (9 ≤ (BitVec.ofNat 64
                b.toNat).toNat ∧ (BitVec.ofNat 64 b.toNat).toNat ≤ 13) then 1#64 else 0#64) = 1#64
                := by
              split
              · rfl
              · next hnot => exact (hnot hc).elim
            exact absurd hite hwsNe
        c0_hstraight; refine wp_jnz_split' (fun hb99B => ?_) (fun hbNe99B => ?_)
        · c0_hfast_nogrp_nobound
          have hb99 : b = 99 := by
            have heq : BitVec.ofNat 64 b.toNat = 99#64 :=
              of_decide_eq_true (by dsimp [Arg.val] at hb99B; exact hb99B)
            have hn := congrArg BitVec.toNat heq; rw [hbNat64] at hn
            exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
          have hsk99 : skipWsCommentsAux true (bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
            rw [hbNws] at hsk'; have h99B : (b == 99) = true := beq_iff_eq.mpr hb99
            simpa [h99B] using hsk'
          exact hJstep2 (basePtr + BitVec.ofNat 64 k + 1#64, 1#64) m (hJstep (basePtr +
            BitVec.ofNat 64 k + 1#64, 1#64) m ⟨rfl, ptr_add1_eq, Or.inr rfl, hsk99⟩)
        · c0_hfast_nogrp_nobound
          have hbNe99 : (b == 99) = false := by
            apply beq_false_of_ne
            intro h99
            have hne : BitVec.ofNat 64 b.toNat ≠ 99#64 :=
              of_decide_eq_false (by dsimp [Arg.val] at hbNe99B; exact hbNe99B)
            exact hne (by rw [h99]; rfl)
          simp only [hbNws, hbNe99, Bool.false_eq_true, ↓reduceIte] at hsk'
          exact hQ k hik hkLe (by rw [hdrop, hsk'])
  · c0_hfast_nogrp_nobound
    have hge : ¬ (basePtr + BitVec.ofNat 64 k).toNat < (basePtr + BitVec.ofNat 64 bs.length).toNat
        := by
      dsimp only [Arg.val] at hgeB; simpa [BitVec.ult] using hgeB
    have hkEq : k = bs.length := by
      have hnot : ¬ k < bs.length := fun h => hge ((ptr_lt_iff_nat hfit hkLe).mpr h); omega
    subst hkEq; have hdropNil : bs.drop bs.length = [] := List.drop_length; rw [hdropNil] at hsk
    have hnil : skipWsCommentsAux (inCBv == 1#64) [] = [] := (by cases (inCBv == 1#64) <;> rfl)
    rw [hnil] at hsk; exact hQ bs.length hik (Nat.le_refl _) (by rw [hdropNil, ← hsk])
/-! ## 3. `cpc_lrat_parse_nat_wp` & `cpc_lrat_parse_clause_wp` -/
public theorem cpc_lrat_parse_nat_wp (Γ : Env) (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) (hWs : Γ.Has
    "cpc_lrat_is_ws" cpcLratIsWsSpec) : ∀ xs m Q X, cpcLratParseNatSpec xs m Q X → Func.wp Γ
    cpc_lrat_parse_nat_body xs m Q X := by
  rintro ⟨ptr0, endPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨basePtr, bs, i, o0, o1, R, hfit, hiLe, hptr0, hend, houtFit, hm, hQ⟩
  subst hptr0; subst hend; have hret0 : Q (0#64, ()) m :=
    hQ 0#64 o0 o1 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hbsMem : (bytes basePtr bs ⋆ (array (t := i64) outPtr [o0, o1] ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have houtMem : (array (t := i64) outPtr [o0, o1] ⋆ (bytes basePtr bs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_lrat_parse_nat_body; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hlt0B => ?_)
  have hlt0 : (basePtr + BitVec.ofNat 64 i).toNat < (basePtr + BitVec.ofNat 64 bs.length).toNat :=
      by
    dsimp only [Arg.val] at hlt0B; simpa [BitVec.ule] using hlt0B
  have hiLt : i < bs.length := (ptr_lt_iff_nat hfit hiLe).mp hlt0
  have hdrop0 : bs.drop i = bs.getD i 0 :: bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hiLt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiLt, Option.getD_some]
  refine wp_call_rd_u8_0 hRdU8 i hbsMem rfl rfl hfit hiLt ?_
  let b0 := bs.getD i 0; have hb0Lt : b0.toNat < 256 := b0.toNat_lt
  have hb0Nat : (BitVec.ofNat 64 b0.toNat).toNat = b0.toNat := bv64_ofNat_toNat_of_lt (by omega)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hge48B => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hle57B => ?_)
  have hge48 : 48 ≤ b0.toNat := by
    dsimp only [Arg.val] at hge48B
    have h : ¬ (BitVec.ofNat 64 b0.toNat).ult 48#64 = true := (by simpa [b0] using hge48B)
    rw [BitVec.ult] at h; simp only [decide_eq_true_eq] at h
    rw [hb0Nat, show (48#64).toNat = 48 from rfl] at h; omega
  have hle57 : b0.toNat ≤ 57 := by
    dsimp only [Arg.val] at hle57B
    have h : ¬ (57#64 : BitVec 64).ult (BitVec.ofNat 64 b0.toNat) = true := by
      simpa [b0] using hle57B
    rw [BitVec.ult] at h; simp only [decide_eq_true_eq] at h
    rw [hb0Nat, show (57#64).toNat = 57 from rfl] at h; omega
  have hb0Dig : isDimacsDigit b0 = true := (dimacs_isDigit_iff b0).mp ⟨hge48, hle57⟩
  let acc0Bv : BitVec 64 := BitVec.ofNat 64 b0.toNat - 48#64
  have hacc0 : acc0Bv.toNat = b0.toNat - 48 := by
    dsimp only [acc0Bv]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hb0Nat, show (48#64).toNat = 48 from rfl]; exact hge48)),
      hb0Nat, show (48#64).toNat = 48 from rfl]
  have hparse0 : parseNat (bs.drop i) = parseDigitsAux acc0Bv.toNat (bs.drop (i + 1)) := by
    rw [hdrop0, parseNat_cons_digit hb0Dig, hacc0]
  c0_hstraight; refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (ptrBv, _bPrev, accBv, ()) ml =>
      ml = m ∧ ∃ k, i < k ∧ k ≤ bs.length ∧
        ptrBv = basePtr + BitVec.ofNat 64 k ∧ accBv.toNat < dimacsBound ∧
        parseNat (bs.drop i) = parseDigitsAux accBv.toNat (bs.drop k))
    (fun (ptrBv, _, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (basePtr + BitVec.ofNat 64 i + 1#64, BitVec.ofNat 64 b0.toNat, acc0Bv, ()) m
        ⟨rfl, i + 1, by omega, by omega, ptr_add1_eq,
          by unfold dimacsBound; omega, hparse0⟩)
    (fun J (ptrBv, _bPrev, accBv, ()) ml ⟨hml, k, hik, hkLe, hptrEq, haccB, hpEq⟩ ih => ?_)
  subst ml; subst hptrEq
  have hmeas : ∀ k', k < k' → k' ≤ bs.length → (basePtr + BitVec.ofNat 64 bs.length).toNat -
      (basePtr + BitVec.ofNat 64 k').toNat < (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr
      + BitVec.ofNat 64 k).toNat := by
    intro k' hlt hle
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_add_toNat
      (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_add_toNat
      (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega
  c0_hstraight; refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : (basePtr + BitVec.ofNat 64 k).toNat <
        (basePtr + BitVec.ofNat 64 bs.length).toNat := by
      dsimp only [Arg.val] at hltB; simpa [BitVec.ult] using hltB
    have hkLt : k < bs.length := (ptr_lt_iff_nat hfit hkLe).mp hlt
    have hdropK : bs.drop k = bs.getD k 0 :: bs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hkLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hkLt, Option.getD_some]
    refine wp_call_rd_u8_0 hRdU8 k hbsMem rfl rfl hfit hkLt ?_
    let b := bs.getD k 0; have hbLt : b.toNat < 256 := b.toNat_lt
    have hbNat : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := bv64_ofNat_toNat_of_lt (by omega)
    c0_hstraight; refine wp_join_state
      (fun _ : Unit => ())
      (fun _ m' => m' = m ∧ ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 57))
      (fun _ _ m' ⟨hm', _⟩ => by
        subst m'; try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hWs
        unfold cpcLratIsWsSpec; c0_hstraight
        refine wp_jnz_split' (fun hws1B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
        have hwsEq : (if (BitVec.ofNat 64 b.toNat).toNat = 32 ∨ (9 ≤ (BitVec.ofNat 64
            b.toNat).toNat ∧ (BitVec.ofNat 64 b.toNat).toNat ≤ 13) then 1#64 else 0#64) = 1#64 :=
          of_decide_eq_true (by dsimp [Arg.val] at hws1B; exact hws1B)
        have hbWs : isDimacsWs b = true := (dimacs_isWs_iff b).mp (by
          rw [hbNat] at hwsEq; split at hwsEq <;> first | assumption | contradiction)
        c0_hstraight; refine lrat_wp_store_array_u64 outPtr 0 (by simp) houtMem
          (by dsimp [Arg.val]; simp) fun m1 hm1 => ?_
        c0_hstraight; refine lrat_wp_store_array_u64 outPtr 1 (by simp) hm1
          (by dsimp [Arg.val]; rfl) fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound; exact hQ 1#64 accBv (basePtr + BitVec.ofNat 64 k) m2 (Or.inr rfl)
          (sep_cast hm2 (by ac_rfl)) fun _ => ⟨accBv.toNat, k, hik, hkLe, haccB,
            by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl,
            by rw [hpEq, hdropK, parseDigitsAux_cons_ws hbWs, ← hdropK]⟩)
      (fun Jnd hJnd => ?_)
    refine wp_jnz_split' (fun hge48B => ?_) (fun hlt48B => by
      c0_hfast_nogrp_nobound; dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hlt48B
      have h : (48#64 : BitVec 64).ule (BitVec.ofNat 64 b.toNat) = false := by
        simpa [b] using hlt48B
      rw [BitVec.ule, decide_eq_false_iff_not, hbNat, show (48#64).toNat = 48 from rfl] at h
      exact hJnd () m ⟨rfl, by omega⟩)
    c0_hstraight
    refine wp_jnz_split' (fun hle57B => ?_) (fun hgt57B => by
      c0_hfast_nogrp_nobound; dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hgt57B
      have h : (BitVec.ofNat 64 b.toNat).ule 57#64 = false := (by simpa [b] using hgt57B)
      rw [BitVec.ule, decide_eq_false_iff_not, hbNat, show (57#64).toNat = 57 from rfl] at h
      exact hJnd () m ⟨rfl, by omega⟩)
    have hge48' : 48 ≤ b.toNat := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hge48B
      have h : (48#64 : BitVec 64).ule (BitVec.ofNat 64 b.toNat) = true := by
        simpa [b] using hge48B
      rw [BitVec.ule, decide_eq_true_eq, hbNat, show (48#64).toNat = 48 from rfl] at h; exact h
    have hle57' : b.toNat ≤ 57 := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hle57B
      have h : (BitVec.ofNat 64 b.toNat).ule 57#64 = true := (by simpa [b] using hle57B)
      rw [BitVec.ule, decide_eq_true_eq, hbNat, show (57#64).toNat = 57 from rfl] at h; exact h
    have hbDig : isDimacsDigit b = true := (dimacs_isDigit_iff b).mp ⟨hge48', hle57'⟩; c0_hstraight
    let accN : BitVec 64 := accBv * 10#64 + (BitVec.ofNat 64 b.toNat - 48#64)
    have haccNEq : accN.toNat = accBv.toNat * 10 + (b.toNat - 48) := by
      dsimp only [accN]; unfold dimacsBound at haccB
      have h1 : (accBv * 10#64).toNat = accBv.toNat * 10 := by
        simp only [BitVec.toNat_mul, show (10#64).toNat = 10 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have h2 : (BitVec.ofNat 64 b.toNat - 48#64).toNat = b.toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [hbNat, show (48#64).toNat = 48 from rfl]; exact hge48')),
          hbNat, show (48#64).toNat = 48 from rfl]
      rw [bv64_add_toNat (by rw [h1, h2]; omega), h1, h2]
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun haccLtB => ?_)
    have haccNB : accN.toNat < dimacsBound := by
      dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at haccLtB
      have h : (0x10000000#64 : BitVec 64).ule accN = false := (by simpa [accN, b] using haccLtB)
      rw [BitVec.ule, decide_eq_false_iff_not,
        show (0x10000000#64).toNat = dimacsBound from rfl] at h; omega
    c0_hfast_nogrp_nobound
    exact ih (basePtr + BitVec.ofNat 64 k + 1#64, BitVec.ofNat 64 b.toNat, accN, ()) m
      (by dsimp only; rw [ptr_add1_eq]; exact hmeas (k + 1) (by omega) (by omega))
      ⟨rfl, k + 1, by omega, by omega, ptr_add1_eq, haccNB,
        by rw [hpEq, hdropK, parseDigitsAux_cons_digit hbDig (by rwa [← haccNEq]), ← haccNEq]⟩
  · have hge : ¬ (basePtr + BitVec.ofNat 64 k).toNat <
        (basePtr + BitVec.ofNat 64 bs.length).toNat := by
      dsimp only [Arg.val] at hgeB; simpa [BitVec.ult] using hgeB
    have hkEq : k = bs.length := by
      have hnot : ¬ k < bs.length := fun h => hge ((ptr_lt_iff_nat hfit hkLe).mpr h); omega
    subst hkEq; c0_hstraight; refine lrat_wp_store_array_u64 outPtr 0 (by simp) houtMem
      (by dsimp [Arg.val]; simp) fun m1 hm1 => ?_
    c0_hstraight; refine lrat_wp_store_array_u64 outPtr 1 (by simp) hm1
      (by dsimp [Arg.val]; rfl) fun m2 hm2 => ?_
    c0_hfast_nogrp_nobound
    exact hQ 1#64 accBv (basePtr + BitVec.ofNat 64 bs.length) m2 (Or.inr rfl)
      (sep_cast hm2 (by ac_rfl)) fun _ => ⟨accBv.toNat, bs.length, hik, Nat.le_refl _, haccB,
        by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl,
        by rw [hpEq, List.drop_length]; rfl⟩
public theorem cpc_lrat_parse_clause_wp (Γ : Env) (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hNat : Γ.Has "cpc_lrat_parse_nat"
    cpcLratParseNatSpec) : ∀ xs m Q X, cpcLratParseClauseSpec xs m Q X → Func.wp Γ
    cpc_lrat_parse_clause_body xs m Q X := by
  rintro ⟨ptr0, endPtr, mvBv, clBuf, clCapBv, outPtr, ⟨⟩⟩ m Q X ⟨basePtr, bs, i, clWs0, o0_0, o1_0,
    R, hfit, hiLe, hptr0, hend, hcap, hclFit, houtFit, hmv, hm, hQ⟩
  subst hptr0; subst hend
  have hret0 : ∀ o0c o1c clWsC m', clWsC.length = clWs0.length → (bytes basePtr bs ⋆ array (t :=
    i64) clBuf clWsC ⋆ array (t := i64) outPtr [o0c, o1c] ⋆ R) m' → Q (0#64, ()) m' := fun o0c o1c
    clWsC m' hL hm' => hQ 0#64 o0c o1c clWsC m' (Or.inl rfl) hL hm' (fun h => absurd h (by decide))
  unfold Func.wp cpc_lrat_parse_clause_body
  refine wp_loop_inv (ts := [i64, i64]) (fun (ptrBv, nBv, ()) ml => ∃ (k : Nat) (clWsC : List
    (BitVec 64)) (o0c o1c : BitVec 64), i ≤ k ∧ k ≤ bs.length ∧ ptrBv = basePtr + BitVec.ofNat 64 k
    ∧ nBv.toNat ≤ clWs0.length ∧ clWsC.length = clWs0.length ∧
        (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆
          array (t := i64) outPtr [o0c, o1c] ⋆ R) ml ∧
        (∀ res,
          parseClauseAux (bs.length - k + 1) mvBv.toNat
            ((clWsC.take nBv.toNat).map decodeLratClCode).reverse (bs.drop k) = some res →
          parseClause mvBv.toNat (bs.drop i) = some res))
    (fun (ptrBv, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound; refine hJ (basePtr + BitVec.ofNat 64 i, 0#64, ()) m
        ⟨i, clWs0, o0_0, o1_0, Nat.le_refl _, hiLe, rfl, Nat.zero_le _, rfl, hm, fun res h => ?_⟩
      unfold parseClause; rw [List.length_drop]; exact h)
    (fun J (ptrBv, nBv, ()) ml ⟨k, clWsC, o0c, o1c, hik, hkLe, hptrEq, hnLe, hclL, hmL, hinv⟩ ih =>
      ?_)
  subst hptrEq; have hret0L : Q (0#64, ()) ml := hret0 o0c o1c clWsC ml hclL hmL
  have hmeas : ∀ k', k < k' → k' ≤ bs.length → (basePtr + BitVec.ofNat 64 bs.length).toNat -
      (basePtr + BitVec.ofNat 64 k').toNat < (basePtr + BitVec.ofNat 64 bs.length).toNat - (basePtr
      + BitVec.ofNat 64 k).toNat := by
    intro k' hlt hle
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_add_toNat
      (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_add_toNat
      (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega), bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0L)
  have hbsL : (bytes basePtr bs ⋆ (array (t := i64) clBuf clWsC ⋆
      array (t := i64) outPtr [o0c, o1c] ⋆ R)) ml := sep_cast hmL (by ac_rfl)
  try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSkip
  refine ⟨basePtr, bs, k, _, hfit, hkLe, rfl, rfl, hbsL, fun k1 hk1Ge hk1Le hskip1 => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0L) (fun hlt1B => ?_)
  have hlt1 : (basePtr + BitVec.ofNat 64 k1).toNat < (basePtr + BitVec.ofNat 64 bs.length).toNat :=
      by
    dsimp only [Arg.val] at hlt1B; simpa [BitVec.ule] using hlt1B
  have hk1Lt : k1 < bs.length := (ptr_lt_iff_nat hfit hk1Le).mp hlt1
  have hdrop1 : bs.drop k1 = bs.getD k1 0 :: bs.drop (k1 + 1) := by
    rw [List.drop_eq_getElem_cons hk1Lt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk1Lt, Option.getD_some]
  refine wp_call_rd_u8_0 hRdU8 k1 hbsL rfl rfl hfit hk1Lt ?_
  let b := bs.getD k1 0; have hbLt : b.toNat < 256 := b.toNat_lt; c0_hstraight
  refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) (fun p m' => m' = ml ∧
    ((p.2 = 0#64 ∧ p.1 = basePtr + BitVec.ofNat 64 k1 ∧ b ≠ 45) ∨ (p.2 = 1#64 ∧ p.1 = basePtr +
    BitVec.ofNat 64 (k1 + 1) ∧ b = 45)))
    (fun _ (ptr2, isNeg) m' ⟨hm', hcase⟩ => by
      subst m'; let k2 := if isNeg = 0#64 then k1 else k1 + 1
      have hptr2 : ptr2 = basePtr + BitVec.ofNat 64 k2 := by
        rcases hcase with ⟨rfl, hp, _⟩ | ⟨rfl, hp, _⟩
        · simpa [k2] using hp
        · simpa [k2, show (1#64 = 0#64) ↔ False by decide] using hp
      have hk2Le : k2 ≤ bs.length := by
        rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [k2] <;> omega
      have hmNat : (bytes basePtr bs ⋆ array (t := i64) outPtr [o0c, o1c] ⋆
          (array (t := i64) clBuf clWsC ⋆ R)) ml := sep_cast hmL (by ac_rfl)
      try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNat
      refine ⟨basePtr, bs, k2, o0c, o1c, _, hfit, hk2Le, hptr2, rfl, houtFit, hmNat,
        fun rcN o0n o1n m1 h01N hm1 hnatOk => ?_⟩
      have hm1' : (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆
          array (t := i64) outPtr [o0n, o1n] ⋆ R) m1 := sep_cast hm1 (by ac_rfl)
      c0_hstraight; refine wp_jnz_split'
        (fun _ => by c0_hfast_nogrp_nobound; exact hret0 o0n o1n clWsC m1 hclL hm1')
        (fun hrcNNeB => ?_)
      have hrcNNe : rcN ≠ 0#64 := of_decide_eq_false (by dsimp [Arg.val] at hrcNNeB; exact hrcNNeB)
      obtain ⟨vNat, k3, hk3Gt, hk3Le, hvB, ho0n, ho1n, hparseN⟩ :=
        hnatOk (h01N.resolve_left hrcNNe)
      have hout1 : (array (t := i64) outPtr [o0n, o1n] ⋆ (bytes basePtr bs ⋆ array (t := i64) clBuf
        clWsC ⋆ R)) m1 := sep_cast hm1' (by ac_rfl)
      c0_hstraight
      refine lrat_wp_load_array_u64 outPtr 0 (by simp) hout1 (by dsimp [Arg.val]; simp) ?_
      c0_hstraight; refine lrat_wp_load_array_u64 outPtr 1 (by simp) hout1 (by dsimp [Arg.val]; rfl)
        ?_
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have hvToNat : o0n.toNat = vNat := by
        rw [ho0n, bv64_ofNat_toNat_of_lt (by unfold dimacsBound at hvB; omega)]
      c0_hstraight; refine wp_join_state
        (fun _ : Unit => ())
        (fun _ m2 => m2 = m1 ∧ ¬ (isNeg = 0#64 ∧ vNat = 0))
        (fun _ _ m2 ⟨hm2, _⟩ => by
          subst m2; have hret0_1 : Q (0#64, ()) m1 := hret0 o0n o1n clWsC m1 hclL hm1'
          c0_hstraight; refine wp_jnz_split'
            (fun _ => by c0_hfast_nogrp_nobound; exact hret0_1)
            (fun hvGe1B => ?_)
          c0_hstraight; refine wp_jnz_split'
            (fun _ => by c0_hfast_nogrp_nobound; exact hret0_1)
            (fun hvLeMvB => ?_)
          c0_hstraight; refine wp_jnz_split'
            (fun _ => by c0_hfast_nogrp_nobound; exact hret0_1)
            (fun hnLtCapB => ?_)
          have hvGe1 : 1 ≤ vNat := by
            have h : ¬ o0n.toNat < 1 := by
              dsimp only [Arg.val] at hvGe1B; simpa [BitVec.ult] using hvGe1B
            omega
          have hvLeMv : vNat ≤ mvBv.toNat := by
            have h : ¬ mvBv.toNat < o0n.toNat := by
              dsimp only [Arg.val] at hvLeMvB; simpa [BitVec.ult] using hvLeMvB
            omega
          have hnLtCl : nBv.toNat < clWsC.length := by
            have h : nBv.toNat < clCapBv.toNat := by
              dsimp only [Arg.val] at hnLtCapB; simpa [BitVec.ule] using hnLtCapB
            rwa [hclL, ← hcap]
          have hclM1 : (array (t := i64) clBuf clWsC ⋆ (bytes basePtr bs ⋆ array (t := i64) outPtr
            [o0n, o1n] ⋆ R)) m1 := sep_cast hm1' (by ac_rfl); c0_hstraight
          have hmulN8 : nBv * 8#64 = BitVec.ofNat 64 (8 * nBv.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [bv64_mul8_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
          refine lrat_wp_store_array_u64 clBuf nBv.toNat hnLtCl hclM1
            (by dsimp [Arg.val]; rw [hmulN8]) fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound; let code : BitVec 64 := isNeg ||| (o0n <<< (OfNat.ofNat 1 : Nat))
          let clWsN := clWsC.set nBv.toNat code
          have hclNL : clWsN.length = clWs0.length := (by simp [clWsN, hclL])
          have hn1 : (nBv + 1#64).toNat = nBv.toNat + 1 := by
            rw [bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)]; rfl
          have hk3GtK : k < k3 := by
            rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [k2] at hk3Gt <;> omega
          refine ih (o1n, nBv + 1#64, ()) m2
            (by dsimp only; rw [ho1n]; exact hmeas k3 hk3GtK hk3Le)
            ⟨k3, clWsN, o0n, o1n, by omega, hk3Le, ho1n, by omega, hclNL,
              sep_cast hm2 (by ac_rfl), fun res hres => ?_⟩
          have hcodeEq : code = (BitVec.ofNat 64 vNat <<< (1 : Nat)) ||| isNeg := by
            dsimp only [code]; rw [ho0n, BitVec.or_comm]
          have hdec : decodeLratClCode code = (vNat, isNeg == 0#64) := by
            rw [hcodeEq]; exact decodeLratClCode_encode (by unfold dimacsBound at hvB; omega)
              (by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
                    first | (left; rfl) | (right; rfl))
          have htake : ((clWsN.take (nBv + 1#64).toNat).map decodeLratClCode).reverse = (vNat,
              isNeg == 0#64) :: ((clWsC.take nBv.toNat).map decodeLratClCode).reverse := by
            rw [hn1, list_take_set_snoc clWsC nBv.toNat code hnLtCl, List.map_append,
              List.map_singleton, hdec, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
          rw [htake] at hres
          have hres' : parseClauseAux (bs.length - k) mvBv.toNat ((vNat, isNeg == 0#64) ::
              ((clWsC.take nBv.toNat).map decodeLratClCode).reverse) (bs.drop k3) = some res := by
            rw [parseClauseAux_fuel_irrel (f1 := bs.length - k) (f2 := bs.length - k3 + 1)
              (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]; exact hres
          refine hinv res ?_; rw [show bs.length - k + 1 = (bs.length - k) + 1 by omega]
          rcases hcase with ⟨rfl, _, hbNe45⟩ | ⟨rfl, _, hbEq45⟩
          · rw [parseClauseAux_succ_pos (hskip1.symm.trans hdrop1) hbNe45]
            have hpn : parseNat (b :: bs.drop (k1 + 1)) = some (vNat, bs.drop k3) := by
              have h1 := hparseN; have hk2Eq : k2 = k1 := rfl; rw [hk2Eq, hdrop1] at h1; exact h1
            rw [hpn]; cases vNat with
            | zero => omega
            | succ v' =>
              have hcond : (1 ≤ v' + 1 && v' + 1 ≤ mvBv.toNat) = true := (by simp; omega)
              simp only [hcond, ↓reduceIte]; exact hres'
          · have hsw45 : skipWsComments (bs.drop k) = 45 :: bs.drop (k1 + 1) := by
              rw [← hskip1, hdrop1]; change b :: _ = _; rw [hbEq45]
            rw [parseClauseAux_succ_45 hsw45]
            have hpn : parseNat (bs.drop (k1 + 1)) = some (vNat, bs.drop k3) := by
              simpa [k2, show (1#64 = 0#64) ↔ False by decide] using hparseN
            rw [hpn]
            have hcond : (1 ≤ vNat && vNat ≤ mvBv.toNat) = true := (by simp [hvGe1, hvLeMv])
            simp only [hcond, ↓reduceIte]; simpa using hres')
        (fun Jnz hJnz => ?_)
      refine wp_jnz_split' (fun his0B => ?_) (fun hisNe0B => by
        c0_hfast_nogrp_nobound; have hne : isNeg ≠ 0#64 :=
          of_decide_eq_false (by dsimp [Arg.val] at hisNe0B; exact hisNe0B)
        exact hJnz () m1 ⟨rfl, fun ⟨h, _⟩ => hne h⟩)
      c0_hstraight
      refine wp_jnz_split' (fun hv0B => ?_) (fun hvNe0B => by
        c0_hfast_nogrp_nobound
        have hne : o0n ≠ 0#64 := of_decide_eq_false (by dsimp [Arg.val] at hvNe0B; exact hvNe0B)
        exact hJnz () m1 ⟨rfl, fun ⟨_, h⟩ => hne (by rw [ho0n, h])⟩)
      have his0 : isNeg = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at his0B; exact his0B)
      have hv0 : o0n = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hv0B; exact hv0B)
      have hvNat0 : vNat = 0 := (by rw [← hvToNat, hv0]; rfl); c0_hstraight
      refine lrat_wp_store_array_u64 outPtr 0 (by simp) hout1
        (by dsimp [Arg.val]; simp) fun m2 hm2 => ?_
      c0_hstraight; refine lrat_wp_store_array_u64 outPtr 1 (by simp) hm2
        (by dsimp [Arg.val]; rfl) fun m3 hm3 => ?_
      c0_hfast_nogrp_nobound
      refine hQ 1#64 nBv o1n clWsC m3 (Or.inr rfl) hclL (sep_cast hm3 (by ac_rfl)) fun _ => ?_
      have hbNe45 : b ≠ 45 := by
        rcases hcase with ⟨_, _, hne⟩ | ⟨h1, _, _⟩
        · exact hne
        · rw [his0] at h1; cases h1
      have hk3GtI : i < k3 := by
        rcases hcase with ⟨_, _, _⟩ | ⟨h1, _, _⟩
        · simp [k2, his0] at hk3Gt; omega
        · rw [his0] at h1; cases h1
      have hstep : parseClauseAux (bs.length - k + 1) mvBv.toNat ((clWsC.take nBv.toNat).map
          decodeLratClCode).reverse (bs.drop k) = some (CNF.Clause.ofLiterals ((clWsC.take
          nBv.toNat).map decodeLratClCode), bs.drop k3) := by
        rw [show bs.length - k + 1 = (bs.length - k) + 1 by omega,
          parseClauseAux_succ_pos (hskip1.symm.trans hdrop1) hbNe45]
        have hpn : parseNat (b :: bs.drop (k1 + 1)) = some (0, bs.drop k3) := by
          have h1 := hparseN; have hk2Eq : k2 = k1 := (by simp [k2, his0])
          rw [hk2Eq, hdrop1, hvNat0] at h1; exact h1
        rw [hpn, List.reverse_reverse]; rfl
      exact ⟨nBv.toNat, k3, CNF.Clause.ofLiterals ((clWsC.take nBv.toNat).map decodeLratClCode),
        hk3GtI, hk3Le, by omega,
        by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], ho1n, hinv _ hstep,
        by simp⟩)
    (fun J2 hJ2 => ?_)
  refine wp_jnz_split' (fun hb45B => ?_) (fun hbNe45B => ?_)
  · c0_hfast_nogrp_nobound
    have hbEq : b = 45 := by
      have heq : BitVec.ofNat 64 b.toNat = 45#64 :=
        of_decide_eq_true (by dsimp [Arg.val] at hb45B; exact hb45B)
      have hn := congrArg BitVec.toNat heq; rw [bv64_ofNat_toNat_of_lt (by omega)] at hn
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
    exact hJ2 (basePtr + BitVec.ofNat 64 k1 + 1#64, 1#64) ml ⟨rfl, Or.inr ⟨rfl, ptr_add1_eq, hbEq⟩⟩
  · c0_hfast_nogrp_nobound
    have hbNe : b ≠ 45 := by
      intro h45
      have hne : BitVec.ofNat 64 b.toNat ≠ 45#64 :=
        of_decide_eq_false (by dsimp [Arg.val] at hbNe45B; exact hbNe45B)
      exact hne (by rw [h45]; rfl)
    exact hJ2 (basePtr + BitVec.ofNat 64 k1, 0#64) ml ⟨rfl, Or.inl ⟨rfl, rfl, hbNe⟩⟩
/-! ## 4. `LitMap` Decoding, Pooled-Child Read, & `cpc_lrat_lit_in_clause_wp` -/
private theorem litMapEntry_ofBytesLE?_drop {bs : List UInt8} {off : Nat} (hbnd : off + 8 ≤
    bs.length) : LitMapEntry.ofBytesLE? ((bs.drop off).take 8) = some ⟨UInt32.ofNat (auxRd32 bs
    off).toNat, UInt32.ofNat (auxRd32 bs (off + 4)).toNat⟩ := by
  have hu0 := u32OfBytesLE?_drop_word (bs := bs.drop off) (w := 0) (by simp; omega)
  have hu1 := u32OfBytesLE?_drop_word (bs := bs.drop (off + 4)) (w := 0) (by simp; omega)
  simp only [Nat.mul_zero, List.drop_zero] at hu0 hu1
  rw [← auxRd32_eq_u32AtBytes (bs.drop off) 0, auxRd32_drop, Nat.add_zero] at hu0
  rw [← auxRd32_eq_u32AtBytes (bs.drop (off + 4)) 0, auxRd32_drop, Nat.add_zero] at hu1
  have hlen8 : ((bs.drop off).take 8).length = 8 := List.length_take_of_le (by simp; omega)
  rcases h8 : (bs.drop off).take 8 with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [h8] at hlen8; simp at hlen8)
  have ht0 : (bs.drop off).take 4 = [b0, b1, b2, b3] := by
    have h := congrArg (List.take 4) h8; rwa [List.take_take, show min 4 8 = 4 from rfl] at h
  have ht1 : (bs.drop (off + 4)).take 4 = [b4, b5, b6, b7] := by
    have h := congrArg (List.drop 4) h8
    have hd : ((bs.drop off).take 8).drop 4 = (bs.drop (off + 4)).take 4 := by
      rw [List.drop_take, List.drop_drop, show off + 4 = 4 + off by omega]
    rwa [hd] at h
  rw [ht0] at hu0; rw [ht1] at hu1; unfold LitMapEntry.ofBytesLE?; simp [hu0, hu1]
private theorem decodeLitMapAux_of_len :
    ∀ (k : Nat) (bs : List UInt8) (acc : List LitMapEntry),
      bs.length = 8 * k →
      decodeLitMapAux k bs acc =
        some (acc.reverse ++ (List.range k).map fun j =>
          ⟨UInt32.ofNat (auxRd32 bs (8 * j)).toNat,
           UInt32.ofNat (auxRd32 bs (8 * j + 4)).toNat⟩)
  | 0, bs, acc, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [decodeLitMapAux]
  | k + 1, bs, acc, hlen => by
    have h8 : ¬ bs.length < litMapEntryBytes := (by unfold litMapEntryBytes; omega)
    have he := litMapEntry_ofBytesLE?_drop (bs := bs) (off := 0) (by omega)
    simp only [List.drop_zero, Nat.zero_add] at he
    have hdLen : (bs.drop litMapEntryBytes).length = 8 * k := by
      rw [List.length_drop]; unfold litMapEntryBytes; omega
    have ih := decodeLitMapAux_of_len k (bs.drop litMapEntryBytes)
      (⟨UInt32.ofNat (auxRd32 bs 0).toNat, UInt32.ofNat (auxRd32 bs 4).toNat⟩ :: acc) hdLen
    unfold decodeLitMapAux; simp only [h8, ↓reduceIte]
    change (match LitMapEntry.ofBytesLE? (bs.take 8) with
      | some e => decodeLitMapAux k (bs.drop litMapEntryBytes) (e :: acc)
      | none => none) = _
    rw [he]; dsimp only; rw [ih]; congr 1
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]; congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1; apply List.map_congr_left
    intro j _; dsimp only [Function.comp, litMapEntryBytes]
    rw [auxRd32_drop, auxRd32_drop,
      show 8 + 8 * j = 8 * (j + 1) by omega,
      show 8 + (8 * j + 4) = 8 * (j + 1) + 4 by omega]
public theorem lrat_decodeLitMap?_of_bound {aux : List UInt8} {off n : Nat} (hbnd : off + 8 * n ≤
    aux.length) : ∃ litMap : Array LitMapEntry, decodeLitMap? aux off n = some litMap ∧ litMap.size
    = n ∧ ∀ j (_hj : j < n), litMap[j]? = some ⟨UInt32.ofNat (auxRd32 aux (off + 8 * j)).toNat,
    UInt32.ofNat (auxRd32 aux (off + 8 * j + 4)).toNat⟩ := by
  have hbnd' : off + litMapEntryBytes * n ≤ aux.length := (by simpa [litMapEntryBytes] using hbnd)
  let sl := sliceBytes aux off (litMapEntryBytes * n)
  have hslLen : sl.length = 8 * n := by
    dsimp only [sl, sliceBytes, litMapEntryBytes]; exact List.length_take_of_le (by simp; omega)
  have haux := decodeLitMapAux_of_len n sl [] hslLen
  let entries : List LitMapEntry := (List.range n).map fun j => ⟨UInt32.ofNat (auxRd32 aux (off + 8
      * j)).toNat, UInt32.ofNat (auxRd32 aux (off + 8 * j + 4)).toNat⟩
  have hEq : ((List.range n).map fun j => (⟨UInt32.ofNat (auxRd32 sl (8 * j)).toNat, UInt32.ofNat
      (auxRd32 sl (8 * j + 4)).toNat⟩ : LitMapEntry)) = entries := by
    apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj; dsimp only [sl, sliceBytes, litMapEntryBytes]
    rw [auxRd32_take (by omega), auxRd32_take (by omega),
      auxRd32_drop, auxRd32_drop, Nat.add_assoc]
  refine ⟨entries.toArray, ?_, by simp [entries], fun j hj => ?_⟩
  · unfold decodeLitMap?; simp only [hbnd', ↓reduceIte]
    change (decodeLitMapAux n sl []).map List.toArray = some entries.toArray
    rw [haux, List.reverse_nil, List.nil_append, hEq]; rfl
  · rw [Array.getElem?_eq_getElem (by simp [entries]; exact hj)]; simp [entries]
private theorem decodeLitMap?_inv {aux : List UInt8} {off n : Nat} {litMap : Array LitMapEntry}
    (hdec : decodeLitMap? aux off n = some litMap) : off + 8 * n ≤ aux.length ∧ litMap.size = n ∧ ∀
    j (_hj : j < n), litMap[j]? = some ⟨UInt32.ofNat (auxRd32 aux (off + 8 * j)).toNat,
    UInt32.ofNat (auxRd32 aux (off + 8 * j + 4)).toNat⟩ := by
  have hbnd : off + 8 * n ≤ aux.length := by
    unfold decodeLitMap? at hdec
    split at hdec
    · simpa [litMapEntryBytes] using ‹_›
    · cases hdec
  obtain ⟨lm', hdec', hsz, hget⟩ := lrat_decodeLitMap?_of_bound hbnd
  have hEq : litMap = lm' := Option.some.inj (hdec.symm.trans hdec'); subst hEq
  exact ⟨hbnd, hsz, hget⟩
public theorem lrat_nodeRec?_some_of_lt {p : Prob} {c : Cert} {nid : Nat} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr := by
  unfold DagView.nodeRec?; by_cases hlt : nid < p.nodes.size
  · exact ⟨p.nodes[nid], by simp [hlt]⟩
  · have hltX : nid - p.nodes.size < c.nodesX.size := by
      dsimp only [DagView.nNodes] at hnid; omega
    exact ⟨c.nodesX[nid - p.nodes.size], by simp [hlt, hltX]⟩
public theorem lrat_wp_call_pool_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr :
    BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array
    SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx :
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) {nid idx : Nat}
    (_hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode
    nid).size) {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 →
    Prop} (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (hbase : aBase.val =
    rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = idx) (hk :
    wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) : wp Γ Q X
    (Expr.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hctx with ⟨hdag, hsp, hdc, _, _, _⟩
  have hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64 := hdag.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  by_cases hltP : nid < p.nodes.size
  · have hnotGe : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = false := by
      rw [← hpHdr, ← hnP]; exact decide_eq_false (by omega)
    have hpoolEq : (⟨p, c⟩ : DagView).poolForNode nid = p.pool := by
      simp [DagView.poolForNode, hltP]
    have hidxP : idx < p.pool.size := (by rwa [← hpoolEq])
    rcases prob_pool_eq_u32AtBytes hsp hidxP with ⟨hmod4, hbndP, hvalP⟩
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := sep_cast hm (by ac_rfl)
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, _, ?_, hin0Fit, ?_, hmIn0, ?_⟩
    · rw [hbase, hnotGe]; unfold rawLocalPoolBase; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hpHdr]; congr 1; congr 1; omega
    · rw [haIdx]; omega
    · dsimp only
      have helem : BitVec.ofNat 32 (u32AtBytes in0 (p.header.layout.poolOff / 4 + aIdx.val.toNat))
          = (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
        have h1 : (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx) = p.pool[idx]'hidxP := by
          simp [DagView.poolForNode, hltP]
        rw [h1, hvalP, haIdx]; rfl
      rwa [helem]
  · have hGe : decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid) = true := by
      rw [← hpHdr, ← hnP]; exact decide_eq_true (by omega)
    have hpoolEq : (⟨p, c⟩ : DagView).poolForNode nid = c.poolX := by
      simp [DagView.poolForNode, hltP]
    have hidxC : idx < c.poolX.size := (by rwa [← hpoolEq])
    rcases cert_poolX_eq_u32AtBytes hdc hidxC with ⟨hmod4, hbndC, hvalC⟩
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := sep_cast hm (by ac_rfl)
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, _, ?_, hcertFit, ?_, hmCert, ?_⟩
    · rw [hbase, hGe]; unfold rawLocalPoolBase; simp only [↓reduceIte]
      rw [← hcHdr]; congr 1; congr 1; omega
    · rw [haIdx]; omega
    · dsimp only
      have helem : BitVec.ofNat 32 (u32AtBytes cert (c.header.layout.poolXOff / 4 +
          aIdx.val.toNat)) = (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec := by
        have h1 : (((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx) = c.poolX[idx]'hidxC := by
          simp [DagView.poolForNode, hltP]
        rw [h1, hvalC, haIdx]; rfl
      rwa [helem]
public theorem cpc_lrat_lit_in_clause_wp (Γ : Env) (hUnwrap : Γ.Has "cpc_unwrap_not"
    cpcUnwrapNotSpec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) : ∀ xs m Q X,
    cpcLratLitInClauseSpec xs m Q X → Func.wp Γ cpc_lrat_lit_in_clause_body xs m Q X := by
  rintro ⟨workPtr, lmPtr, nLits, clInfo, tidBv, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, st, lmOff, litMap, clBuf, nCl, w2, clWs, F,
     hctx, hstEq, htidLt, hlmPtr, hlmBnd, hdecLm, _hLmValid, hnClLe, _hclFit, _hinfoFit, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases hctx with ⟨hdag, hsp, hdc, hvt, hsb, hdtWf⟩
  have hctx' : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes :=
    ⟨hdag, hsp, hdc, hvt, hsb, hdtWf⟩
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  rcases cert_aux_eq_drop_take hdc with ⟨hauxLen, _, hauxEq⟩
  rcases decodeLitMap?_inv hdecLm with ⟨hlmAuxBnd, hlmSz, hlmGet⟩
  have hmSt : (bytes workPtr st.toBytes ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ array (t := i64)
    clInfo [clBuf, nCl, w2] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmInfo : (array (t := i64) clInfo [clBuf, nCl, w2] ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert
    ⋆ bytes workPtr st.toBytes ⋆ array (t := i64) clBuf clWs ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmCl : (array (t := i64) clBuf clWs ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr
    st.toBytes ⋆ array (t := i64) clInfo [clBuf, nCl, w2] ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (bytes workPtr st.toBytes ⋆ array (t :=
    i64) clInfo [clBuf, nCl, w2] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ array (t :=
    i64) clInfo [clBuf, nCl, w2] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hstIn0 : st.in0_ptr = in0Ptr := (by rw [hstEq]; rfl)
  have hstCert : st.cert_ptr = certPtr := (by rw [hstEq]; rfl)
  unfold Func.wp cpc_lrat_lit_in_clause_body; try c0_hstraight
  refine lrat_wp_load_array_u64 clInfo 0 (by simp) hmInfo (by dsimp [Arg.val]; simp) ?_
  c0_hstraight
  refine lrat_wp_load_array_u64 clInfo 1 (by simp) hmInfo (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  try c0_hstraight; rw [hstCert]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx', htidLt, hmDag, ?_⟩
  let innerBv : BitVec 32 := match dagUnwrapNot? d tidBv.toNat with
    | some a => a.toBitVec | none => 0xFFFFFFFF#32
  c0_hstraight; refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ nCl.toNat)
    (fun (iBv, ()) _ => nCl.toNat - iBv.toNat)
    (fun Ji hJi => by c0_hfast_nogrp_nobound; exact hJi (0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
    (fun Ji (iBv, ()) ml ⟨hmlI, hiLe⟩ ihI => ?_)
  subst ml; c0_hstraight
  refine wp_jnz_split' (fun hiLtB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
  have hiLt : iBv.toNat < nCl.toNat := by
    dsimp only [Arg.val] at hiLtB; simpa [BitVec.ult] using hiLtB
  have hiCl : iBv.toNat < clWs.length := Nat.lt_of_lt_of_le hiLt hnClLe
  have hiMul8 : iBv * 8#64 = BitVec.ofNat 64 (8 * iBv.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_mul8_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  try c0_hstraight
  refine lrat_wp_load_array_u64 clBuf iBv.toNat hiCl hmCl (by dsimp [Arg.val]; rw [hiMul8]) ?_
  let code := clWs[iBv.toNat]'hiCl
  have hcodeMem : code ∈ clWs.take nCl.toNat := by
    rw [List.mem_iff_getElem]; exact ⟨iBv.toNat, by rw [List.length_take]; omega, by simp [code]⟩
  c0_hstraight; refine wp_loop_inv (ts := [i64])
    (fun (jBv, ()) ml => ml = m ∧ jBv.toNat ≤ nLits.toNat)
    (fun (jBv, ()) _ => nLits.toNat - jBv.toNat)
    (fun Jj hJj => by c0_hfast_nogrp_nobound; exact hJj (0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
    (fun Jj (jBv, ()) ml ⟨hmlJ, hjLe⟩ ihJ => ?_)
  subst ml; c0_hstraight
  refine wp_jnz_split' (fun hjLtB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := by
      rw [bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)]; rfl
    exact ihI (iBv + 1#64, ()) m (by dsimp only; rw [hi1]; omega) ⟨rfl, by omega⟩)
  have hjLt : jBv.toNat < nLits.toNat := by
    dsimp only [Arg.val] at hjLtB; simpa [BitVec.ult] using hjLtB
  have hjShl3 : (jBv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * jBv.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; change jBv.toNat * 8 % 2 ^ 64 = 8 * jBv.toNat
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hjShl3_4 : ∀ (v4 : BitVec 64), v4 = 4#64 → ((jBv <<< (OfNat.ofNat 3 : Nat)) + v4).toNat = 8
      * jBv.toNat + 4 := by
    intro v4 hv4; subst hv4
    rw [bv64_add_toNat (by rw [hjShl3, show (4#64).toNat = 4 from rfl]; omega),
      hjShl3, show (4#64).toNat = 4 from rfl]
  refine wp_join_state (fun jN : BitVec 64 => (jN, ())) (fun jN m' => m' = m ∧ jN.toNat ≤
    nLits.toNat ∧ jBv.toNat < jN.toNat)
    (fun _ jN m' ⟨hm', hjN, hgt⟩ => by
      subst m'; c0_hfast_nogrp_nobound; exact ihJ (jN, ()) m (by dsimp only; omega) ⟨rfl, hjN⟩)
    (fun JjN hJjN => ?_)
  try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
  refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtr, hcertFit,
    by rw [hjShl3]; omega, hmCert, ?_⟩
  dsimp only; c0_hstraight
  refine wp_jnz_split' (fun hvEqB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound
    have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := by
      rw [bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)]; rfl
    exact hJjN (jBv + 1#64) m ⟨rfl, by omega, by omega⟩)
  have hvEq : auxRd32 cert (auxOff + lmOff + (jBv <<< (OfNat.ofNat 3 : Nat)).toNat) = code >>>
    (OfNat.ofNat 1 : Nat) := of_decide_eq_true (by dsimp [Arg.val] at hvEqB; exact hvEqB)
  rw [hjShl3] at hvEq; try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
  refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtr, hcertFit,
    by rw [BitVec.toNat_add, hjShl3, show (4 : Val i64).toNat = 4 from rfl,
         Nat.mod_eq_of_lt (by omega)]; omega, hmCert, ?_⟩
  dsimp only; c0_hstraight
  let e : LitMapEntry := ⟨UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * jBv.toNat)).toNat, UInt32.ofNat
      (auxRd32 c.aux (lmOff + 8 * jBv.toNat + 4)).toNat⟩
  have heAt : litMap[jBv.toNat]? = some e := hlmGet jBv.toNat hjLt
  have heMem : e ∈ litMap.toList := by
    have hltSz : jBv.toNat < litMap.size := (by rw [hlmSz]; exact hjLt)
    have hEq : litMap[jBv.toNat]'hltSz = e :=
      Option.some.inj ((Array.getElem?_eq_getElem hltSz).symm.trans heAt)
    rw [← hEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hltSz)
  have hauxV : auxRd32 c.aux (lmOff + 8 * jBv.toNat) = auxRd32 cert (auxOff + lmOff + 8 *
      jBv.toNat) := by
    rw [← hauxEq, auxRd32_take (by omega), auxRd32_drop, Nat.add_assoc]
  have hauxT : auxRd32 c.aux (lmOff + 8 * jBv.toNat + 4) = auxRd32 cert (auxOff + lmOff + (8 *
      jBv.toNat + 4)) := by
    rw [← hauxEq, auxRd32_take (by omega), auxRd32_drop]; congr 1; omega
  have heVarEq : e.varId.toNat = (code >>> (1 : Nat)).toNat := by
    dsimp only [e]; rw [hauxV, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _), hvEq]
  have hmtidBv : ∀ (offN : Nat), offN = 8 * jBv.toNat + 4 → BitVec.setWidth 32 (auxRd32 cert
      (auxOff + lmOff + offN)) = e.termId.toBitVec := by
    intro offN hoffN; subst hoffN; dsimp only [e]; rw [hauxT]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  have hmod8j4 : ((jBv <<< (OfNat.ofNat 3 : Nat)).toNat + 4) % 18446744073709551616 = 8 * jBv.toNat
      + 4 := by
    rw [hjShl3, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => by
      subst m'; c0_hstraight
      refine wp_jnz_split' (fun his1B => ?_) (fun _ => by
        c0_hfast_nogrp_nobound; exact hJjN nLits m ⟨rfl, Nat.le_refl _, hjLt⟩)
      c0_hstraight
      refine wp_jnz_split' (fun hinNeB => ?_) (fun _ => by
        c0_hfast_nogrp_nobound; exact hJjN nLits m ⟨rfl, Nat.le_refl _, hjLt⟩)
      c0_hstraight
      refine wp_jnz_split' (fun hmtInB => ?_) (fun _ => by
        c0_hfast_nogrp_nobound; exact hJjN nLits m ⟨rfl, Nat.le_refl _, hjLt⟩)
      c0_hfast_nogrp_nobound; have his1 : code &&& 1#64 = 1#64 :=
        of_decide_eq_true (by dsimp [Arg.val] at his1B; exact his1B)
      have hinNe : innerBv ≠ 0xFFFFFFFF#32 := by
        dsimp only [Arg.val] at hinNeB; exact bne_iff_ne.mp hinNeB
      have hmtIn : e.termId.toBitVec = innerBv := by
        have h := of_decide_eq_true (by dsimp [Arg.val] at hmtInB; exact hmtInB)
        rwa [hmtidBv _ hmod8j4] at h
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨e, heMem, Or.inr ⟨?_, ?_⟩⟩
      · have hdecCode : decodeLratClCode code = (e.varId.toNat, false) := by
          unfold decodeLratClCode; rw [heVarEq, his1]; rfl
        rw [← hdecCode]; exact List.mem_map_of_mem hcodeMem
      · dsimp only [innerBv] at hinNe hmtIn; cases huw : dagUnwrapNot? d tidBv.toNat with
        | none => rw [huw] at hinNe; exact absurd rfl hinNe
        | some inner =>
          rw [huw] at hinNe hmtIn
          have hneNone : inner ≠ noneId := fun h => hinNe (by subst h; rfl)
          have htermEq : e.termId = inner := UInt32.eq_of_toBitVec_eq hmtIn
          exact ⟨inner, huw, hneNone, htermEq⟩)
    (fun J1 hJ1 => ?_)
  refine wp_jnz_split' (fun his0B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJ1 () m rfl)
  c0_hstraight
  refine wp_jnz_split' (fun hmtTidB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJ1 () m rfl)
  c0_hfast_nogrp_nobound
  have his0 : code &&& 1#64 = 0#64 := of_decide_eq_true (by dsimp [Arg.val] at his0B; exact his0B)
  have hmtTid : e.termId.toBitVec = tidBv := by
    have h := of_decide_eq_true (by dsimp [Arg.val] at hmtTidB; exact hmtTidB)
    rwa [hmtidBv _ hmod8j4] at h
  refine hQ 1#64 (Or.inr rfl) fun _ => ⟨e, heMem, Or.inl ⟨?_, ?_⟩⟩
  · have hdecCode : decodeLratClCode code = (e.varId.toNat, true) := by
      unfold decodeLratClCode; rw [heVarEq, his0]; rfl
    rw [← hdecCode]; exact List.mem_map_of_mem hcodeMem
  · exact congrArg BitVec.toNat hmtTid
/-! ## 5. `cpc_lrat_formula_entails_cl_wp` -/
public theorem lrat_wp_litmap_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) {in0Ptr
    certPtr workPtr lmPtr nLitsBv : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert} {st :
    CpcState} {allNodes : Array ValidNodeInfo} {lmOff nLits : Nat} {litMap : Array LitMapEntry}
    {Rst Rcert Rbufs : Mem 64 → Prop} {kExit : Expr Val Cont [i64]} (hdag : RawDagFramed true
    in0Ptr in0 certPtr cert) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hauxEq : (cert.drop
    c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux) (hnodeBoundEq : rawNodeBound true
    in0 cert = (⟨p, c⟩ : DagView).nNodes) (haNodesSz : allNodes.size = (⟨p, c⟩ : DagView).nNodes)
    (hnodePack : ∀ nid (_h : nid < allNodes.size), (rawNodeRec in0 cert nid).sort_id.toNat <
    rawSortBound true in0 cert ∧ allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
    SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) (hstTotN :
    st.total_nodes = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes) (htotN32 : (⟨p, c⟩ :
    DagView).nNodes < 2 ^ 32) (hnLitsBv : nLitsBv.toNat = nLits) (hnLitsMax : nLits ≤ 0x04000000)
    (hlmPtrEq : lmPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + lmOff)) (hlmAuxBnd :
    lmOff + 8 * nLits ≤ c.header.auxBytes.toNat) (hauxEndBnd : c.header.layout.auxOff +
    c.header.auxBytes.toNat ≤ cert.length) (hlmSz : litMap.size = nLits) (hlmGet : ∀ k < nLits,
    litMap[k]? = some ⟨UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * k)).toNat, UInt32.ofNat (auxRd32
    c.aux (lmOff + 8 * k + 4)).toNat⟩) (hmSt : (bytes workPtr st.toBytes ⋆ Rst) m) (hmCert : (bytes
    certPtr cert ⋆ Rcert) m) (hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m) (hret0 : Q
    (0#64, ()) m) (hkExit : RawLitMapValid ⟨p, c⟩ litMap → wp Γ Q X kExit m) : wp Γ Q X (.group
    (sig := [[i64]]) (fun Js => Blocks.cons (fun iT => .let_ (Op.mk (.cmp .ult i64 .bool (by
    decide)) (Arg.var iT.fst, Arg.var nLitsBv, ())) fun cLt => .jnz (Arg.var cLt.fst) (.let_ (Op.mk
    (.shl i64) (Arg.var iT.fst, Arg.imm 3, ())) fun sh1 => .call (as := [i64, i64]) (bs := [i64])
    "cpc_aux_rd32" (Arg.var lmPtr, Arg.var sh1.fst, ()) fun vT => .let_ (Op.mk (.shl i64) (Arg.var
    iT.fst, Arg.imm 3, ())) fun sh2 => .let_ (Op.mk (.add i64) (Arg.var sh2.fst, Arg.imm 4, ()))
    fun sh2p4 => .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (Arg.var lmPtr, Arg.var
    sh2p4.fst, ()) fun tT => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var vT.fst, Arg.imm
    0, ())) fun cV0 => .jnz (Arg.var cV0.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.add i64)
    (Arg.var workPtr, Arg.imm 108, ())) fun pTot => .load i32 (Arg.var pTot.fst) fun totLd => .let_
    (Op.mk (.zext 32 64) (Arg.var totLd, ())) fun tot64 => .let_ (Op.mk (.cmp .uge i64 .bool (by
    decide)) (Arg.var tT.fst, Arg.var tot64.fst, ())) fun cTge => .jnz (Arg.var cTge.fst) (.ret
    (Arg.imm 0, ())) (.let_ (Op.mk (.trunc 64 32) (Arg.var tT.fst, ())) fun t32 => .call (as :=
    [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (Arg.var in0Ptr, Arg.var certPtr, Arg.var
    t32.fst, ()) fun spT => .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var spT.fst, Arg.imm
    0, ())) fun cSp => .jnz (Arg.var cSp.fst) (.ret (Arg.imm 0, ())) (.group (sig := [[i64]]) (fun
    JsJ => Blocks.cons (fun jT => .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var jT.fst,
    Arg.var iT.fst, ())) fun cJLt => .jnz (Arg.var cJLt.fst) (.let_ (Op.mk (.shl i64) (Arg.var
    jT.fst, Arg.imm 3, ())) fun jSh => .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
    (Arg.var lmPtr, Arg.var jSh.fst, ()) fun vjT => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
    (Arg.var vjT.fst, Arg.var vT.fst, ())) fun cEqV => .jnz (Arg.var cEqV.fst) (.ret (Arg.imm 0,
    ())) (.let_ (Op.mk (.add i64) (Arg.var jT.fst, Arg.imm 1, ())) fun j1 => .jump JsJ.fst (Arg.var
    j1.fst, ()))) (.let_ (Op.mk (.add i64) (Arg.var iT.fst, Arg.imm 1, ())) fun i1 => .jump Js.fst
    (Arg.var i1.fst, ()))) Blocks.nil) (fun JsJ => .jump JsJ.fst (Arg.imm 0, ())))))) kExit)
    Blocks.nil) (fun Js => .jump Js.fst (Arg.imm 0, ()))) m := by
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  refine wp_loop_inv (ts := [i64]) (fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ nLits ∧ (∀ k <
    iBv.toNat, ∀ ek, litMap[k]? = some ek → 0 < ek.varId.toNat ∧ ek.termId.toNat < d.nNodes ∧
    d.nodeSortExt ek.termId.toNat = .bool) ∧ (∀ x y, x < y → y < iBv.toNat → ∀ ex ey, litMap[x]? =
    some ex → litMap[y]? = some ey → ex.varId ≠ ey.varId)) (fun (iBv, ()) _ => nLits - iBv.toNat)
    (fun Ji hJi => by
      c0_hfast_nogrp_nobound
      exact hJi (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
        fun _ _ _ hy => absurd hy (Nat.not_lt_zero _)⟩)
    (fun Ji (iBv, ()) ml ⟨hmlI, hiLe, hEntOk, hUniqOk⟩ ihI => ?_)
  subst ml; c0_hstraight; refine wp_jnz_split' (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : iBv.toNat < nLits := by
      have h : iBv.toNat < nLitsBv.toNat := by
        dsimp [Arg.val] at hiLtB; simpa [BitVec.ult] using hiLtB
      rwa [hnLitsBv] at h
    have hiShl3 : (iBv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * iBv.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      change iBv.toNat * 8 % 2 ^ 64 = 8 * iBv.toNat; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hiShl3_4 : ((iBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat = 8 * iBv.toNat + 4 :=
        by
      rw [BitVec.toNat_add, hiShl3, show (4 : Val i64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtrEq, hcertFit,
      by rw [hiShl3]; omega, hmCert, ?_⟩
    dsimp only; try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
    refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtrEq, hcertFit,
      by rw [hiShl3_4]; omega, hmCert, ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hvNe0B => ?_)
    try c0_hstraight
    refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes ?_
    rw [hstTotN]; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun htidLtB => ?_)
    let vRaw := auxRd32 cert (auxOff + lmOff + (iBv <<< (OfNat.ofNat 3 : Nat)).toNat)
    let tRaw :=
      auxRd32 cert (auxOff + lmOff + ((iBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat)
    have hvPos : 0 < vRaw.toNat := Nat.pos_of_ne_zero fun hz =>
      of_decide_eq_false (by dsimp [Arg.val] at hvNe0B; exact hvNe0B) (BitVec.eq_of_toNat_eq hz)
    have htidLt : tRaw.toNat < d.nNodes := by
      have h : (BitVec.setWidth 64 (BitVec.ofNat 32 d.nNodes)).ule tRaw = false := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at htidLtB; exact htidLtB
      rw [BitVec.ule, decide_eq_false_iff_not, bv32_setWidth64_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32] at h; exact Nat.lt_of_not_le h
    have htidSwNat : (BitVec.setWidth 32 tRaw).toNat = tRaw.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSpack
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq, htidSwNat]; exact htidLt,
      by rw [htidSwNat]; exact (hnodePack tRaw.toNat (by rw [haNodesSz]; exact htidLt)).1,
      hmBufs, ?_⟩
    dsimp only; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hspBoolB => ?_)
    have hspBool : d.nodeSortExt tRaw.toNat = .bool := by
      have hsp0 : rawNodeSpack in0 cert (BitVec.setWidth 32 tRaw).toNat = 0#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hspBoolB; exact hspBoolB)
      rw [htidSwNat] at hsp0
      exact ((hnodePack tRaw.toNat (by rw [haNodesSz]; exact htidLt)).2.2).1.mp hsp0
    c0_hstraight; refine wp_loop_inv (ts := [i64])
      (fun (jBv, ()) mlJ => mlJ = m ∧ jBv.toNat ≤ iBv.toNat ∧
        ∀ k < jBv.toNat, auxRd32 cert (auxOff + lmOff + 8 * k) ≠ vRaw)
      (fun (jBv, ()) _ => iBv.toNat - jBv.toNat)
      (fun Jj hJj => by
        c0_hfast_nogrp_nobound
        exact hJj (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun Jj (jBv, ()) mlJ ⟨hmlJ, hjLeI, hjNe⟩ ihJ => ?_)
    subst mlJ; c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLtI : jBv.toNat < iBv.toNat := by
        dsimp [Arg.val] at hjLtB; simpa [BitVec.ult] using hjLtB
      have hjShl3 : (jBv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * jBv.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        change jBv.toNat * 8 % 2 ^ 64 = 8 * jBv.toNat; rw [Nat.mod_eq_of_lt (by omega)]; omega
      try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
      refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtrEq, hcertFit,
        by rw [hjShl3]; omega, hmCert, ?_⟩
      dsimp only; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hvNeJB => ?_)
      have hvNeJ : auxRd32 cert (auxOff + lmOff + 8 * jBv.toNat) ≠ vRaw := by
        have h := of_decide_eq_false (by dsimp [Arg.val] at hvNeJB; exact hvNeJB); rwa [hjShl3] at h
      c0_hfast_nogrp_nobound
      have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := by
        rw [bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)]; rfl
      refine ihJ (jBv + 1#64, ()) m (by dsimp only; rw [hj1]; omega) ⟨rfl, by omega, fun k hk => ?_⟩
      rw [hj1] at hk; by_cases hlt : k < jBv.toNat
      · exact hjNe k hlt
      · obtain rfl : k = jBv.toNat := by omega
        exact hvNeJ
    · have hjEqI : jBv.toNat = iBv.toNat := by
        have h : ¬ jBv.toNat < iBv.toNat := by
          dsimp [Arg.val] at hjGeB; simpa [BitVec.ult] using hjGeB
        omega
      c0_hfast_nogrp_nobound
      have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := by
        rw [bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)]; rfl
      have hvAuxI : auxRd32 c.aux (lmOff + 8 * iBv.toNat) = vRaw := by
        dsimp only [vRaw]
        rw [hiShl3, ← hauxEq, auxRd32_take (by omega), auxRd32_drop, Nat.add_assoc]
      have htAuxI : auxRd32 c.aux (lmOff + 8 * iBv.toNat + 4) = tRaw := by
        dsimp only [tRaw]; rw [hiShl3_4, ← hauxEq, auxRd32_take (by omega), auxRd32_drop]
        congr 1; omega
      refine ihI (iBv + 1#64, ()) m (by dsimp only; rw [hi1]; omega)
        ⟨rfl, by omega, fun k hk ek hek => ?_, fun x y hxy hy ex ey hex hey => ?_⟩
      · rw [hi1] at hk; by_cases hlt : k < iBv.toNat
        · exact hEntOk k hlt ek hek
        · have hkEq : k = iBv.toNat := by omega
          subst hkEq; rw [hlmGet iBv.toNat hiLt, Option.some.injEq] at hek; subst hek; dsimp only
          rw [hvAuxI, htAuxI, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _),
            UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]; exact ⟨hvPos, htidLt, hspBool⟩
      · rw [hi1] at hy; by_cases hlt : y < iBv.toNat
        · exact hUniqOk x y hxy hlt ex ey hex hey
        · have hyEq : y = iBv.toNat := by omega
          subst hyEq; rw [hlmGet x (Nat.lt_trans hxy hiLt), Option.some.injEq] at hex; subst hex
          rw [hlmGet iBv.toNat hiLt, Option.some.injEq] at hey; subst hey; dsimp only
          have hxAux : auxRd32 c.aux (lmOff + 8 * x) = auxRd32 cert (auxOff + lmOff + 8 * x) := by
            rw [← hauxEq, auxRd32_take (by omega), auxRd32_drop, Nat.add_assoc]
          rw [hxAux, hvAuxI]; intro hveq; apply hjNe x (by omega); apply BitVec.eq_of_toNat_eq
          have hn := congrArg UInt32.toNat hveq
          rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _),
            UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)] at hn
  · have hiEqNl : iBv.toNat = nLits := by
      have h : ¬ iBv.toNat < nLitsBv.toNat := by
        dsimp [Arg.val] at hiGeB; simpa [BitVec.ult] using hiGeB
      rw [hnLitsBv] at h; omega
    refine hkExit ⟨fun e he => ?_, fun x y hxy hy ex ey hex hey =>
      hUniqOk x y hxy (by omega) ex ey hex hey⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at he; rcases he with ⟨k, hk, rfl⟩
    exact hEntOk k (by omega) litMap[k] (Array.getElem?_eq_getElem hk)

public theorem lrat_wp_store_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {v : Arg
    Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t :=
    i32) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hcont : ∀ m', (array (t :=
    i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem lrat_testBit_lt32 {v : BitVec 64} (hs : v.toNat < 2 ^ 32) {k : Nat}
    (hk : 32 ≤ k) : v.toNat.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hk))

private theorem lrat_maskLo32_testBit (i : Nat) :
    (0xFFFFFFFF#64 : BitVec 64).toNat.testBit i = decide (i < 32) := by
  rw [show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]

private theorem lrat_maskHi32_testBit (i : Nat) :
    (0xFFFFFFFF00000000#64 : BitVec 64).toNat.testBit i =
      (decide (32 ≤ i) && decide (i - 32 < 32)) := by
  rw [show (0xFFFFFFFF00000000#64 : BitVec 64).toNat = (2 ^ 32 - 1) <<< 32 from rfl,
    Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]

public theorem lrat_pack_lo32_lo (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF00000000#64) ||| stamp) &&& 0xFFFFFFFF#64) = stamp := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or,
    lrat_maskLo32_testBit, lrat_maskHi32_testBit]
  by_cases hi32 : i < 32
  · simp [hi32, show ¬ 32 ≤ i by omega]
  · simp [hi32, lrat_testBit_lt32 hs (Nat.le_of_not_lt hi32)]

public theorem lrat_pack_lo32_hi (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF00000000#64) ||| stamp) >>> 32) = (old >>> 32) := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_shiftRight,
    Nat.testBit_or, Nat.testBit_and, lrat_maskHi32_testBit]
  have hst := lrat_testBit_lt32 hs (show 32 ≤ 32 + i by omega)
  by_cases hi32 : i < 32
  · simp [hi32, show 32 ≤ 32 + i by omega, hst]
  · have hlt64 : old.toNat < 2 ^ (32 + i) :=
      Nat.lt_of_lt_of_le old.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Nat.testBit_lt_two_pow hlt64, hst]

public theorem lrat_pack_hi32_lo (old stamp : BitVec 64) :
    (((old &&& 0xFFFFFFFF#64) ||| (stamp <<< 32)) &&& 0xFFFFFFFF#64) =
      (old &&& 0xFFFFFFFF#64) := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.testBit_and,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, lrat_maskLo32_testBit]
  by_cases hi32 : i < 32
  · simp [hi32, show ¬ 32 ≤ i by omega]
  · simp [hi32]

public theorem lrat_pack_hi32_hi (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF#64) ||| (stamp <<< 32)) >>> 32) = stamp := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, lrat_maskLo32_testBit]
  by_cases hi32 : i < 32
  · simp [show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega]
  · simp [show ¬ 32 + i < 32 by omega, show ¬ 32 + i < 64 by omega,
      lrat_testBit_lt32 hs (Nat.le_of_not_lt hi32)]

public theorem lrat_bitvec_and1_cases (w : BitVec 64) :
    (w &&& 1#64) = 0#64 ∨ (w &&& 1#64) = 1#64 := by
  have hlt : (w &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by omega)
  rcases (by omega : (w &&& 1#64).toNat = 0 ∨ (w &&& 1#64).toNat = 1) with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem lrat_parseClauseAux_bounds : ∀ (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) (cl : CNF.Clause Nat) (rest : List UInt8),
    (∀ l ∈ acc, 1 ≤ l.1 ∧ l.1 ≤ mv) → Dimacs.parseClauseAux fuel mv acc bs = some (cl, rest) →
    ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv
  | 0, _, _, _, _, _, _, h => by simp [Dimacs.parseClauseAux] at h
  | fuel + 1, mv, acc, bs, cl, rest, hacc, h => by
    dsimp [Dimacs.parseClauseAux] at h; split at h
    · contradiction
    · rename_i bs' _
      cases hpn : Dimacs.parseNat bs' with
      | none => simp [hpn] at h
      | some vr =>
        rw [hpn] at h; by_cases hrng : 1 ≤ vr.1 ∧ vr.1 ≤ mv
        · simp only [decide_eq_true_eq.mpr hrng.1, decide_eq_true_eq.mpr hrng.2,
            Bool.and_self, ↓reduceIte] at h
          exact lrat_parseClauseAux_bounds fuel mv ((vr.1, false) :: acc) vr.2 cl rest
            (fun l hl => by rcases List.mem_cons.mp hl with rfl | hm; exact hrng; exact hacc l hm)
            h
        · simp [hrng] at h
    · rename_i b bs' _ _
      cases hpn : Dimacs.parseNat (b :: bs') with
      | none => simp [hpn] at h
      | some vr =>
        rw [hpn] at h; rcases vr with ⟨v, rest'⟩; cases v with
        | zero =>
          simp only at h; rcases h with ⟨rfl, _⟩
          exact fun l hl => hacc l (by simpa [CNF.Clause.literals_ofLiterals] using hl)
        | succ v' =>
          simp only at h; by_cases hle : v' + 1 ≤ mv
          · simp [hle] at h
            exact lrat_parseClauseAux_bounds fuel mv ((v' + 1, true) :: acc) rest' cl rest
              (fun l hl => by
                rcases List.mem_cons.mp hl with rfl | hm; exact ⟨by omega, hle⟩; exact hacc l hm)
              h
          · simp [hle] at h

public theorem lrat_parseClause_lit_bounds {mv : Nat} {bs rest : List UInt8}
    {cl : CNF.Clause Nat} (h : LratBytes.parseClause mv bs = some (cl, rest)) :
    ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv :=
  lrat_parseClauseAux_bounds (bs.length + 1) mv [] bs cl rest (fun _ h => by simp at h) h

private theorem lrat_dag_ctx_dims {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) :
    p.header = (probHdrAt in0).toWire ∧ c.header = (certHdrAt cert).toWire ∧
    (⟨p, c⟩ : DagView).nNodes = p.header.nNodes.toNat + c.header.nNodesX.toNat ∧
    p.header.nNodes.toNat < 2 ^ 32 ∧ c.header.nNodesX.toNat < 2 ^ 32 := by
  have hinv := rawDagCtx_inv hctx
  exact ⟨hinv.2.2.1, hinv.2.2.2.1,
    by simp [DagView.nNodes, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1],
    UInt32.toNat_lt _, UInt32.toNat_lt _⟩

private theorem lrat_pb_add_eq (base : BitVec 64) {nS nY nN : Nat}
    (hs : nS < 2 ^ 32) (hy : nY < 2 ^ 32) (hn : nN < 2 ^ 32) :
    ((base + 64#64 + BitVec.ofNat 64 (16 * (nS + nY))) + (BitVec.ofNat 64 nN <<< 4)) =
      base + BitVec.ofNat 64 (64 + 16 * (nS + nY + nN)) := by
  have hss : (BitVec.ofNat 64 (16 * (nS + nY))).toNat = 16 * (nS + nY) :=
    bv64_ofNat_toNat_of_lt (by omega)
  have hn64 : (BitVec.ofNat 64 nN).toNat = nN := bv64_ofNat_toNat_of_lt (by omega)
  have hsh : (BitVec.ofNat 64 nN <<< 4).toNat = 16 * nN := by
    rw [BitVec.toNat_shiftLeft, hn64, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : nN * 2 ^ 4 < 2 ^ 64)]; omega
  simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat (by rw [bv64_add_toNat (by rw [hss, hsh]; omega), hss, hsh]; simp; omega),
    bv64_add_toNat (by rw [hss, hsh]; omega), show (64#64 : BitVec 64).toNat = 64 from rfl,
    hss, hsh, bv64_ofNat_toNat_of_lt (by omega)]; omega

public theorem lrat_node_addr_eq {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (probNodeBase certNodeBase : BitVec 64)
    (hpBase : probNodeBase = in0Ptr + 64#64 + BitVec.ofNat 64
      (16 * (p.header.nSorts.toNat + p.header.nSyms.toNat)))
    (hcBase : certNodeBase = certPtr + 64#64 + BitVec.ofNat 64
      (16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat))) :
    (if (BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat) then
      probNodeBase + (BitVec.ofNat 64 tid <<< 4)
    else certNodeBase + ((BitVec.ofNat 64 tid - BitVec.ofNat 64 p.header.nNodes.toNat) <<< 4)) =
      rawNodeAddr in0Ptr certPtr in0 cert tid := by
  rcases lrat_dag_ctx_dims hctx with ⟨hpHdr, hcHdr, hdn, hpN32, hcN32⟩
  have ht64 : (BitVec.ofNat 64 tid).toNat = tid := bv64_ofNat_toNat_of_lt (by omega)
  have hp64 : (BitVec.ofNat 64 p.header.nNodes.toNat).toNat = p.header.nNodes.toNat :=
    bv64_ofNat_toNat_of_lt (by omega)
  have hs1 : BitVec.ofNat 64 tid <<< 4 = BitVec.ofNat 64 (16 * tid) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, ht64]
    simp [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega : tid * 16 < 2 ^ 64)]
  rw [rawNodeAddr, ← hpHdr, ← hcHdr]; by_cases hlt : tid < p.header.nNodes.toNat
  · have hbv : BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat := by
      simpa [BitVec.lt_def, ht64, hp64] using hlt
    simp only [hbv, hlt, ↓reduceIte, hpBase, hs1, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  · have hbv : ¬ BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat := by
      simpa [BitVec.lt_def, ht64, hp64] using hlt
    have hsub : (BitVec.ofNat 64 tid - BitVec.ofNat 64 p.header.nNodes.toNat) <<< 4 =
        BitVec.ofNat 64 (16 * (tid - p.header.nNodes.toNat)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), ht64, hp64]
      simp [Nat.shiftLeft_eq, Nat.mul_comm]
    simp only [hbv, hlt, ↓reduceIte, hcBase, hsub, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

public theorem lrat_pool_base_eq {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (tid : Nat) (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (probNodeBase certNodeBase : BitVec 64)
    (hpBase : probNodeBase = in0Ptr + 64#64 + BitVec.ofNat 64
      (16 * (p.header.nSorts.toNat + p.header.nSyms.toNat)))
    (hcBase : certNodeBase = certPtr + 64#64 + BitVec.ofNat 64
      (16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat))) :
    (if (BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat) then
      probNodeBase + (BitVec.ofNat 64 p.header.nNodes.toNat <<< 4)
    else certNodeBase + (BitVec.ofNat 64 c.header.nNodesX.toNat <<< 4)) =
      rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ tid)) in0Ptr certPtr in0 cert := by
  rcases lrat_dag_ctx_dims hctx with ⟨hpHdr, hcHdr, hdn, hpN32, hcN32⟩
  have hpPb : p.header.layout.poolOff =
      64 + 16 * (p.header.nSorts.toNat + p.header.nSyms.toNat + p.header.nNodes.toNat) := by
    simp only [Wire.ProbHeader.layout, Wire.align8, Wire.probHeaderBytes, Wire.recordBytes]; omega
  have hcPb : c.header.layout.poolXOff =
      64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat + c.header.nNodesX.toNat) := by
    simp only [Wire.CertHeader.layout, Wire.align8, Wire.certHeaderBytes, Wire.recordBytes]; omega
  have ht64 : (BitVec.ofNat 64 tid).toNat = tid := bv64_ofNat_toNat_of_lt (by omega)
  have hp64 : (BitVec.ofNat 64 p.header.nNodes.toNat).toNat = p.header.nNodes.toNat :=
    bv64_ofNat_toNat_of_lt (by omega)
  by_cases hlt : tid < p.header.nNodes.toNat
  · have hbv : BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat := by
      simpa [BitVec.lt_def, ht64, hp64] using hlt
    rw [show decide (p.header.nNodes.toNat ≤ tid) = false by simp [hlt]]
    simp only [hbv, ↓reduceIte, rawLocalPoolBase, Bool.false_eq_true, ← hpHdr, hpBase, hpPb]
    exact lrat_pb_add_eq in0Ptr (UInt32.toNat_lt _) (UInt32.toNat_lt _) hpN32
  · have hbv : ¬ BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat := by
      simpa [BitVec.lt_def, ht64, hp64] using hlt
    rw [show decide (p.header.nNodes.toNat ≤ tid) = true by simp [Nat.le_of_not_lt hlt]]
    simp only [hbv, ↓reduceIte, rawLocalPoolBase, ← hcHdr, hcBase, hcPb]
    exact lrat_pb_add_eq certPtr (UInt32.toNat_lt _) (UInt32.toNat_lt _) hcN32

public theorem lrat_opAr_decode_of_raw {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    {opW : NodeOp} {arW : ArityCode}
    (heq : raw.op_ar = BitVec.ofNat 32 (opW.toUInt16.toNat + 65536 * arW.toUInt16.toNat)) :
    nr.op = opW.toUInt16 ∧ nr.ar = arW := by
  have hopBv : BitVec.ofNat 32 nr.op.toNat = BitVec.ofNat 32 opW.toUInt16.toNat := by
    rw [← hop, heq]; have h1 : opW.toUInt16.toNat < 65536 := UInt16.toNat_lt opW.toUInt16
    have h2 : arW.toUInt16.toNat < 65536 := UInt16.toNat_lt arW.toUInt16
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : opW.toUInt16.toNat + 65536 * arW.toUInt16.toNat < 2 ^ 32)]
    omega
  have harBv : BitVec.ofNat 32 nr.ar.toUInt16.toNat = BitVec.ofNat 32 arW.toUInt16.toNat := by
    rw [← har, heq]; have h1 : opW.toUInt16.toNat < 65536 := UInt16.toNat_lt opW.toUInt16
    have h2 : arW.toUInt16.toNat < 65536 := UInt16.toNat_lt arW.toUInt16
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : opW.toUInt16.toNat + 65536 * arW.toUInt16.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : arW.toUInt16.toNat < 2 ^ 32)]
    omega
  have hopNat := congrArg BitVec.toNat hopBv; have harNat := congrArg BitVec.toNat harBv
  have h1' : nr.op.toNat < 2 ^ 32 := Nat.lt_trans (UInt16.toNat_lt nr.op) (by decide)
  have h2' : opW.toUInt16.toNat < 2 ^ 32 := Nat.lt_trans (UInt16.toNat_lt _) (by decide)
  have h3' : nr.ar.toUInt16.toNat < 2 ^ 32 := Nat.lt_trans (UInt16.toNat_lt _) (by decide)
  have h4' : arW.toUInt16.toNat < 2 ^ 32 := Nat.lt_trans (UInt16.toNat_lt _) (by decide)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2',
    Nat.mod_eq_of_lt h3', Nat.mod_eq_of_lt h4'] at hopNat harNat
  refine ⟨UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hopNat), ?_⟩
  cases hnrAr : nr.ar <;> cases harW' : arW <;> simp_all [ArityCode.toUInt16]

public theorem lrat_subUnwrapNot?_of_rec {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (heq : (rawNodeRec in0 cert tid).op_ar = 65544#32) : ∃ nr : NodeRec,
      (⟨p, c⟩ : DagView).nodeRec? tid = some nr ∧
      (rawNodeRec in0 cert tid).a0 = nr.a0.toBitVec ∧
      nr.op = NodeOp.not.toUInt16 ∧ nr.ar = .inline1 ∧
      nr.a0.toNat < tid ∧ nr.a0 ≠ noneId ∧ nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := by
  obtain ⟨nr, hnr⟩ := lrat_nodeRec?_some_of_lt htid
  have hb := nodeRec_bounds_of_rawDagCtx hctx htid hnr
  obtain ⟨hop, har⟩ := lrat_opAr_decode_of_raw (opW := .not) (arW := .inline1)
    hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
    (by simpa [NodeOp.toUInt16, ArityCode.toUInt16] using heq)
  have ha0Lt : nr.a0.toNat < tid := (hb.2.2.2.2.2.2.2.2.2.2.2.1 har).1
  have hnn : (⟨p, c⟩ : DagView).nNodes < noneId.toNat := hb.2.2.1
  have hne : nr.a0 ≠ noneId := fun h => by rw [h] at ha0Lt; omega
  exact ⟨nr, hnr, hb.2.2.2.2.1, hop, har, ha0Lt, hne, by omega⟩

@[expose] public def VarToTidMapOk (d : DagView) (mv : Nat) (litMap : Array LitMapEntry)
    (v2tWs : List (BitVec 32)) : Prop := mv + 1 ≤ v2tWs.length ∧ RawLitMapValid d litMap ∧
  (∀ e ∈ litMap.toList, e.varId.toNat ≤ mv) ∧ (∀ v : Nat, v ≤ mv →
    if v2tWs.getD v noneId.toBitVec = noneId.toBitVec then
      ∀ e ∈ litMap.toList, e.varId.toNat ≠ v
    else ∃ e ∈ litMap.toList, e.varId.toNat = v ∧
        e.termId.toBitVec = v2tWs.getD v noneId.toBitVec ∧ e.termId.toNat < d.nNodes)

private theorem lrat_getD_set_self {α : Type} (xs : List α) {i : Nat} (v d : α)
    (hi : i < xs.length) : (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem lrat_getD_set_ne {α : Type} (xs : List α) {i j : Nat} (v d : α)
    (hne : i ≠ j) : (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem lrat_varToTidMap_init {d : DagView} {mv : Nat} {v2tWs : List (BitVec 32)}
    (hlen : mv + 1 ≤ v2tWs.length)
    (hall : ∀ u : Nat, u ≤ mv → v2tWs.getD u noneId.toBitVec = noneId.toBitVec) :
    VarToTidMapOk d mv #[] v2tWs :=
  ⟨hlen, ⟨fun _ h => by simp at h, fun _ _ _ hb => by simp at hb⟩,
    fun _ h => by simp at h, fun v hv => by rw [hall v hv]; simp⟩

public theorem lrat_varToTidMap_step {d : DagView} {mv : Nat} {litMap : Array LitMapEntry}
    {v2tWs : List (BitVec 32)} (hinv : VarToTidMapOk d mv litMap v2tWs)
    {v tid : UInt32} (hv1 : 1 ≤ v.toNat) (hvMv : v.toNat ≤ mv) (htid : tid.toNat < d.nNodes)
    (hsort : d.nodeSortExt tid.toNat = .bool) (hnn : tid.toNat < noneId.toNat)
    (hemp : v2tWs.getD v.toNat noneId.toBitVec = noneId.toBitVec) :
    VarToTidMapOk d mv (litMap.push ⟨v, tid⟩) (v2tWs.set v.toNat tid.toBitVec) := by
  rcases hinv with ⟨hlen, ⟨hvEnt, hvUniq⟩, hleMv, hmap⟩
  have hneNone : tid.toBitVec ≠ noneId.toBitVec := fun h => by
    have := congrArg BitVec.toNat h
    rw [UInt32.toNat_toBitVec, UInt32.toNat_toBitVec] at this; exact absurd this (Nat.ne_of_lt hnn)
  have hdisj : ∀ e ∈ litMap.toList, e.varId.toNat ≠ v.toNat := by
    have hv := hmap v.toNat hvMv; simp only [hemp, ↓reduceIte] at hv; exact hv
  refine ⟨by rw [List.length_set]; exact hlen, ⟨fun e he => ?_, fun a b hab hb ea eb hea heb => ?_⟩,
    fun e he => ?_, fun u hu => ?_⟩
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl; exact hvEnt e he; exact ⟨hv1, htid, hsort⟩
  · rw [Array.size_push] at hb
    by_cases hlast : b = litMap.size
    · subst hlast; rw [Array.getElem?_push_size] at heb; cases heb
      rw [Array.getElem?_push_lt hab] at hea; cases hea
      exact fun heq => hdisj litMap[a] (Array.mem_toList_iff.mpr (Array.getElem_mem _))
        (congrArg UInt32.toNat heq)
    · have hb' : b < litMap.size := by omega
      rw [Array.getElem?_push_lt (Nat.lt_trans hab hb'), ← Array.getElem?_eq_getElem] at hea
      rw [Array.getElem?_push_lt hb', ← Array.getElem?_eq_getElem] at heb
      exact hvUniq a b hab hb' ea eb hea heb
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl; exact hleMv e he; exact hvMv
  · by_cases huv : u = v.toNat
    · subst huv
      rw [lrat_getD_set_self _ _ _ (by omega : v.toNat < v2tWs.length)]
      simp only [hneNone, ↓reduceIte]; exact ⟨⟨v, tid⟩, by simp, rfl, rfl, htid⟩
    · rw [lrat_getD_set_ne _ _ _ (Ne.symm huv)]
      have huPrev := hmap u hu
      by_cases huEq : v2tWs.getD u noneId.toBitVec = noneId.toBitVec
      · simp only [huEq, ↓reduceIte] at huPrev ⊢
        intro e he; rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl; exact huPrev e he; exact Ne.symm huv
      · simp only [huEq, ↓reduceIte] at huPrev ⊢
        rcases huPrev with ⟨e, he, hid, htid', hlt⟩; exact ⟨e, by simp [he], hid, htid', hlt⟩

@[expose] public def MarkStampBounded (markWs : List (BitVec 64)) (totNodes bound : Nat) : Prop :=
  markWs.length = totNodes ∧ ∀ tid, tid < totNodes →
    ((markWs.getD tid 0#64) &&& 0xFFFFFFFF#64).toNat ≤ bound ∧
    ((markWs.getD tid 0#64) >>> 32).toNat ≤ bound

@[expose] public def MarkStampOk (d : DagView) (litMap : Array LitMapEntry)
    (lits : List (Literal Nat)) (markWs : List (BitVec 64)) (stamp : Nat) : Prop :=
  MarkStampBounded markWs d.nNodes stamp ∧ ∀ tid, tid < d.nNodes →
    (((markWs.getD tid 0#64) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp →
      ∃ e ∈ litMap.toList, (e.varId.toNat, true) ∈ lits ∧ e.termId.toNat = tid) ∧
    (((markWs.getD tid 0#64) >>> 32) = BitVec.ofNat 64 stamp →
      ∃ e ∈ litMap.toList, (e.varId.toNat, false) ∈ lits ∧ e.termId.toNat = tid)

public theorem lrat_markStamp_zero (totNodes : Nat) (markWs : List (BitVec 64))
    (hlen : markWs.length = totNodes) (h0 : ∀ tid < totNodes, markWs.getD tid 0#64 = 0#64) :
    MarkStampBounded markWs totNodes 0 := by
  refine ⟨hlen, fun tid ht => by rw [h0 tid ht]; simp⟩

public theorem lrat_markStamp_next_clause {d : DagView} {litMap : Array LitMapEntry}
    {markWs : List (BitVec 64)} {stamp : Nat} (hs1 : 1 ≤ stamp)
    (hs32 : stamp < 2 ^ 32) (hbnd : MarkStampBounded markWs d.nNodes (stamp - 1)) :
    MarkStampOk d litMap [] markWs stamp := by
  refine ⟨⟨hbnd.1, fun tid ht => ⟨by have := (hbnd.2 tid ht).1; omega,
    by have := (hbnd.2 tid ht).2; omega⟩⟩, fun tid ht => ?_⟩
  have hbv : (BitVec.ofNat 64 stamp).toNat = stamp := bv64_ofNat_toNat_of_lt (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg BitVec.toNat h; rw [hbv] at this; have := (hbnd.2 tid ht).1; omega
  · have := congrArg BitVec.toNat h; rw [hbv] at this; have := (hbnd.2 tid ht).2; omega

public theorem lrat_markStamp_step_none {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)}
    {stamp : Nat} (hok : MarkStampOk d litMap lits markWs stamp) (lit : Literal Nat) :
    MarkStampOk d litMap (lits ++ [lit]) markWs stamp := by
  refine ⟨hok.1, fun tid ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases (hok.2 tid ht).1 h with ⟨e, he, hl, hid⟩; exact ⟨e, he, by simp [hl], hid⟩
  · rcases (hok.2 tid ht).2 h with ⟨e, he, hl, hid⟩; exact ⟨e, he, by simp [hl], hid⟩

private theorem lrat_markStamp_set_aux {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)} {stamp k : Nat} {code : BitVec 64}
    (hok : MarkStampOk d litMap lits markWs stamp) (hk : k < d.nNodes) (newW : BitVec 64)
    (hbndNew : ((newW &&& 0xFFFFFFFF#64).toNat ≤ stamp ∧ (newW >>> 32).toNat ≤ stamp))
    (hposNew : (newW &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp → ∃ e ∈ litMap.toList,
      (e.varId.toNat, true) ∈ lits ++ [decodeLratClCode code] ∧ e.termId.toNat = k)
    (hnegNew : (newW >>> 32) = BitVec.ofNat 64 stamp → ∃ e ∈ litMap.toList,
      (e.varId.toNat, false) ∈ lits ++ [decodeLratClCode code] ∧ e.termId.toNat = k) :
    MarkStampOk d litMap (lits ++ [decodeLratClCode code]) (markWs.set k newW) stamp := by
  have hmlen : markWs.length = d.nNodes := hok.1.1
  refine ⟨⟨by simp [hmlen], fun tid ht => ?_⟩, fun tid ht => ?_⟩
  · by_cases htid : tid = k
    · subst htid; rw [lrat_getD_set_self _ _ _ (by omega)]; exact hbndNew
    · rw [lrat_getD_set_ne _ _ _ (Ne.symm htid)]; exact hok.1.2 tid ht
  · by_cases htid : tid = k
    · subst htid; rw [lrat_getD_set_self _ _ _ (by omega)]; exact ⟨hposNew, hnegNew⟩
    · rw [lrat_getD_set_ne _ _ _ (Ne.symm htid)]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (hok.2 tid ht).1 h with ⟨e, he, hl, hid⟩; exact ⟨e, he, by simp [hl], hid⟩
      · rcases (hok.2 tid ht).2 h with ⟨e, he, hl, hid⟩; exact ⟨e, he, by simp [hl], hid⟩

public theorem lrat_markStamp_step_hit {d : DagView} {mv : Nat} {litMap : Array LitMapEntry}
    {v2tWs : List (BitVec 32)} {lits : List (Literal Nat)} {markWs : List (BitVec 64)}
    {stamp : Nat} (hv2t : VarToTidMapOk d mv litMap v2tWs)
    (hok : MarkStampOk d litMap lits markWs stamp)
    (hs32 : stamp < 2 ^ 32) (code : BitVec 64)
    (hvMv : (code >>> 1).toNat ≤ mv) (mtid : BitVec 32)
    (hmtid : v2tWs.getD (code >>> 1).toNat noneId.toBitVec = mtid)
    (hne : mtid ≠ noneId.toBitVec) (htidLt : mtid.toNat < d.nNodes)
    (markWs' : List (BitVec 64))
    (hupd :
      let old := markWs.getD mtid.toNat 0#64; let newW := if (code &&& 1#64) = 0#64 then
        (old &&& 0xFFFFFFFF00000000#64) ||| BitVec.ofNat 64 stamp
      else (old &&& 0xFFFFFFFF#64) ||| (BitVec.ofNat 64 stamp <<< 32)
      markWs' = markWs.set mtid.toNat newW) :
    MarkStampOk d litMap (lits ++ [decodeLratClCode code]) markWs' stamp := by
  dsimp only at hupd; subst hupd
  have hmv := hv2t.2.2.2 (code >>> 1).toNat hvMv
  rw [hmtid] at hmv; simp only [hne, ↓reduceIte] at hmv; rcases hmv with ⟨e0, he0, hv0, hid0, _⟩
  have he0Tid : e0.termId.toNat = mtid.toNat := by
    have := congrArg BitVec.toNat hid0; simpa [UInt32.toNat_toBitVec] using this
  have hst64 : (BitVec.ofNat 64 stamp).toNat = stamp := bv64_ofNat_toNat_of_lt (by omega)
  have hpackSt : (BitVec.ofNat 64 stamp).toNat < 2 ^ 32 := by rw [hst64]; exact hs32
  have hdecEq : decodeLratClCode code = ((code >>> 1).toNat, (code &&& 1#64) == 0#64) := rfl
  by_cases hc0 : (code &&& 1#64) = 0#64
  · simp only [hc0, ↓reduceIte]
    have hL := lrat_pack_lo32_lo (markWs.getD mtid.toNat 0#64) _ hpackSt
    have hH := lrat_pack_lo32_hi (markWs.getD mtid.toNat 0#64) _ hpackSt
    refine lrat_markStamp_set_aux hok htidLt _ ⟨by rw [hL, hst64]; exact Nat.le_refl _,
      by rw [hH]; exact (hok.1.2 mtid.toNat htidLt).2⟩
      (fun _ => ⟨e0, he0, by simp [hdecEq, hv0, hc0], he0Tid⟩) (fun h => by
        rw [hH] at h; rcases (hok.2 mtid.toNat htidLt).2 h with ⟨e, he, hl, hid⟩
        exact ⟨e, he, by simp [hl], hid⟩)
  · have hfalse : ((code &&& 1#64) == 0#64) = false := by simp [hc0]
    simp only [hc0, ↓reduceIte]
    have hL := lrat_pack_hi32_lo (markWs.getD mtid.toNat 0#64) (BitVec.ofNat 64 stamp)
    have hH := lrat_pack_hi32_hi (markWs.getD mtid.toNat 0#64) _ hpackSt
    refine lrat_markStamp_set_aux hok htidLt _ ⟨by rw [hL]; exact (hok.1.2 mtid.toNat htidLt).1,
      by rw [hH, hst64]; exact Nat.le_refl _⟩ (fun h => by
        rw [hL] at h; rcases (hok.2 mtid.toNat htidLt).1 h with ⟨e, he, hl, hid⟩
        exact ⟨e, he, by simp [hl], hid⟩)
      (fun _ => ⟨e0, he0, by simp [hdecEq, hv0, hfalse], he0Tid⟩)

public theorem lrat_dagLitInClause_of_posMark {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)} {stamp tid : Nat}
    (hok : MarkStampOk d litMap lits markWs stamp) (htid : tid < d.nNodes)
    (heq : ((markWs.getD tid 0#64) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp) :
    DagLitInDimacsClause d litMap lits tid := by
  rcases (hok.2 tid htid).1 heq with ⟨e, he, hl, hid⟩; exact ⟨e, he, Or.inl ⟨hl, hid⟩⟩

public theorem lrat_dagLitInClause_of_negMark {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)} {stamp tid : Nat}
    {inner : UInt32} (hok : MarkStampOk d litMap lits markWs stamp)
    (hinner : inner.toNat < d.nNodes) (hunwrap : subUnwrapNot? d tid = some inner)
    (hne : inner ≠ noneId)
    (heq : ((markWs.getD inner.toNat 0#64) >>> 32) = BitVec.ofNat 64 stamp) :
    DagLitInDimacsClause d litMap lits tid := by
  rcases (hok.2 inner.toNat hinner).2 heq with ⟨e, he, hl, hid⟩
  exact ⟨e, he, Or.inr ⟨hl, inner, hunwrap, hne, UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
    (by simpa [UInt32.toNat_toBitVec] using hid))⟩⟩

public theorem lrat_array64_eq_array (a : BitVec 64) (xs : List (BitVec 64)) :
    array64 a xs = array (t := i64) a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp only [array64, ih]; rfl

private theorem lrat_sep_head {P P' Q : Mem 64 → Prop} (h : ∀ m, P m → P' m) (m : Mem 64)
    (hm : (P ⋆ Q) m) : (P' ⋆ Q) m := sep_mono h hm

private theorem lrat_sep_both {P P' Q Q' : Mem 64 → Prop} (hp : ∀ m, P m → P' m)
    (hq : ∀ m, Q m → Q' m) (m : Mem 64) (hm : (P ⋆ Q) m) : (P' ⋆ Q') m := by
  refine sep_mono hp ?_
  rw [Std.ExtHashMap.sep_comm] at hm ⊢; exact sep_mono hq hm

private theorem lrat_arr64_reg {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hl : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) (m : Mem 64)
    (h : array (t := i64) a xs m) : region a (8 * n) m := by
  rw [← lrat_array64_eq_array] at h; exact array64_to_region_len hl hfit h

private theorem lrat_arr32_reg {a : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    (hl : xs.length = n) (hfit : 4 * n ≤ 2 ^ 64) (m : Mem 64)
    (h : array (t := i32) a xs m) : region a (4 * n) m := array_i32_to_region_len hl hfit h

public theorem lrat_carve_mark_scratch {scr : BitVec 64} {remScr swLen mv totNodes : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hswLe : swLen ≤ remScr) (hsw256 : 256 ≤ swLen) (hsw8 : swLen % 8 = 0)
    (hsf : scr.toNat + remScr < 2 ^ 64)
    (hv2tLe : 8 * ((mv + 2) / 2) ≤ swLen - 128)
    (hmLt : 8 * totNodes < (swLen - 128) - 8 * ((mv + 2) / 2))
    (hm : (region (scr + 80#64) (remScr - 80) ⋆ R) m) :
    let v2tPtr := scr + 128#64; let v2tBytes := 8 * ((mv + 2) / 2)
    let markPtr := v2tPtr + BitVec.ofNat 64 v2tBytes
    let clBuf := markPtr + BitVec.ofNat 64 (8 * totNodes)
    let clCap := ((swLen - 128) - v2tBytes - 8 * totNodes) / 8
    ∃ (outWs : List (BitVec 64)) (v2tWs : List (BitVec 32)) (markWs clWs : List (BitVec 64)),
      outWs.length = 2 ∧ v2tWs.length = 2 * ((mv + 2) / 2) ∧ markWs.length = totNodes ∧
      clWs.length = clCap ∧ 1 ≤ clCap ∧ 8 * clCap = (swLen - 128) - v2tBytes - 8 * totNodes ∧
      (array (t := i64) (scr + 80#64) outWs ⋆ region (scr + 96#64) 32 ⋆
        array (t := i32) v2tPtr v2tWs ⋆ array (t := i64) markPtr markWs ⋆
        array (t := i64) clBuf clWs ⋆
        region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R) m := by
  intro v2tPtr v2tBytes markPtr clBuf clCap
  have h8rem : swLen - 80 + (remScr - swLen) = remScr - 80 := by omega
  have hscr80Fit : (scr + 80#64).toNat + (remScr - 80) < 2 ^ 64 := by
    rw [bv64_add_toNat (by simp [BitVec.toNat_ofNat]; omega)]; simp only [BitVec.toNat_ofNat]; omega
  have hm1 : (region (scr + 80#64) (swLen - 80) ⋆
      (region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    rw [region_split_eq (n1 := swLen - 80) (n2 := remScr - swLen) h8rem (by omega)] at hm
    have hptr : (scr + 80#64) + BitVec.ofNat 64 (swLen - 80) = scr + BitVec.ofNat 64 swLen := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_add_toNat
          (by rw [bv64_add_toNat (by simp [BitVec.toNat_ofNat]; omega)]; simp; omega),
        bv64_add_toNat (by simp; omega), bv64_add_toNat (by simp; omega)]
      simp only [BitVec.toNat_ofNat]; omega
    rw [hptr] at hm; framecalc using hm
  obtain ⟨outWs, houtL, hm2⟩ := region_carve_array64_frame (p := scr + 80#64) (cnt := 2)
    (rem := swLen - 80) (by omega) (by omega) hm1
  rw [lrat_array64_eq_array] at hm2
  have h96 : (scr + 80#64) + BitVec.ofNat 64 16 = scr + 96#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [show 8 * 2 = 16 from rfl, h96] at hm2
  have hm3 : (region (scr + 96#64) 32 ⋆ region (scr + 128#64) (swLen - 128) ⋆
      (array (t := i64) (scr + 80#64) outWs ⋆
        region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    rw [region_split_eq (a := scr + 96#64) (n1 := 32) (n2 := swLen - 128)
      (by omega) (by omega)] at hm2
    have h128 : (scr + 96#64) + BitVec.ofNat 64 32 = scr + 128#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [h128] at hm2; framecalc using hm2
  have hm3' : (region v2tPtr (swLen - 128) ⋆ (region (scr + 96#64) 32 ⋆
      array (t := i64) (scr + 80#64) outWs ⋆
      region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by framecalc using hm3
  obtain ⟨v2tWs, hv2tL, hm4⟩ := region_carve_array32_frame (p := v2tPtr) (cnt := 2 * ((mv + 2) / 2))
    (rem := swLen - 128) (by omega) (by omega) hm3'
  have h4eq : 4 * (2 * ((mv + 2) / 2)) = v2tBytes := by dsimp [v2tBytes]; omega
  rw [h4eq] at hm4
  obtain ⟨markWs, hmarkL, hm5⟩ := region_carve_array64_frame (p := markPtr) (cnt := totNodes)
    (rem := (swLen - 128) - v2tBytes) (by omega) (by omega) hm4
  rw [lrat_array64_eq_array] at hm5
  have hdiv8 : 8 * clCap = (swLen - 128) - v2tBytes - 8 * totNodes := by
    dsimp [clCap, v2tBytes]; omega
  have hcap1 : 1 ≤ clCap := by dsimp [clCap, v2tBytes] at *; omega
  obtain ⟨clWs, hclL, hm6⟩ := region_carve_array64_frame (p := clBuf) (cnt := clCap)
    (rem := (swLen - 128) - v2tBytes - 8 * totNodes) (by omega) (by omega) hm5
  rw [lrat_array64_eq_array] at hm6
  rw [show (swLen - 128) - v2tBytes - 8 * totNodes - 8 * clCap = 0 by omega,
    region_zero, Std.ExtHashMap.emp_sep] at hm6
  have hm6' : (array (t := i64) clBuf clWs ⋆ (array (t := i64) markPtr markWs ⋆
      array (t := i32) v2tPtr v2tWs ⋆ region (scr + 96#64) 32 ⋆ array (t := i64) (scr + 80#64)
      outWs ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    framecalc using hm6
  exact ⟨outWs, v2tWs, markWs, clWs, houtL, hv2tL, hmarkL, hclL, hcap1, hdiv8,
    by framecalc using hm6'⟩

public theorem lrat_reassemble_mark_scratch {scr : BitVec 64} {remScr swLen mv totNodes clCap : Nat}
    {hdr10 outWs markWs clWs : List (BitVec 64)} {v2tWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hswLe : swLen ≤ remScr) (hsw256 : 256 ≤ swLen) (hsf : scr.toNat + remScr < 2 ^ 64)
    (hh10 : hdr10.length = 10) (houtL : outWs.length = 2)
    (hv2tL : v2tWs.length = 2 * ((mv + 2) / 2)) (hmarkL : markWs.length = totNodes)
    (hclL : clWs.length = clCap)
    (hmLe : 8 * ((mv + 2) / 2) + 8 * totNodes ≤ swLen - 128)
    (hdiv8 : 8 * clCap = (swLen - 128) - 8 * ((mv + 2) / 2) - 8 * totNodes)
    (hm : (array (t := i64) scr hdr10 ⋆ array (t := i64) (scr + 80#64) outWs ⋆
      region (scr + 96#64) 32 ⋆ array (t := i32) (scr + 128#64) v2tWs ⋆
      array (t := i64) (scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2))) markWs ⋆
      array (t := i64) (scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2)) +
        BitVec.ofNat 64 (8 * totNodes)) clWs ⋆
      region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R) m) :
    (region scr remScr ⋆ R) m := by
  let v2tBytes := 8 * ((mv + 2) / 2); let v2tPtr := scr + 128#64
  let markPtr := v2tPtr + BitVec.ofNat 64 v2tBytes
  let clBuf := markPtr + BitVec.ofNat 64 (8 * totNodes)
  have h4eq : 4 * (2 * ((mv + 2) / 2)) = v2tBytes := by dsimp [v2tBytes]; omega
  have hmR : ((region scr 80 ⋆ region (scr + 80#64) 16) ⋆ (region (scr + 96#64) 32 ⋆
      (region v2tPtr v2tBytes ⋆ region markPtr (8 * totNodes)) ⋆
      region clBuf (8 * clCap) ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    have hm1 := sep_mono (Q := R) (lrat_sep_head (lrat_sep_both (lrat_sep_both (lrat_sep_both
      (lrat_sep_head (lrat_sep_both (lrat_arr64_reg (a := scr) hh10 (by omega))
        (lrat_arr64_reg (a := scr + 80#64) houtL (by omega))))
      (lrat_arr32_reg (a := v2tPtr) hv2tL (by omega)))
      (lrat_arr64_reg (a := markPtr) hmarkL (by omega)))
      (lrat_arr64_reg (a := clBuf) hclL (by omega)))) hm
    rw [h4eq] at hm1; framecalc using hm1
  have hclPtr : clBuf = v2tPtr + BitVec.ofNat 64 (v2tBytes + 8 * totNodes) := by
    dsimp [clBuf, markPtr, v2tPtr, v2tBytes]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]; omega
  rw [region_merge_of_sum (n := 96) rfl rfl (by omega)] at hmR
  have hmG : ((region scr 96 ⋆ region (scr + 96#64) 32) ⋆
      ((region v2tPtr v2tBytes ⋆ region markPtr (8 * totNodes)) ⋆
      region clBuf (8 * clCap) ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    framecalc using hmR
  rw [region_merge_of_sum (a := v2tPtr) (n := v2tBytes + 8 * totNodes) rfl rfl (by omega)] at hmG
  rw [region_merge_of_sum (n := 128) rfl rfl (by omega)] at hmG
  have hmG' : (region scr 128 ⋆ ((region v2tPtr (v2tBytes + 8 * totNodes) ⋆
      region clBuf (8 * clCap)) ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R))
      m := by framecalc using hmG
  rw [region_merge_of_sum (a := v2tPtr) (n := swLen - 128) hclPtr (by omega) (by omega)] at hmG'
  have hmH : ((region scr 128 ⋆ region v2tPtr (swLen - 128)) ⋆
      region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R) m := by framecalc using hmG'
  rw [region_merge_of_sum (a := scr) (n := swLen) rfl (by omega) (by omega)] at hmH
  have hmI : ((region scr swLen ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen)) ⋆ R)
      m := by framecalc using hmH
  rwa [region_merge_of_sum (a := scr) (n := remScr) rfl (by omega) (by omega)] at hmI


public theorem rawResolvePrems?_getElem {stepIdx : Nat} {factWs : List (BitVec 32)} {prems : List
    FactId} {premTerms : List TermId} (hres : rawResolvePrems? stepIdx (decodeRawFacts factWs
    stepIdx) prems = some premTerms) (hstepLe : stepIdx ≤ factWs.length) : ∀ (pIdx : Nat) (hp :
    pIdx < prems.length), let pid := prems[pIdx]'hp; ∃ hpidLt : pid.toNat < factWs.length, pid.toNat
    < stepIdx ∧ factWs[pid.toNat]'hpidLt ≠ 0xFFFFFFFF#32 ∧ UInt32.ofBitVec
    (factWs[pid.toNat]'hpidLt) ∈ premTerms := by
  induction prems generalizing premTerms with
  | nil => intro _ hp; exact absurd hp (Nat.not_lt_zero _)
  | cons pf rest ih =>
    unfold rawResolvePrems? at hres; by_cases hpfLt : pf.toNat < stepIdx
    · simp only [hpfLt, ↓reduceIte] at hres
      have hdf := decodeRawFacts_getElem? factWs stepIdx pf.toNat hpfLt; rw [hdf] at hres
      have hpfFw : pf.toNat < factWs.length := Nat.lt_of_lt_of_le hpfLt hstepLe
      have hgdEq : factWs.getD pf.toNat 0xFFFFFFFF#32 = factWs[pf.toNat]'hpfFw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpfFw, Option.getD_some]
      rw [hgdEq] at hres; by_cases hnone : factWs[pf.toNat]'hpfFw = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases hrest : rawResolvePrems? stepIdx (decodeRawFacts factWs stepIdx) rest with
        | none => simp [hrest] at hres
        | some tids =>
          rw [hrest, Option.some.injEq] at hres; subst hres; intro pIdx hp; cases pIdx with
          | zero => exact ⟨hpfFw, hpfLt, hnone, List.mem_cons_self ..⟩
          | succ p' =>
            rcases ih hrest p' (Nat.lt_of_succ_lt_succ hp) with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
    · simp [hpfLt] at hres
public theorem word8Array_eq_array64_loc : ∀ (a : BitVec 64) (xs : List (BitVec 64)),
      LeanQbe.Bedrock2.Test.word8Array a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, x :: xs => by
    have hcell : LeanQbe.Bedrock2.Test.word8 a x = cell (t := i64) a x := by
      have h1 : Int.toBytes 8 (x.toNat : Int) = Int.toBytes 8 x.toInt := by
        rw [← Int.toBytes_emod 8 (x.toNat : Int), ← Int.toBytes_emod 8 x.toInt]
        congr 1; simp only [Int.take, BitVec.toInt_eq_msb_cond]; cases x.msb
        · simp
        · simp only [↓reduceIte]
          rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right]
      unfold LeanQbe.Bedrock2.Test.word8 cell; dsimp only [Ty.bytes, toBits, BitVec.setWidth_eq]
      rw [h1]; rfl
    change LeanQbe.Bedrock2.Test.word8 a x ⋆ LeanQbe.Bedrock2.Test.word8Array (a + 8#64) xs =
      cell (t := i64) a x ⋆ array (t := i64) (a + 8#64) xs
    rw [hcell, word8Array_eq_array64_loc (a + 8#64) xs]
private theorem bytes_split_ordered_loc (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat) (h12
    : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop,
    bytes a bs = (bytes (a + BitVec.ofNat 64 o1) (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64
    o2) (sliceBytes bs o2 l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1)) (o2 - (o1 + l1)) l2
    (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
  have hptr2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) = a + BitVec.ofNat
      64 o2 := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hsl2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = sliceBytes bs o2 l2 := by
    unfold sliceBytes; rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hptr2, hsl2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆ bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take
    (o2 - (o1 + l1))) ⋆ bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) +
    l2)) ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; unfold sliceBytes
  funext m; apply propext; constructor <;> intro hm <;> framecalc using hm
private theorem bytes_split_two_disjoint_loc (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat)
    (h1 : o1 + l1 ≤ bs.length) (h2 : o2 + l2 ≤ bs.length) (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop, bytes a bs = (bytes (a + BitVec.ofNat 64 o1)
    (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64 o2) (sliceBytes bs o2 l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact bytes_split_ordered_loc a bs o1 l1 o2 l2 h12 h2 hfit
  · rcases bytes_split_ordered_loc a bs o2 l2 o1 l1 h21 h1 hfit with ⟨F, hF⟩; refine ⟨F, ?_⟩
    rw [hF]; funext m; apply propext; constructor <;> intro hm <;> framecalc using hm
public theorem cnf_add_clauses_toList (cnf : CNF Nat) (cl : CNF.Clause Nat) : (cnf.add
    cl).clauses.toList = cnf.clauses.toList ++ [cl] := by
  simp [CNF.add]
public theorem parseClauses_succ_of_parseClause {mv k : Nat} {cnf : CNF Nat} {bs bs' : List UInt8}
    {cl : CNF.Clause Nat} (hcl : parseClause mv bs = some (cl, bs')) : parseClauses mv (k + 1) cnf
    bs = parseClauses mv k (cnf.add cl) bs' := by
  dsimp only [parseClauses]; rw [Dimacs.parseClauses]
  have hcl' : Dimacs.parseClause mv bs = some (cl, bs') := hcl; simp [hcl']
private theorem parseClauses_zero_of_empty {mv : Nat} {cnf : CNF Nat} {bs : List UInt8} (h :
    skipWsComments bs = []) : parseClauses mv 0 cnf bs = some cnf := by
  dsimp only [parseClauses]; rw [Dimacs.parseClauses]
  have h' : (Dimacs.skipWsComments bs).isEmpty = true := by
    change (skipWsComments bs).isEmpty = true; simp [h]
  simp [h']
public theorem cpcWorkAt_eq (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat) (ws : CpcWork)
    : CpcWork.At workPtr wl remScr ws = (bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr
    + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
    wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm
public theorem wp_lrat_tail_check {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64} (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hLrat : Γ.Has "lrat_check_bytes"
    lratCheckBytesExactSpec) {in0Ptr certPtr workPtr dimPtr dimEnd dimLenBv lratPtr lratLenBv scr
    swBv : BitVec 64} {in0 cert dimBytes lratBytes rest0 : List UInt8} {p : Prob} {c : Cert} {ws :
    CpcWork} {s : StepRec} {premTerms : List TermId} {lmOff nLits dimOff dimLen lratOff lratLen :
    Nat} {litMap : Array LitMapEntry} {cnfAcc : CNF Nat} {wl : WorkLayout} {remScr mv nc curIdx :
    Nat} {Rskip F : Mem 64 → Prop} (hscrEq : scr = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (hswLeRem : swBv.toNat ≤ remScr) (hscrFit : scr.toNat + remScr < 2 ^ 64) (hcertFit :
    certPtr.toNat + cert.length < 2 ^ 64) (hdimPtrEq : dimPtr = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + dimOff)) (hlratPtrEq : lratPtr = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + lratOff)) (hdimBytesDef : dimBytes = sliceBytes cert
    (c.header.layout.auxOff + dimOff) dimLen) (hlratBytesDef : lratBytes = sliceBytes cert
    (c.header.layout.auxOff + lratOff) lratLen) (hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64
    dimBytes.length) (hdimLenBv : dimLenBv = BitVec.ofNat 64 dimBytes.length) (hlratLenBv :
    lratLenBv = BitVec.ofNat 64 lratBytes.length) (hdimBnd : c.header.layout.auxOff + dimOff +
    dimLen ≤ cert.length) (hlratBnd : c.header.layout.auxOff + lratOff + lratLen ≤ cert.length)
    (hdisjDL : dimOff + dimLen ≤ lratOff ∨ lratOff + lratLen ≤ dimOff) (hdimFit : dimPtr.toNat +
    dimBytes.length < 2 ^ 64) (hlratFit : lratPtr.toNat + lratBytes.length < 2 ^ 64) (hcurLe :
    curIdx ≤ dimBytes.length) (hphDim : parseHeader dimBytes = some (mv, nc, rest0)) (hpcInv :
    parseClauses mv nc CNF.empty rest0 = parseClauses mv 0 cnfAcc (dimBytes.drop curIdx)) (hsubArgs
    : s.subLratArgs? = some ⟨lmOff, nLits, dimOff, dimLen, lratOff, lratLen⟩) (hdecLm :
    decodeLitMap? c.aux lmOff nLits = some litMap) (hLmValid : RawLitMapValid ⟨p, c⟩ litMap)
    (hdimAuxEq : sliceBytes c.aux dimOff dimLen = dimBytes) (hcnfEnt : ∀ cl ∈
    cnfAcc.clauses.toList, ∃ ftid ∈ premTerms, DagFormulaEntailsClause ⟨p, c⟩ litMap cl.literals
    ftid.toNat) (hmSkip : (bytes dimPtr dimBytes ⋆ Rskip) mL) (hmWorkL : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mL) (hQ : ∀ (r : BitVec 64) (m' : Mem 64),
    (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr
    ws ⋆ F) m' → (r = 1#64 → RawSubLratStepOk p c s premTerms) → Q (r, ()) m') : wp Γ Q X (.call
    (as := [i64, i64]) (bs := [i64]) "cpc_lrat_skip_ws_comments" (Arg.var (dimPtr + BitVec.ofNat 64
    curIdx), Arg.var dimEnd, ()) fun endT => .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var
    endT.fst, Arg.var dimEnd, ())) fun cNe => .jnz (Arg.var cNe.fst) (.ret (Arg.imm 0, ())) (.call
    (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes" (Arg.var dimPtr,
    Arg.var dimLenBv, Arg.var lratPtr, Arg.var lratLenBv, Arg.var scr, Arg.var swBv, ()) fun rT =>
    .group (sig := [[i64]]) (fun _ => Blocks.cons (fun rc => .ret (Arg.var rc.fst, ())) Blocks.nil)
    fun Js => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rT.fst, Arg.imm 1, ())) fun
    cEq => .jnz (Arg.var cEq.fst) (.jump Js.fst (Arg.imm 1, ())) (.jump Js.fst (Arg.imm 0, ()))))
    mL := by
  have hret0L : Q (0#64, ()) mL := hQ 0#64 mL (Or.inl rfl) hmWorkL (fun h => absurd h (by decide))
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSkip
  refine ⟨dimPtr, dimBytes, curIdx, _, hdimFit, hcurLe, rfl, hdimEndEq, hmSkip,
    fun endIdx _ hendLe hskipEnd => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0L) (fun hendEqB => ?_)
  have hendIdx : endIdx = dimBytes.length := by
    have heq : dimPtr + BitVec.ofNat 64 endIdx = dimEnd :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hendEqB; exact hendEqB)
    rw [hdimEndEq] at heq; have hn := congrArg BitVec.toNat heq
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)] at hn; omega
  subst hendIdx; have hparseDim : parseDimacs dimBytes = some cnfAcc := by
    unfold parseDimacs; simp only [hphDim, Bind.bind, Option.bind]
    rw [hpcInv, parseClauses_zero_of_empty (by rw [← hskipEnd, List.drop_length])]
  let RworkRest : Mem 64 → Prop := bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      bytes in0Ptr in0 ⋆ F
  have hmUnpL : (region scr remScr ⋆ bytes certPtr cert ⋆ RworkRest) mL := by
    have h1 := hmWorkL; rw [cpcWorkAt_eq, ← hscrEq] at h1
    exact sep_cast h1 (by dsimp [RworkRest]; ac_rfl)
  have hspSw := region_split_eq (a := scr) (n1 := swBv.toNat) (n2 := remScr - swBv.toNat)
    (n := remScr) (by omega) (by omega)
  obtain ⟨Fdl, hsplitDL⟩ := bytes_split_two_disjoint_loc certPtr cert (c.header.layout.auxOff +
    dimOff) dimLen (c.header.layout.auxOff + lratOff) lratLen hdimBnd hlratBnd
    (by rcases hdisjDL with h | h <;> first | (left; omega) | (right; omega)) (by omega)
  rw [← hdimPtrEq, ← hlratPtrEq, ← hdimBytesDef, ← hlratBytesDef] at hsplitDL
  have hmLratCall : ((Eq (dimBytes.At dimPtr) ⋆ Eq (lratBytes.At lratPtr) ⋆ region scr swBv.toNat)
      ⋆ (Fdl ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆ RworkRest)) mL :=
      by
    rw [hspSw, hsplitDL] at hmUnpL; exact sep_cast hmUnpL (by dsimp [bytes]; ac_rfl)
  have hargsLrat : (dimPtr, dimLenBv, lratPtr, lratLenBv, scr, swBv, ()) = (dimPtr, BitVec.ofNat 64
      dimBytes.length, lratPtr, BitVec.ofNat 64 lratBytes.length, scr, BitVec.ofNat 64 swBv.toNat,
      ()) := by
    rw [hdimLenBv, hlratLenBv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLrat
  refine ⟨dimPtr, lratPtr, scr, dimBytes, lratBytes, swBv.toNat, _,
    hargsLrat, hdimFit, hlratFit, by omega, hmLratCall, fun rL mF hrLDef hmF => ?_⟩
  have hmWorkF : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF :=
    by
      have h1 : ((region scr swBv.toNat ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr -
          swBv.toNat)) ⋆ (bytes dimPtr dimBytes ⋆ bytes lratPtr lratBytes ⋆ Fdl) ⋆ RworkRest) mF :=
        sep_cast hmF (by dsimp [bytes]; ac_rfl)
      rw [← hspSw, ← hsplitDL] at h1; rw [cpcWorkAt_eq, ← hscrEq]
      exact sep_cast h1 (by dsimp [RworkRest]; ac_rfl)
  dsimp only; c0_hstraight; refine wp_join_state (fun rc : BitVec 64 => (rc, ()))
    (fun rc m' => m' = mF ∧ (rc = 0#64 ∨ rc = 1#64) ∧
      (rc = 1#64 → RawSubLratStepOk p c s premTerms)) (fun _ rc m' ⟨hm', h01, hok⟩ => by
      subst m'; simp only [Blocks.get, wp]; exact hQ rc mF h01 hmWorkF hok)
    (fun Jret hJret => ?_)
  refine wp_jnz_split' (fun hrL1B => by
      c0_hfast_nogrp_nobound
      have hrL1 : rL = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrL1B; exact hrL1B)
      have hrunTrue : runLratCheckBytes dimBytes lratBytes swBv.toNat = true := by
        rw [hrLDef] at hrL1; cases h : runLratCheckBytes dimBytes lratBytes swBv.toNat
        · rw [h] at hrL1; exact absurd hrL1 (by decide)
        · rfl
      obtain ⟨cnf', hparse', hunsat'⟩ := runLratCheckBytes_sound hrunTrue
      obtain rfl : cnfAcc = cnf' := Option.some.inj (hparseDim.symm.trans hparse')
      exact hJret 1#64 mF ⟨rfl, Or.inr rfl, fun _ =>
        ⟨⟨lmOff, nLits, dimOff, dimLen, lratOff, lratLen⟩, litMap, cnfAcc, hsubArgs, hdecLm,
          hLmValid, by rw [hdimAuxEq]; exact hparseDim, hunsat', hcnfEnt⟩⟩) (fun _ => by
      c0_hfast_nogrp_nobound; exact hJret 0#64 mF ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
public theorem lrat_sub_step_props {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr
    workLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p
      rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    RawDagFramed true in0Ptr in0 certPtr cert ∧ RawCertFramed cert ∧
    c.header = (certHdrAt cert).toWire ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ ws.state =
      mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c ws.state.cur_depth ∧
    (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 ∧ allNodes.size = (⟨p, c⟩ : DagView).nNodes ∧
    (∀ nid (_h : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) ∧
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat ∧
    stepIdx ≤ ws.fact.length ∧ c.aux.length = c.header.auxBytes.toNat ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux ∧
    s.prems.size = s.header.nPrem.toNat ∧ s.args.size = s.header.nArg.toNat ∧
    c.header.layout.stepOff % 4 = 0 ∧
    c.header.layout.stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    (∀ j (hj : j < s.prems.size), s.prems[j] =
      UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos + 4 + j))) ∧
    (∀ j (hj : j < s.args.size), s.args[j] = UInt32.ofNat (u32AtBytes cert
        (c.header.layout.stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) ∧
    (((stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).opc_flags >>> 16) = 0#32 ↔
      s.header.flags = stepFlagNone) ∧
    s.header.nPrem = UInt32.ofBitVec (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).n_prem ∧
    s.header.nArg = UInt32.ofBitVec (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).n_arg ∧
    rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧ ws.state.work_len = workLen ∧
    ws.state.fact_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).factOff ∧
    ws.state.scratch_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ∧
    ws.state.total_nodes = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes ∧
    (certHdrAt cert).aux_bytes = c.header.auxBytes.toBitVec ∧
    rawResolvePrems? stepIdx (decodeRawFacts ws.fact stepIdx) s.prems.toList = some premTerms := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _,
    _, hstepLt, hsAt, hposEnc, _, _, hresPrems⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdc : decodeCert cert = some c := hctx.2.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have htotND32 : d.nNodes < 2 ^ 32 := (by dsimp [d, DagView.nNodes]; rw [hnP, hnC]; exact htotN32)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32; dsimp only at hwp
  have hscrLeWl : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hnStepsLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  rcases cert_aux_eq_drop_take hdc with ⟨hauxLen, hauxEndBnd, hauxEq⟩
  have hstepLtA : stepIdx < c.steps.size := by
    have := (cert_all_section_drops hdc).1; unfold Cert.WellFramed Cert.wellFramedB at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this; omega
  have hdropSteps : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := (by simpa using hstepLtA)
    have hsGet : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hsGet, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdropSteps] at hposEnc; rcases cert_step_at_pos_of_decodeCert hdc hdropSteps hposEnc with
    ⟨_, _, hpremSz, hargSz, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremsAt, hargsAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, hflZeroIff, _, hnpEq, hnaEq⟩
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  refine ⟨hctx, hdag, hcf, hcHdr, hcertFit, hworkFit, hstEq, htotND32, haNodesSz, hnodePack,
    hscrLeWl, hnStepsLeFact, hauxLen, hauxEndBnd, hauxEq, hpremSz, hargSz, hstep4, hstepBnd,
    hnextLe, hpremsAt, hargsAt, hflZeroIff, hnpEq, hnaEq, hnodeBoundEq, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    ?_, congrArg (UInt32.toBitVec ∘ CertHeader.auxBytes) hcHdr.symm, hresPrems⟩
  rw [hstEq]; dsimp only [mkExpectedCpcState, d, DagView.nNodes]; rw [hnP, hnC]
public theorem lrat_aidx_val {npBv : BitVec 32} {nPrem : UInt32}
    (hnp : nPrem = UInt32.ofBitVec npBv) {k : Nat} (hk : k < 6) :
    ((4#64 + BitVec.setWidth 64 npBv) + BitVec.ofNat 64 k).toNat = 4 + nPrem.toNat + k := by
  have hnpLt := npBv.isLt; have hnLt : nPrem.toNat < 2 ^ 32 := nPrem.toNat_lt
  have h1 : (4#64 + BitVec.setWidth 64 npBv).toNat = 4 + nPrem.toNat := by
    rw [bv64_add_toNat (by rw [show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
      show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat, hnp]; rfl
  rw [bv64_add_toNat (by rw [h1, bv64_ofNat_toNat_of_lt (by omega)]; omega),
    h1, bv64_ofNat_toNat_of_lt (by omega)]
public theorem lrat_u32_add_le {x y z : UInt32}
    (h : (BitVec.setWidth 64 x.toBitVec + BitVec.setWidth 64 y.toBitVec).ule
      (BitVec.setWidth 64 z.toBitVec) = true) : x.toNat + y.toNat ≤ z.toNat := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  rw [BitVec.ule, decide_eq_true_eq, bv64_add_toNat (by
      rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; change x.toNat + y.toNat < 2 ^ 64; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h; exact h
public theorem lrat_sub_arg_bounds {a0 a1 a2 a3 a4 a5 auxB : UInt32}
    (h1 : (0x04000000#64 : BitVec 64).ult (BitVec.setWidth 64 a1.toBitVec) = false)
    (h2 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a0.toBitVec) = false)
    (h3 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a0.toBitVec).ult
      ((BitVec.setWidth 64 a1.toBitVec) <<< (OfNat.ofNat 3 : Nat)) = false)
    (h4 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a2.toBitVec) = false)
    (h5 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a2.toBitVec).ult
      (BitVec.setWidth 64 a3.toBitVec) = false)
    (h6 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a4.toBitVec) = false)
    (h7 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a4.toBitVec).ult
      (BitVec.setWidth 64 a5.toBitVec) = false) :
    a1.toNat ≤ 0x04000000 ∧ a0.toNat ≤ auxB.toNat ∧ 8 * a1.toNat ≤ auxB.toNat - a0.toNat ∧
    a2.toNat ≤ auxB.toNat ∧ a3.toNat ≤ auxB.toNat - a2.toNat ∧ a4.toNat ≤ auxB.toNat ∧
    a5.toNat ≤ auxB.toNat - a4.toNat := by
  have le_ {x y : UInt32} (h : (BitVec.setWidth 64 y.toBitVec).ult
      (BitVec.setWidth 64 x.toBitVec) = false) : x.toNat ≤ y.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    exact Nat.le_of_not_lt h
  have subLe {x y z : UInt32} (hxy : x.toNat ≤ y.toNat)
      (h : (BitVec.setWidth 64 y.toBitVec - BitVec.setWidth 64 x.toBitVec).ult
        (BitVec.setWidth 64 z.toBitVec) = false) : z.toNat ≤ y.toNat - x.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hxy)),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    exact Nat.le_of_not_lt h
  have ha0 := le_ h2; have ha2 := le_ h4; have ha4 := le_ h6
  have ha1 : a1.toNat ≤ 0x04000000 := by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat,
      show (0x04000000#64 : BitVec 64).toNat = 0x04000000 from rfl] at h1
    exact Nat.le_of_not_lt h1
  have hlm : 8 * a1.toNat ≤ auxB.toNat - a0.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact ha0)),
      BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
      bv32_setWidth64_toNat, Nat.shiftLeft_eq] at h3
    change ¬ auxB.toNat - a0.toNat < a1.toNat * 8 % 2 ^ 64 at h3
    rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
  exact ⟨ha1, ha0, hlm, ha2, subLe ha2 h5, ha4, subLe ha4 h7⟩
public theorem lrat_carve_dims {certPtr workPtr dimPtr dimEnd lratPtr scr : BitVec 64}
    {cert : List UInt8} {c : Cert} {a2 a3 a4 a5 : UInt32} {scrOff workLen remScr : Nat}
    (hdp0 : dimPtr =
      certPtr + BitVec.ofNat 64 c.header.layout.auxOff + BitVec.setWidth 64 a2.toBitVec)
    (hde0 : dimEnd = dimPtr + BitVec.setWidth 64 a3.toBitVec)
    (hlp0 : lratPtr =
      certPtr + BitVec.ofNat 64 c.header.layout.auxOff + BitVec.setWidth 64 a4.toBitVec)
    (hsp0 : scr = workPtr + BitVec.ofNat 64 scrOff)
    (hsw32 : ∀ u : UInt32, BitVec.setWidth 64 u.toBitVec = BitVec.ofNat 64 u.toNat)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxEq : (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux)
    (hauxEnd : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (hdO : a2.toNat ≤ c.header.auxBytes.toNat) (hdL : a3.toNat ≤ c.header.auxBytes.toNat - a2.toNat)
    (hlO : a4.toNat ≤ c.header.auxBytes.toNat) (hlL : a5.toNat ≤ c.header.auxBytes.toNat - a4.toNat)
    (hworkFit : workPtr.toNat + workLen < 2 ^ 64) (hscrLe : scrOff ≤ workLen)
    (hrem : remScr = workLen - scrOff) :
    let auxOff := c.header.layout.auxOff
    let dimBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
    let lratBytes := sliceBytes cert (auxOff + a4.toNat) a5.toNat
    dimBytes.length = a3.toNat ∧ lratBytes.length = a5.toNat ∧
    sliceBytes c.aux a2.toNat a3.toNat = dimBytes ∧
    dimPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) ∧
    lratPtr = certPtr + BitVec.ofNat 64 (auxOff + a4.toNat) ∧
    dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length ∧
    dimPtr.toNat + dimBytes.length < 2 ^ 64 ∧ lratPtr.toNat + lratBytes.length < 2 ^ 64 ∧
    scr.toNat + remScr < 2 ^ 64 := by
  intro auxOff dimBytes lratBytes
  have hdl : dimBytes.length = a3.toNat := List.length_take_of_le (by simp; omega)
  have hll : lratBytes.length = a5.toNat := List.length_take_of_le (by simp; omega)
  have hdAux : sliceBytes c.aux a2.toNat a3.toNat = dimBytes := by
    rw [← hauxEq]; dsimp only [dimBytes, sliceBytes]
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hdp : dimPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) := by
    rw [hdp0, hsw32, ptr_add_ofNat_assoc]
  have hlp : lratPtr = certPtr + BitVec.ofNat 64 (auxOff + a4.toNat) := by
    rw [hlp0, hsw32, ptr_add_ofNat_assoc]
  have hde : dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length := by rw [hde0, hsw32, hdl]
  have hdf : dimPtr.toNat + dimBytes.length < 2 ^ 64 := by
    rw [hdp, hdl, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hlf : lratPtr.toNat + lratBytes.length < 2 ^ 64 := by
    rw [hlp, hll, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hsf : scr.toNat + remScr < 2 ^ 64 := by
    rw [hsp0, hrem, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  exact ⟨hdl, hll, hdAux, hdp, hlp, hde, hdf, hlf, hsf⟩
public theorem lrat_mark_carve_arith {scr swBv : BitVec 64} {remScr mv totNodes : Nat}
    (hsw256 : 256 ≤ swBv.toNat) (hswLe : swBv.toNat ≤ remScr) (hsf : scr.toNat + remScr < 2 ^ 64)
    (hmvB : mv < dimacsBound) (htot32 : totNodes < 2 ^ 32) :
    let v2tBv := ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat)) <<< (OfNat.ofNat 3 : Nat)
    let markBv := BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<< (OfNat.ofNat 3 : Nat)
    v2tBv.toNat = 8 * ((mv + 2) / 2) ∧ markBv.toNat = 8 * totNodes ∧
    (swBv - 128#64).toNat = swBv.toNat - 128 ∧ (v2tBv.toNat ≤ swBv.toNat - 128 →
      ((swBv - 128#64) - v2tBv).toNat = (swBv.toNat - 128) - 8 * ((mv + 2) / 2)) ∧
    (BitVec.ofNat 64 mv).toNat = mv ∧ (scr + 128#64).toNat + (swBv.toNat - 128) < 2 ^ 64 := by
  intro v2tBv markBv; have hmv64 : (BitVec.ofNat 64 mv).toNat = mv :=
    bv64_ofNat_toNat_of_lt (by unfold dimacsBound at hmvB; omega)
  have hmv2Lt : mv + 2 < 2 ^ 64 := by unfold dimacsBound at hmvB; omega
  have hmv2 : (BitVec.ofNat 64 mv + 2#64).toNat = mv + 2 := by
    have hsum : (BitVec.ofNat 64 mv).toNat + (2#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [hmv64]; simp [BitVec.toNat_ofNat]; exact hmv2Lt
    rw [bv64_add_toNat hsum, hmv64]; rfl
  have hv2t : v2tBv.toNat = 8 * ((mv + 2) / 2) := by
    dsimp [v2tBv]
    have hlt64 : ((mv + 2) / 2) * 2 ^ 3 < 2 ^ 64 := by unfold dimacsBound at hmvB; omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hmv2, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
    omega
  have htot64 : (BitVec.setWidth 64 (BitVec.ofNat 32 totNodes)).toNat = totNodes := by
    rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot32]
  have hmark : markBv.toNat = 8 * totNodes := by
    dsimp [markBv]; have hlt64 : totNodes * 2 ^ 3 < 2 ^ 64 := by omega
    rw [BitVec.toNat_shiftLeft, htot64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]; omega
  have hsw128 : (swBv - 128#64).toNat = swBv.toNat - 128 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega))
  refine ⟨hv2t, hmark, hsw128, fun hle => ?_, hmv64, ?_⟩
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hsw128, hv2t]
  · rw [bv64_add_toNat (by rw [show (128#64 : BitVec 64).toNat = 128 from rfl]; omega),
      show (128#64 : BitVec 64).toNat = 128 from rfl]; omega

public theorem lrat_setWidth64_eq (x : BitVec 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  have hx := x.isLt; apply BitVec.eq_of_toNat_eq
  rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (by omega)]

public theorem lrat_hdr_shl16 (x y : BitVec 32) :
    (BitVec.setWidth 64 x + BitVec.setWidth 64 y) <<< (OfNat.ofNat 4 : Nat) =
      BitVec.ofNat 64 (16 * ((UInt32.ofBitVec x).toNat + (UInt32.ofBitVec y).toNat)) := by
  have hx := x.isLt; have hy := y.isLt
  have hsum : (BitVec.setWidth 64 x + BitVec.setWidth 64 y).toNat = x.toNat + y.toNat := by
    rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, hsum, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by change (x.toNat + y.toNat) * 16 < 2 ^ 64; omega),
    bv64_ofNat_toNat_of_lt (by change 16 * ((UInt32.ofBitVec x).toNat +
      (UInt32.ofBitVec y).toNat) < 2 ^ 64; simp [UInt32.toNat_ofBitVec]; omega),
    show (2 : Nat) ^ (OfNat.ofNat 4 : Nat) = 16 from rfl]
  simp [UInt32.toNat_ofBitVec, Nat.mul_comm]

public theorem lrat_mark_idx_mul8 (tid : BitVec 32) :
    BitVec.setWidth 64 tid * 8#64 = BitVec.ofNat 64 (8 * tid.toNat) := by
  have hlt := tid.isLt; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega), Nat.mul_comm]

public theorem lrat_focus_hdrs_after_zero {in0Ptr certPtr workPtr : BitVec 64}
    {in0 cert wsSt : List UInt8} {A Rmid Rws1 Rws2 Rws3 F : Mem 64 → Prop} {m : Mem 64}
    (hin0Len : 64 ≤ in0.length) (hin0Fit : in0.length ≤ 2 ^ 64)
    (hcertLen : 64 ≤ cert.length) (hcertFit : cert.length ≤ 2 ^ 64)
    (hm : (A ⋆ ((Rmid ⋆ bytes certPtr cert) ⋆
      (((((bytes workPtr wsSt ⋆ Rws1) ⋆ Rws2) ⋆ Rws3) ⋆ bytes in0Ptr in0) ⋆ F))) m) :
    (bytes in0Ptr (probHdrAt in0).toBytes ⋆ (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
      (A ⋆ Rmid ⋆ bytes certPtr cert ⋆ bytes workPtr wsSt ⋆ Rws1 ⋆ Rws2 ⋆ Rws3 ⋆ F))) m ∧
    (bytes certPtr (certHdrAt cert).toBytes ⋆ (bytes (certPtr + 64#64) (cert.drop 64) ⋆
      (A ⋆ Rmid ⋆ bytes workPtr wsSt ⋆ Rws1 ⋆ Rws2 ⋆ Rws3 ⋆ bytes in0Ptr in0 ⋆ F))) m ∧
    (bytes workPtr wsSt ⋆ (A ⋆ Rmid ⋆ bytes certPtr cert ⋆ Rws1 ⋆ Rws2 ⋆ Rws3 ⋆
      bytes in0Ptr in0 ⋆ F)) m := by
  refine ⟨bytes_focus_probHdr hin0Len hin0Fit (sep_cast hm (by ac_rfl)),
    bytes_focus_certHdr hcertLen hcertFit (sep_cast hm (by ac_rfl)), sep_cast hm (by ac_rfl)⟩

public theorem lrat_mark_prem_mem_split {in0Ptr certPtr factPtr workPtr : BitVec 64}
    {in0 cert wsSt : List UInt8} {wsFact : List (BitVec 32)}
    {Cl V2t Mk Rmid Rsc Rmk F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Cl ⋆ (V2t ⋆ (Mk ⋆ ((Rmid ⋆ bytes certPtr cert) ⋆
      (((((bytes workPtr wsSt ⋆ array (t := i32) factPtr wsFact) ⋆ Rsc) ⋆ Rmk) ⋆
        bytes in0Ptr in0) ⋆ F))))) m) :
    (bytes certPtr cert ⋆ (array (t := i32) factPtr wsFact ⋆ (Cl ⋆ V2t ⋆ Mk ⋆ Rmid ⋆
      bytes workPtr wsSt ⋆ Rsc ⋆ Rmk ⋆ bytes in0Ptr in0 ⋆ F))) m ∧
    (Mk ⋆ (V2t ⋆ Cl ⋆ Rmid ⋆ bytes certPtr cert ⋆ bytes workPtr wsSt ⋆
      array (t := i32) factPtr wsFact ⋆ Rsc ⋆ Rmk ⋆ bytes in0Ptr in0 ⋆ F)) m ∧
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (array (t := i32) factPtr wsFact ⋆ Cl ⋆ V2t ⋆ Mk ⋆
      Rmid ⋆ bytes workPtr wsSt ⋆ Rsc ⋆ Rmk ⋆ F)) m :=
  ⟨sep_cast hm (by ac_rfl), sep_cast hm (by ac_rfl), sep_cast hm (by ac_rfl)⟩

public theorem lrat_hdr_carve_mem {scr certPtr workPtr in0Ptr : BitVec 64}
    {hdrWs : List (BitVec 64)} {cert in0 wsSt : List UInt8}
    {R1 R2 R3 F : Mem 64 → Prop} {remScr : Nat} {mH : Mem 64}
    (hHdrL : hdrWs.length = 10)
    (hm : (array (t := i64) scr hdrWs ⋆ (bytes certPtr cert ⋆
      region (scr + 80#64) (remScr - 80) ⋆
      (((((bytes workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆ F))) mH) :
    (region scr 80 ⋆ region (scr + 80#64) (remScr - 80) ⋆ bytes certPtr cert ⋆
      (((((bytes workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆ F)) mH ∧
    (bytes workPtr wsSt ⋆ (array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆
      region (scr + 80#64) (remScr - 80) ⋆ R1 ⋆ R2 ⋆ R3 ⋆ bytes in0Ptr in0 ⋆ F)) mH ∧
    (region (scr + 80#64) (remScr - 80) ⋆ (array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆
      (((((bytes workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆ F))) mH := by
  have hA : (array64 scr hdrWs ⋆ (bytes certPtr cert ⋆ region (scr + 80#64) (remScr - 80) ⋆
      (((((bytes workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆ F))) mH := by
    rw [lrat_array64_eq_array]; exact hm
  have hB := sep_mono (fun _ h => array64_to_region_len (n := 10) hHdrL (by decide) h) hA
  change (region scr 80 ⋆ _) mH at hB
  exact ⟨sep_cast hB (by ac_rfl), sep_cast hm (by ac_rfl), sep_cast hm (by ac_rfl)⟩

public theorem lrat_init_v2t_to_lm_mem {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {V2t Out Reg Mk Cl Tail Hdr St Fct Scp Mrk F : Mem 64 → Prop} {m1 : Mem 64}
    (hm1 : (V2t ⋆ (Out ⋆ Reg ⋆ Mk ⋆ Cl ⋆ Tail ⋆ Hdr ⋆ bytes certPtr cert ⋆
      (((((St ⋆ Fct) ⋆ Scp) ⋆ Mrk) ⋆ bytes in0Ptr in0) ⋆ F))) m1) :
    (V2t ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ (Mk ⋆ Out ⋆ Reg ⋆ Cl ⋆ Tail ⋆ Hdr ⋆
      St ⋆ Fct ⋆ Scp ⋆ Mrk ⋆ F))) m1 := sep_cast hm1 (by ac_rfl)

public theorem lrat_lm_to_zero_mark_mem {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {V2t Mk Out Reg Cl Tail Hdr St Fct Scp Mrk F : Mem 64 → Prop} {m2 : Mem 64}
    (hm2 : (V2t ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ (Mk ⋆ Out ⋆ Reg ⋆ Cl ⋆ Tail ⋆ Hdr ⋆
      St ⋆ Fct ⋆ Scp ⋆ Mrk ⋆ F))) m2) :
    (Mk ⋆ (V2t ⋆ Out ⋆ Reg ⋆ Cl ⋆ Tail ⋆ Hdr ⋆ bytes certPtr cert ⋆
      (((((St ⋆ Fct) ⋆ Scp) ⋆ Mrk) ⋆ bytes in0Ptr in0) ⋆ F))) m2 := sep_cast hm2 (by ac_rfl)

public theorem lrat_clbuf_arith_bounds {scr markPtr clBuf swBv : BitVec 64}
    {mv totNodes clLen remScr : Nat}
    (hmarkPtr : markPtr = scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2)))
    (hclBuf : clBuf = markPtr + BitVec.ofNat 64 (8 * totNodes))
    (_hmvB : mv < dimacsBound) (htot32 : totNodes < 2 ^ 32)
    (hscrFit : scr.toNat + remScr < 2 ^ 64) (hswLe : swBv.toNat ≤ remScr)
    (hv2tNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat)).toNat = 8 * ((mv + 2) / 2))
    (hmarkNat : (BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<<
      (OfNat.ofNat 3 : Nat)).toNat = 8 * totNodes)
    (hsubNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat)).toNat ≤ swBv.toNat - 128 →
      (swBv - 128#64 - (BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
        (OfNat.ofNat 3 : Nat)).toNat = swBv.toNat - 128 - 8 * ((mv + 2) / 2))
    (hv2tLe : 8 * ((mv + 2) / 2) ≤ swBv.toNat - 128)
    (hmLt : 8 * totNodes < swBv.toNat - 128 - 8 * ((mv + 2) / 2))
    (hcl0L : clLen = (swBv.toNat - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) / 8)
    (hdiv8 : 8 * ((swBv.toNat - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) / 8) =
      swBv.toNat - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) :
    (scr + 128#64 + (BitVec.ofNat 64 mv + 2) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat) + BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<<
      (OfNat.ofNat 3 : Nat)) = clBuf ∧
    ((swBv - 128 - (BitVec.ofNat 64 mv + 2) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat) -
      BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<< (OfNat.ofNat 3 : Nat)) >>>
      (OfNat.ofNat 3 : Nat)).toNat = clLen ∧
    clBuf.toNat + 8 * clLen < 2 ^ 64 ∧ (scr + 80#64).toNat + 16 < 2 ^ 64 := by
  have h1 : (BitVec.ofNat 64 mv + 2) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat) =
      BitVec.ofNat 64 (8 * ((mv + 2) / 2)) := by
    rw [show (2 : BitVec 64) = 2#64 from rfl]; apply BitVec.eq_of_toNat_eq
    rw [hv2tNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<< (OfNat.ofNat 3 : Nat) =
      BitVec.ofNat 64 (8 * totNodes) := by
    apply BitVec.eq_of_toNat_eq
    rw [hmarkNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub1 : (swBv - 128 - (BitVec.ofNat 64 mv + 2) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat)).toNat = swBv.toNat - 128 - 8 * ((mv + 2) / 2) :=
    hsubNat (by rw [hv2tNat]; exact hv2tLe)
  refine ⟨by rw [hclBuf, hmarkPtr, h1, h2], ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hcl0L, BitVec.toNat_sub_of_le]
    · rw [hsub1, hmarkNat]
    · rw [BitVec.le_def, hsub1, hmarkNat]; omega
  · have : scr.toNat + 128 + 8 * ((mv + 2) / 2) + 8 * totNodes + 8 * clLen < 2 ^ 64 := by
      rw [hcl0L, hdiv8]; omega
    rw [hclBuf, hmarkPtr, bv64_add_toNat (by simp [BitVec.toNat_ofNat]; omega),
      bv64_add_toNat (by simp [BitVec.toNat_ofNat]; omega),
      bv64_add_toNat (by simp [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * ((mv + 2) / 2) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * totNodes < 2 ^ 64)]
    omega
  · rw [bv64_add_toNat (by simp [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega

public theorem lrat_uncarve_mark_scratch {scr markPtr clBuf certPtr : BitVec 64}
    {cert : List UInt8} {Rfix : Mem 64 → Prop} {mv totNodes remScr swLen : Nat}
    {hdrWs outWs markWs clWs : List (BitVec 64)} {v2tWs : List (BitVec 32)} {m' : Mem 64}
    (hm' : (array (t := i32) (scr + 128#64) v2tWs ⋆ array (t := i64) markPtr markWs ⋆
      array (t := i64) (scr + 80#64) outWs ⋆ region (scr + 96#64) 32 ⋆
      array (t := i64) clBuf clWs ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆
      array (t := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix) m')
    (hswLe : swLen ≤ remScr) (hswGe : 256 ≤ swLen) (hscrFit : scr.toNat + remScr < 2 ^ 64)
    (hhL : hdrWs.length = 10) (hoL : outWs.length = 2) (hvL : v2tWs.length = 2 * ((mv + 2) / 2))
    (hmL : markWs.length = totNodes)
    (hcL : clWs.length = (swLen - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) / 8)
    (hmLe : 8 * ((mv + 2) / 2) + 8 * totNodes ≤ swLen - 128)
    (hdiv8 : 8 * ((swLen - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) / 8) =
      swLen - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes)
    (hmp : markPtr = scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2)))
    (hcb : clBuf = markPtr + BitVec.ofNat 64 (8 * totNodes)) :
    (region scr remScr ⋆ (bytes certPtr cert ⋆ Rfix)) m' := by
  subst hmp hcb
  exact lrat_reassemble_mark_scratch hswLe hswGe hscrFit hhL hoL hvL hmL hcL hmLe hdiv8
    (sep_cast hm' (by ac_rfl))

public theorem lrat_wp_read_step_arg {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {certPtr stepPtr : BitVec 64} {cert : List UInt8}
    {s : StepRec} {stepOff pos : Nat} {R : Mem 64 → Prop} (k : Nat) (hk : k < 6)
    (hna6 : s.header.nArg.toNat = 6) (hargsSz : s.args.size = s.header.nArg.toNat)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)))
    (hstepBnd : stepOff + 4 * (pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length)
    (hargsAt : ∀ (j : Nat) (hj : j < s.args.size), s.args[j]'hj = UInt32.ofNat (u32AtBytes cert
      (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j)))
    (hmCert : (bytes certPtr cert ⋆ R) m) {aIdx : Arg Val i64}
    {cont : Tup Val [i32] → Expr Val Cont [i64]}
    (haIdx : aIdx.val.toNat = 4 + s.header.nPrem.toNat + k)
    (hcont : wp Γ Q X (cont ((s.args[k]'(by omega)).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
      (Arg.var stepPtr, aIdx, ()) cont) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, by rw [haIdx]; omega,
    hmCert, ?_⟩
  dsimp only
  have heq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + aIdx.val.toNat)) =
      (s.args[k]'(by omega)).toBitVec := by
    rw [hargsAt k (by omega), haIdx, show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) =
        stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k by omega]; rfl
  rwa [heq]

public theorem lrat_clamp_sw_props {workLen : BitVec 64} {scrOff remScr : Nat}
    (hrem : remScr = workLen.toNat - scrOff) (hscrLe : scrOff ≤ workLen.toNat)
    (_hl64 : workLen.toNat < 2 ^ 64) :
    let rawSw := ((workLen - BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<<
      (OfNat.ofNat 3 : Nat)
    rawSw.toNat = (remScr / 8) * 8 ∧
    ((0x40000000#64 : BitVec 64).ult rawSw = true → 0x40000000 ≤ remScr ∧
      (0x40000000#64 : BitVec 64).toNat ≤ 0x40000000 ∧
      (0x40000000#64 : BitVec 64).toNat % 8 = 0) ∧
    ((0x40000000#64 : BitVec 64).ult rawSw = false →
      rawSw.toNat ≤ remScr ∧ rawSw.toNat ≤ 0x40000000 ∧ rawSw.toNat % 8 = 0) := by
  intro rawSw; have hraw : rawSw.toNat = (remScr / 8) * 8 := by
    dsimp only [rawSw]
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [bv64_ofNat_toNat_of_lt (by omega)]; exact hscrLe)),
      bv64_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    change (workLen.toNat - scrOff) / 8 * 8 % 2 ^ 64 = (remScr / 8) * 8
    rw [← hrem]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hraw, fun hgt => ?_, fun hle => ?_⟩
  · rw [BitVec.ult, decide_eq_true_eq, hraw] at hgt; simp only [BitVec.toNat_ofNat] at hgt
    exact ⟨Nat.le_trans (Nat.le_of_lt hgt) (Nat.div_mul_le_self remScr 8), Nat.le_refl _, by decide⟩
  · rw [BitVec.ult, decide_eq_false_iff_not, hraw] at hle
    exact ⟨by rw [hraw]; exact Nat.div_mul_le_self _ _,
      by rw [hraw]; exact Nat.le_of_not_lt hle, by rw [hraw]; exact Nat.mul_mod_left _ 8⟩

public theorem lrat_v2t_le {swBv : BitVec 64} {mv : Nat}
    (hsw128 : (swBv - 128#64).toNat = swBv.toNat - 128)
    (hv2tNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat)).toNat = 8 * ((mv + 2) / 2))
    (h1 : (swBv - 128#64).ult (((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat)) <<<
      (OfNat.ofNat 3 : Nat)) = false) : 8 * ((mv + 2) / 2) ≤ swBv.toNat - 128 := by
  rw [BitVec.ult, decide_eq_false_iff_not, hsw128, hv2tNat] at h1; exact Nat.le_of_not_lt h1

public theorem lrat_mark_lt {swBv : BitVec 64} {mv totN : Nat}
    (hv2tNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat)).toNat = 8 * ((mv + 2) / 2))
    (hmarkNat : (BitVec.setWidth 64 (BitVec.ofNat 32 totN) <<<
      (OfNat.ofNat 3 : Nat)).toNat = 8 * totN)
    (hsubNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
      (OfNat.ofNat 3 : Nat)).toNat ≤ swBv.toNat - 128 →
      (swBv - 128#64 - (BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
        (OfNat.ofNat 3 : Nat)).toNat = swBv.toNat - 128 - 8 * ((mv + 2) / 2))
    (hv2tLe : 8 * ((mv + 2) / 2) ≤ swBv.toNat - 128)
    (h2 : ((swBv - 128#64) - (((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat)) <<<
      (OfNat.ofNat 3 : Nat))).ule (BitVec.setWidth 64 (BitVec.ofNat 32 totN) <<<
      (OfNat.ofNat 3 : Nat)) = false) : 8 * totN < (swBv.toNat - 128) - 8 * ((mv + 2) / 2) := by
  rw [BitVec.ule, decide_eq_false_iff_not, hsubNat (by rw [hv2tNat]; exact hv2tLe), hmarkNat] at h2
  exact Nat.lt_of_not_le h2


#assert_std3 lrat_wp_load_array_u64
#assert_std3 lrat_wp_store_array_u32_loc
#assert_std3 lrat_pack_lo32_lo
#assert_std3 lrat_pack_lo32_hi
#assert_std3 lrat_pack_hi32_lo
#assert_std3 lrat_pack_hi32_hi
#assert_std3 lrat_bitvec_and1_cases
#assert_std3 lrat_parseClause_lit_bounds
#assert_std3 lrat_node_addr_eq
#assert_std3 lrat_pool_base_eq
#assert_std3 lrat_opAr_decode_of_raw
#assert_std3 lrat_subUnwrapNot?_of_rec
#assert_std3 lrat_varToTidMap_init
#assert_std3 lrat_varToTidMap_step
#assert_std3 lrat_markStamp_zero
#assert_std3 lrat_markStamp_next_clause
#assert_std3 lrat_markStamp_step_none
#assert_std3 lrat_markStamp_step_hit
#assert_std3 lrat_dagLitInClause_of_posMark
#assert_std3 lrat_dagLitInClause_of_negMark
#assert_std3 lrat_carve_mark_scratch
#assert_std3 lrat_reassemble_mark_scratch
#assert_std3 lrat_wp_store_array_u64
#assert_std3 lrat_wp_load_array_u32_loc
#assert_std3 lrat_decodeLitMap?_of_bound
#assert_std3 lrat_nodeRec?_some_of_lt
#assert_std3 lrat_wp_call_pool_elem
#assert_std3 lrat_wp_litmap_loop
#assert_std3 cpc_lrat_is_ws_wp
#assert_std3 cpc_lrat_skip_ws_comments_wp
#assert_std3 cpc_lrat_parse_nat_wp
#assert_std3 cpc_lrat_parse_clause_wp
#assert_std3 cpc_lrat_lit_in_clause_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
