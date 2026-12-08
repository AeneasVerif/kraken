/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Strings
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.lcnf_string_pos_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_alloc_mpz
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_str_alloc_cap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_step
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.r2b_utf8_decode_cp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings.L4aHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Strings
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Separation

/-!
# WP Soundness Proof for `lcnf_string_pos_op` (`Runtime.Proofs.Strings.lcnf_string_pos_op`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

local macro "r2b_sext" : tactic => `(tactic| (
  try rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 from by decide]
  try rw [show (BitVec.signExtend 64 1#32).toNat % 64 = 1 from by decide]))
local macro "r2b_lets" : tactic => `(tactic| (
  try dsimp only [Blocks.get_here, Blocks.get_there, vals]
  repeat (first
    | (rw [wp_let]
       dsimp only [Op.wp, OpCode.wp, Ty.hasFloat, List.any, i64, i32, i8, Ty.bool, vals,
         Arg.val_var, Arg.val_imm, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool]
       try rw [ite_eq_right (by decide)]
       try refine ⟨by decide, ?_⟩
       try dsimp only)
    | refine ⟨by decide, ?_⟩)))
local macro "r2b_call" h:ident : tactic =>
  `(tactic| (r2b_lets; refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_)))
local macro "r2b_ret" : tactic => `(tactic| (
  try dsimp only
  r2b_lets
  rw [wp_ret]
  dsimp only [vals, Arg.val_var, Arg.val_imm]))

/-! ## 1. Reusable Bit-Tag, Capacity, and `strPosOpVal` Lemmas -/

private theorem strMaxCap_lt_pow64 : strMaxCap < 2 ^ 64 := by
  unfold strMaxCap; decide

private theorem str_one_le_max : 1 ≤ strMaxCap := by
  unfold strMaxCap; decide

private theorem str_empty_valid : 0 < strMaxCap ∧ 0 < 1 ∧ 1 ≤ strMaxCap := by
  unfold strMaxCap; decide

private theorem rc1_nonneg : 0 ≤ (1#32 : BitVec 32).toInt := by decide

private theorem bv64_sext32_toNat : (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 := by
  decide

private theorem bv64_0_sub_1 : (0#64 : BitVec 64) - 1#64 = 0xffffffffffffffff#64 := rfl

private theorem mpzCanon_meta_shift {o : LcnfObj} (h : MpzCanon o) :
    o.mpzMeta >>> 32 = BitVec.ofNat 64 o.arrSize := by
  have hcap : o.cap < 2 ^ 32 := by have := h.2.2.2.2.2.2.2.2; omega
  have harr : o.arrSize < 2 ^ 32 := by
    have := h.2.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2.2; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i
  have hm : o.mpzMeta = BitVec.ofNat 64 o.cap ||| (BitVec.ofNat 64 o.arrSize <<< 32) := rfl
  rw [hm]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases hi32 : i < 32
  · have hcf : o.cap.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcap (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [show i < 64 by omega, show 32 + i < 64 by omega, hcf]
  · have haf : o.arrSize.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le harr (Nat.pow_le_pow_right (by decide) (by omega)))
    have hnot : ¬(32 + i < 64) := by omega
    by_cases hi64 : i < 64 <;> simp [hi64, haf, hnot]

private theorem list_take_succ_getElem {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
      exact congrArg (x :: ·) (ih (by simp at hk; omega))

private theorem list_take_succ_set_self {α : Type} (xs : List α) {k : Nat}
    (hk : k < xs.length) (v : α) : (xs.set k v).take (k + 1) = xs.take k ++ [v] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (ih (by simp at hk; omega))

private theorem list_set_last_of_len {α : Type} (xs : List α) {n : Nat}
    (hlen : xs.length = n + 1) (v : α) : xs.set n v = xs.take n ++ [v] := by
  have htake : (xs.set n v).take (n + 1) = xs.set n v :=
    List.take_of_length_le (by simp [hlen])
  rw [← htake]
  exact list_take_succ_set_self xs (by omega) v

private theorem list_all_take_succ {xs : List (BitVec 64)} {k : Nat} (hk : k < xs.length) :
    (xs.take (k + 1)).all (· == 0xffffffffffffffff#64) =
      ((xs.take k).all (· == 0xffffffffffffffff#64) &&
        (xs[k] == 0xffffffffffffffff#64)) := by
  rw [list_take_succ_getElem xs hk, List.all_append]; simp

private def mpzLimbsSuccAux (carry : BitVec 64) :
    List (BitVec 64) → List (BitVec 64) × BitVec 64
  | [] => ([], carry)
  | l :: ls =>
    let sum := l + carry
    let c' := if sum ≠ 0#64 then 0#64 else carry
    let res := mpzLimbsSuccAux c' ls
    (sum :: res.1, res.2)

private theorem mpzLimbsSuccAux_len (c : BitVec 64) (xs : List (BitVec 64)) :
    (mpzLimbsSuccAux c xs).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [mpzLimbsSuccAux, ih]

private theorem mpzLimbsSuccAux_snoc (c : BitVec 64) (xs : List (BitVec 64)) (x : BitVec 64) :
    mpzLimbsSuccAux c (xs ++ [x]) =
      let p := mpzLimbsSuccAux c xs
      let sum := x + p.2
      (p.1 ++ [sum], if sum ≠ 0#64 then 0#64 else p.2) := by
  induction xs generalizing c with
  | nil => by_cases hc : x + c = 0#64 <;> simp [mpzLimbsSuccAux, hc]
  | cons a xs ih =>
    simp only [List.cons_append, mpzLimbsSuccAux]
    rw [ih]; rfl

private theorem mpzLimbsSucc_length (xs : List (BitVec 64)) :
    (mpzLimbsSucc xs).length =
      if xs.all (· == 0xffffffffffffffff#64) then xs.length + 1 else xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [mpzLimbsSucc, List.all_cons]
    by_cases hx : x = 0xffffffffffffffff#64
    · simp only [hx, beq_self_eq_true, Bool.true_and, ↓reduceIte, List.length_cons, ih]
      split <;> rfl
    · simp [hx]

private theorem mpzLimbsSucc_eq_aux (xs : List (BitVec 64)) :
    mpzLimbsSucc xs =
      (mpzLimbsSuccAux 1#64 xs).1 ++
        (if xs.all (· == 0xffffffffffffffff#64) then [1#64] else []) ∧
      (mpzLimbsSuccAux 1#64 xs).2 =
        if xs.all (· == 0xffffffffffffffff#64) then 1#64 else 0#64 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    dsimp only [mpzLimbsSucc, mpzLimbsSuccAux, List.all_cons]
    by_cases hx : x = 0xffffffffffffffff#64
    · have hadd : (0xffffffffffffffff#64 : BitVec 64) + 1#64 = 0#64 := rfl
      simp only [hx, beq_self_eq_true, Bool.true_and, ↓reduceIte, hadd, List.cons_append]
      exact ⟨congrArg (0#64 :: ·) ih.1, ih.2⟩
    · have hadd : x + 1#64 ≠ 0#64 := by bv_omega
      have h0 : ∀ ys : List (BitVec 64), mpzLimbsSuccAux 0#64 ys = (ys, 0#64) := by
        intro ys; induction ys with
        | nil => rfl
        | cons y ys ihy =>
          simp only [mpzLimbsSuccAux, BitVec.add_zero]
          by_cases hy : y = 0#64 <;> simp [hy, ihy]
      simp [hx, hadd, h0]

private theorem mkMpzObj_canon {r : BitVec 64} {newLimbs : List (BitVec 64)}
    (hr0 : r ≠ 0#64) (hr8 : r.toNat % 8 = 0) (hle : newLimbs.length ≤ 33554429) :
    MpzCanon (mkMpzObj r 1#32 newLimbs) :=
  ⟨hr0, hr8, rc1_nonneg, by simp [mkMpzObj], rfl, rfl, rfl, Nat.le_refl _, hle⟩

private theorem mkMpzObj_header_eq (r : BitVec 64) (limbs : List (BitVec 64)) :
    (mkMpzObj r 1#32 limbs).header = mpzHeaderWord :=
  mkMpzObj_header r _ _ _

private theorem mkMpzObj_mpzMeta (r : BitVec 64) (rc : BitVec 32) (limbs : List (BitVec 64)) :
    (mkMpzObj r rc limbs).mpzMeta =
      BitVec.ofNat 64 limbs.length ||| (BitVec.ofNat 64 limbs.length <<< 32) := rfl

private theorem bv64_odd_and1_toNat_mod2 {x : BitVec 64} (h : (x &&& 1#64) ≠ 0#64) :
    x.toNat % 2 = 1 := by
  have h1 : (x &&& 1#64).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h1
  omega

private theorem bv64_eq_max_of_odd_shr1 {x : BitVec 64} (h : (x &&& 1#64) ≠ 0#64)
    (hs : x >>> 1 = 0x7fffffffffffffff#64) : x = 0xffffffffffffffff#64 := by
  have hmod := bv64_odd_and1_toNat_mod2 h
  have hdiv : x.toNat / 2 = 2 ^ 63 - 1 := by
    have h1 := congrArg BitVec.toNat hs
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
    simpa using h1
  apply BitVec.eq_of_toNat_eq
  change x.toNat = 2 ^ 64 - 1
  omega

private theorem bv64_shr1_succ_lt_of_ne_max {x : BitVec 64}
    (h : (x &&& 1#64) ≠ 0#64) (hne : x ≠ 0xffffffffffffffff#64) :
    (x >>> 1).toNat + 1 < 2 ^ 63 := by
  have hmod := bv64_odd_and1_toNat_mod2 h
  have hlt : x.toNat < 2 ^ 64 - 1 := by
    have hlt64 := x.isLt
    have : x.toNat ≠ 2 ^ 64 - 1 := fun heq => hne (BitVec.eq_of_toNat_eq heq)
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Nat.pow_one]
  omega

private theorem bv64_sext1_toNat : (BitVec.signExtend 64 1#32).toNat = 1 := rfl

private theorem bv64_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hlt : a < b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by bv_omega

private theorem bv64_1_ne_0 : (1#64 : BitVec 64) ≠ 0#64 := by decide
private theorem bv64_2_ne_0 : (2#64 : BitVec 64) ≠ 0#64 := by decide
private theorem bv64_2_ne_1 : (2#64 : BitVec 64) ≠ 1#64 := by decide
private theorem bv64_4_ne_0 : (4#64 : BitVec 64) ≠ 0#64 := by decide
private theorem bv64_4_ne_1 : (4#64 : BitVec 64) ≠ 1#64 := by decide
private theorem bv64_4_ne_2 : (4#64 : BitVec 64) ≠ 2#64 := by decide

private theorem bv64_5_ne_0 : (5#64 : BitVec 64) ≠ 0#64 :=
  (bv64_ne_of_lt (by omega) (by omega) (by omega)).symm

private theorem bv64_5_ne_1 : (5#64 : BitVec 64) ≠ 1#64 :=
  (bv64_ne_of_lt (by omega) (by omega) (by omega)).symm

private theorem bv64_5_ne_2 : (5#64 : BitVec 64) ≠ 2#64 :=
  (bv64_ne_of_lt (by omega) (by omega) (by omega)).symm

private theorem bv64_5_ne_4 : (5#64 : BitVec 64) ≠ 4#64 :=
  (bv64_ne_of_lt (by omega) (by omega) (by omega)).symm

private theorem strPosOpVal_op0 (bs : List UInt8) (idxV endV : BitVec 64) :
    strPosOpVal 0#64 bs idxV endV =
      if (idxV &&& 1#64) = 0#64 then 65#64
      else if (idxV >>> 1).toNat < bs.length then utf8DecodeCpAt bs (idxV >>> 1).toNat
      else 65#64 := by
  simp [strPosOpVal]

private theorem strPosOpVal_op1 (bs : List UInt8) (idxV endV : BitVec 64) :
    strPosOpVal 1#64 bs idxV endV =
      if (idxV &&& 1#64) = 0#64 then idxV
      else if (idxV >>> 1).toNat < bs.length then
        ((BitVec.ofNat 64 ((idxV >>> 1).toNat + utf8DecodeStepAt bs (idxV >>> 1).toNat)) <<< 1) |||
          1#64
      else ((BitVec.ofNat 64 ((idxV >>> 1).toNat + 1)) <<< 1) ||| 1#64 := by
  simp [strPosOpVal]

private theorem strPosOpVal_op2 (bs : List UInt8) (idxV endV : BitVec 64) :
    strPosOpVal 2#64 bs idxV endV =
      if (idxV &&& 1#64) = 0#64 then 1#64
      else if (idxV >>> 1).toNat < bs.length then 0#64 else 1#64 := by
  simp [strPosOpVal, bv64_2_ne_0, bv64_2_ne_1]

private theorem strPosOpVal_op4 (bs : List UInt8) (idxV endV : BitVec 64) :
    strPosOpVal 4#64 bs idxV endV =
      if (idxV &&& 1#64) = 0#64 then 0#64
      else if h : (idxV >>> 1).toNat < bs.length then
        BitVec.setWidth 64 bs[(idxV >>> 1).toNat].toBitVec
      else 0#64 := by
  simp [strPosOpVal, bv64_4_ne_0, bv64_4_ne_1, bv64_4_ne_2]

private theorem strPosOpVal_op5 (bs : List UInt8) (idxV endV : BitVec 64) :
    strPosOpVal 5#64 bs idxV endV =
      if (idxV &&& 1#64) = 0#64 then 0#64
      else if bs.length < (idxV >>> 1).toNat then 0#64
      else if h : (idxV >>> 1).toNat < bs.length then
        if (bs[(idxV >>> 1).toNat].toNat &&& 0xc0) ≠ 0x80 then 1#64 else 0#64
      else 1#64 := by
  simp [strPosOpVal, bv64_5_ne_0, bv64_5_ne_1, bv64_5_ne_2, bv64_5_ne_4]

/-! ## 2. Named Sub-AST Projections for `lcnf_string_pos_op_body` -/

private def posOp0Expr (s szV idxV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
              args := (Arg.var idxV, Arg.imm 1, ()) } fun p_4 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var p_4.fst, Arg.imm 0, ()) } fun p_5 =>
  Expr.jnz (Arg.var p_5.fst) (Expr.ret (Arg.imm 65, ()))
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_6 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var idxV, Arg.var p_6.fst, ()) } fun p_7 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                args := (Arg.var p_7.fst, Arg.var szV, ()) } fun p_8 =>
    Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm 65, ()))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s, Arg.imm 32, ()) }
        fun p =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_utf8_decode_cp"
        (Arg.var p.fst, Arg.var szV, Arg.var p_7.fst, ()) fun p =>
      Expr.ret (Arg.var p.fst, ())))

private def posOp1MpzCarryLoopExpr (nlV outV allOnesV : Val i64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _JsExit => Blocks.cons (fun _ => Expr.ret (Arg.var outV, ())) Blocks.nil)
    fun JsExit =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                   args := (Arg.var allOnesV, Arg.imm 0, ()) } fun p_18 =>
      Expr.jnz (Arg.var p_18.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outV, Arg.imm 16, ()) } fun p_19 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.imm 8, Arg.var nlV, ()) } fun p_20 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_19.fst, Arg.var p_20.fst, ()) } fun p_21 =>
        Expr.store (t := i64) (Arg.imm 1) (Arg.var p_21.fst) (Expr.jump JsExit.fst ()))
        (Expr.jump JsExit.fst ())

private def posOp1MpzLoop2Expr (idxV nlV outV allOnesV : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js2 =>
      Blocks.cons
        (fun p_16 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                      args := (Arg.var p_16.snd.fst, Arg.var nlV, ()) } fun p_17 =>
          Expr.jnz (Arg.var p_17.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var idxV, Arg.imm 16, ()) } fun p_18 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 8, Arg.var p_16.snd.fst, ()) } fun p_19 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_18.fst, Arg.var p_19.fst, ()) } fun p_20 =>
            Expr.load i64 (Arg.var p_20.fst) fun p_21 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_21, Arg.var p_16.fst, ()) } fun p_22 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var outV, Arg.imm 16, ()) } fun p_23 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.imm 8, Arg.var p_16.snd.fst, ()) } fun p_24 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_23.fst, Arg.var p_24.fst, ()) } fun p_25 =>
            Expr.store (t := i64) (Arg.var p_22.fst) (Arg.var p_25.fst)
              (Expr.group (sig := [[i64]])
                (fun _Js3 =>
                  Blocks.cons
                    (fun p_26 =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var p_16.snd.fst, Arg.imm 1, ()) } fun p_27 =>
                      Expr.jump Js2.fst (Arg.var p_26.fst, Arg.var p_27.fst, ()))
                    Blocks.nil)
                fun Js3 =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                               args := (Arg.var p_22.fst, Arg.imm 0, ()) } fun p_26 =>
                  Expr.jnz (Arg.var p_26.fst)
                    (Expr.jump Js3.fst (Arg.imm 0, ()))
                    (Expr.jump Js3.fst (Arg.var p_16.fst, ()))))
            (posOp1MpzCarryLoopExpr nlV outV allOnesV))
        Blocks.nil)
    fun Js2 => Expr.jump Js2.fst (Arg.imm 1, Arg.imm 0, ())

private def posOp1MpzExpr (rt idxV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var idxV, Arg.imm 8, ()) } fun p_7 =>
  Expr.load i64 (Arg.var p_7.fst) fun p_8 =>
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 32, ()) } fun p_9 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
              args := (Arg.var p_8, Arg.var p_9.fst, ()) } fun p_10 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
              args := (Arg.imm 0, Arg.imm 1, ()) } fun p_11 =>
  Expr.group (sig := [[i64, i64]])
    (fun Js =>
      Blocks.cons
        (fun p_12 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                      args := (Arg.var p_12.snd.fst, Arg.var p_10.fst, ()) } fun p_13 =>
          Expr.jnz (Arg.var p_13.fst)
            (Expr.group (sig := [[i64]])
              (fun _Js1 =>
                Blocks.cons
                  (fun p_14 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_12.snd.fst, Arg.imm 1, ()) } fun p_15 =>
                    Expr.jump Js.fst (Arg.var p_14.fst, Arg.var p_15.fst, ()))
                  Blocks.nil)
              (fun Js1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var idxV, Arg.imm 16, ()) } fun p_14 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.imm 8, Arg.var p_12.snd.fst, ()) } fun p_15 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_14.fst, Arg.var p_15.fst, ()) } fun p_16 =>
                Expr.load i64 (Arg.var p_16.fst) fun p_17 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                            args := (Arg.var p_17, Arg.var p_11.fst, ()) } fun p_18 =>
                Expr.jnz (Arg.var p_18.fst)
                  (Expr.jump Js1.fst (Arg.imm 0, ()))
                  (Expr.jump Js1.fst (Arg.var p_12.fst, ()))))
            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var p_10.fst, Arg.var p_12.fst, ()) } fun p_14 =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_alloc_mpz"
              (Arg.var rt, Arg.var p_14.fst, Arg.var p_14.fst, ()) fun p_15 =>
            posOp1MpzLoop2Expr idxV p_10.fst p_15.fst p_12.fst))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 1, Arg.imm 0, ())

private def posOp1Expr (rt s szV idxV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
              args := (Arg.var idxV, Arg.imm 1, ()) } fun p_5 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var p_5.fst, Arg.imm 0, ()) } fun p_6 =>
  Expr.jnz (Arg.var p_6.fst) (posOp1MpzExpr rt idxV)
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_7 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var idxV, Arg.var p_7.fst, ()) } fun p_8 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                args := (Arg.var p_8.fst, Arg.var szV, ()) } fun p_9 =>
    Expr.jnz (Arg.var p_9.fst)
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                   args := (Arg.var p_8.fst, Arg.imm 9223372036854775807, ()) } fun p_10 =>
      Expr.jnz (Arg.var p_10.fst)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_alloc_mpz"
          (Arg.var rt, Arg.imm 1, Arg.imm 1, ()) fun p_11 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_11.fst, Arg.imm 16, ()) } fun p_12 =>
        Expr.store (t := i64) (Arg.imm 9223372036854775808) (Arg.var p_12.fst)
          (Expr.ret (Arg.var p_11.fst, ())))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p_8.fst, Arg.imm 1, ()) } fun p_11 =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_12 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                     args := (Arg.var p_11.fst, Arg.var p_12.fst, ()) } fun p_13 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                     args := (Arg.var p_13.fst, Arg.imm 1, ()) } fun p_14 =>
        Expr.ret (Arg.var p_14.fst, ())))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s, Arg.imm 32, ()) }
        fun p =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_utf8_decode_step"
        (Arg.var p.fst, Arg.var szV, Arg.var p_8.fst, ()) fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_8.fst, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_10 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var p.fst, Arg.var p_10.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.or i64,
                  args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
      Expr.ret (Arg.var p.fst, ())))

private def posOp2Expr (szV idxV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
              args := (Arg.var idxV, Arg.imm 1, ()) } fun p_6 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var p_6.fst, Arg.imm 0, ()) } fun p_7 =>
  Expr.jnz (Arg.var p_7.fst) (Expr.ret (Arg.imm 1, ()))
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_8 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var idxV, Arg.var p_8.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                args := (Arg.var p.fst, Arg.var szV, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 1, ())) (Expr.ret (Arg.imm 0, ())))

private def posOp3ClampExpr (v szV : Val i64)
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun _Js => Blocks.cons (fun p => k p.fst) Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                args := (Arg.var v, Arg.imm 1, ()) } fun p_8 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                args := (Arg.var p_8.fst, Arg.imm 0, ()) } fun p_9 =>
    Expr.jnz (Arg.var p_9.fst)
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_10 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                  args := (Arg.var v, Arg.var p_10.fst, ()) } fun p =>
      Expr.group (sig := [[i64]])
        (fun _Js_1 => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
        fun Js_1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool,
                    args := (Arg.var p.fst, Arg.var szV, ()) } fun p_11 =>
        Expr.jnz (Arg.var p_11.fst) (Expr.jump Js_1.fst (Arg.var szV, ()))
          (Expr.jump Js_1.fst (Arg.var p.fst, ())))
      (Expr.jump Js.fst (Arg.var szV, ()))

private def posOp3CountLoopExpr (s bV eV : Val i64)
    (k : Tup Val [i64, i64] → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun Js =>
      Blocks.cons
        (fun p_11 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                      args := (Arg.var p_11.snd.fst, Arg.var eV, ()) } fun p_12 =>
          Expr.jnz (Arg.var p_12.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s, Arg.imm 32, ()) }
              fun p =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_utf8_decode_step"
              (Arg.var p.fst, Arg.var eV, Arg.var p_11.snd.fst, ()) fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_11.snd.fst, Arg.var p.fst, ()) } fun p =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_11.fst, Arg.imm 1, ()) } fun p_13 =>
            Expr.jump Js.fst (Arg.var p_13.fst, Arg.var p.fst, ()))
            (k p_11))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.var bV, ())

private def posOp3SliceExpr (rt s bV eV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
              args := (Arg.var bV, Arg.var eV, ()) } fun p_9 =>
  Expr.jnz (Arg.var p_9.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
      (Arg.var rt, Arg.imm 1, Arg.imm 0, Arg.imm 0, ()) fun p =>
    Expr.ret (Arg.var p.fst, ()))
    (Expr.let_
      { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var eV, Arg.var bV, ()) }
      fun p_10 =>
    posOp3CountLoopExpr s bV eV fun p_11 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_10.fst, Arg.imm 1, ()) } fun p_13 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
        (Arg.var rt, Arg.var p_13.fst, Arg.var p_10.fst, Arg.var p_11.fst, ()) fun p_14 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_14.fst, Arg.imm 32, ()) } fun p_15 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var s, Arg.imm 32, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.var bV, ()) } fun p =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "r2_mem_copy_bytes"
        (Arg.var p_15.fst, Arg.var p.fst, Arg.var p_10.fst, ()) fun _ =>
      Expr.ret (Arg.var p_14.fst, ()))

private def posOp3AdjustExpr (s szV bV eV : Val i64)
    (k : Val i64 → Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64]])
    (fun _Js => Blocks.cons (fun p => k p.fst p.snd.fst) Blocks.nil)
    fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                args := (Arg.var bV, Arg.var eV, ()) } fun p_8 =>
    Expr.jnz (Arg.var p_8.fst)
      (Expr.group (sig := [[i64, i64]])
        (fun _Js1 =>
          Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ()))
            Blocks.nil)
        fun Js1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s, Arg.imm 32, ()) }
          fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var bV, ()) }
          fun p =>
        Expr.load i8 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 64, args := (Arg.var ld, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.and i64, args := (Arg.var p.fst, Arg.imm 192, ()) }
          fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                    args := (Arg.var p.fst, Arg.imm 128, ()) } fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.jump Js1.fst (Arg.var szV, Arg.var eV, ()))
          (Expr.group (sig := [[i64]])
            (fun _Js2 =>
              Blocks.cons (fun p => Expr.jump Js1.fst (Arg.var bV, Arg.var p.fst, ())) Blocks.nil)
            fun Js2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                        args := (Arg.var eV, Arg.var szV, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.group (sig := [[i64]])
                (fun _Js3 =>
                  Blocks.cons (fun p => Expr.jump Js2.fst (Arg.var p.fst, ())) Blocks.nil)
                fun Js3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var s, Arg.imm 32, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.var eV, ()) } fun p =>
                Expr.load i8 (Arg.var p.fst) fun ld =>
                Expr.let_
                  { sig := [i8], code := OpCode.zext 8 64, args := (Arg.var ld, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.and i64,
                    args := (Arg.var p.fst, Arg.imm 192, ()) } fun p =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                            args := (Arg.var p.fst, Arg.imm 128, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.jump Js3.fst (Arg.var szV, ()))
                  (Expr.jump Js3.fst (Arg.var eV, ())))
              (Expr.jump Js2.fst (Arg.var eV, ()))))
      (Expr.jump Js.fst (Arg.var bV, Arg.var eV, ()))

private def posOp3Expr (rt s szV idxV endV : Val i64) : Expr Val Cont [i64] :=
  posOp3ClampExpr idxV szV fun bV =>
    posOp3ClampExpr endV szV fun eV =>
      posOp3AdjustExpr s szV bV eV fun bV' eV' =>
        posOp3SliceExpr rt s bV' eV'

private def posOp4Expr (s szV idxV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
              args := (Arg.var idxV, Arg.imm 1, ()) } fun p_8 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var p_8.fst, Arg.imm 0, ()) } fun p_9 =>
  Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_10 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var idxV, Arg.var p_10.fst, ()) } fun p_11 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool,
                args := (Arg.var p_11.fst, Arg.var szV, ()) } fun p_12 =>
    Expr.jnz (Arg.var p_12.fst) (Expr.ret (Arg.imm 0, ()))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s, Arg.imm 32, ()) }
        fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.var p_11.fst, ()) } fun p =>
      Expr.load i8 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i8], code := OpCode.zext 8 64, args := (Arg.var ld, ()) } fun p =>
      Expr.ret (Arg.var p.fst, ())))

private def posOp5Expr (s szV idxV : Val i64) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
              args := (Arg.var idxV, Arg.imm 1, ()) } fun p_9 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
              args := (Arg.var p_9.fst, Arg.imm 0, ()) } fun p_10 =>
  Expr.jnz (Arg.var p_10.fst) (Expr.ret (Arg.imm 0, ()))
    (Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_11 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var idxV, Arg.var p_11.fst, ()) } fun p_12 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool,
                args := (Arg.var p_12.fst, Arg.var szV, ()) } fun p_13 =>
    Expr.jnz (Arg.var p_13.fst) (Expr.ret (Arg.imm 0, ()))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
          args := (Arg.var p_12.fst, Arg.var szV, ()) }
        fun p_14 =>
      Expr.jnz (Arg.var p_14.fst) (Expr.ret (Arg.imm 1, ()))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var s, Arg.imm 32, ()) }
          fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.var p_12.fst, ()) } fun p =>
        Expr.load i8 (Arg.var p.fst) fun ld =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 64, args := (Arg.var ld, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.and i64,
                    args := (Arg.var p.fst, Arg.imm 192, ()) } fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                    args := (Arg.var p.fst, Arg.imm 128, ()) } fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 1, ())) (Expr.ret (Arg.imm 0, ())))))

/-! ## 3. Per-Opcode and Slice-Phase WP Helpers -/

private theorem lcnf_string_pos_op0_wp {Γ : Env}
    (hr2b_utf8_decode_cp : Γ.Has "r2b_utf8_decode_cp" r2bUtf8DecodeCpSpec)
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV endV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (strPosOpVal 0#64 (strPayload sObj) idxV endV, ()) m') :
    wp Γ Q X (posOp0Expr sObj.addr (BitVec.ofNat 64 (strPayload sObj).length) idxV) m := by
  let bs := strPayload sObj
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hszTo : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      ← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      Std.ExtHashMap.sep_comm (lcnfObjMem sObj) (rtC0Inv rt st)]
    exact hm
  obtain ⟨Rest, hmExp, _⟩ := strObj_expose_bytes hcanon hmS
  dsimp only [posOp0Expr]
  r2b_lets
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [decide_eq_true_eq, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha0 : (idxV &&& 1#64) = 0#64 := hc
    r2b_ret
    have hsp := hPost m (sep_cast hm (by ac_rfl))
    rwa [strPosOpVal_op0, ite_eq_left ha0] at hsp
  · simp only [decide_eq_false_iff_not, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha1 : (idxV &&& 1#64) ≠ 0#64 := hc
    r2b_lets
    r2b_sext
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      r2b_ret
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rwa [strPosOpVal_op0, ite_eq_right ha1, ite_eq_right (Nat.not_lt_of_le hc)] at hsp
    · simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      have hlt : (idxV >>> 1).toNat < bs.length := Nat.lt_of_not_le hc
      r2b_call hr2b_utf8_decode_cp
      dsimp only [r2bUtf8DecodeCpSpec, vals, Tup.map, Arg.val]
      refine ⟨bs, Rest, hszTo.symm, hmExp, ?_⟩
      r2b_ret
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rwa [strPosOpVal_op0, ite_eq_right ha1, ite_eq_left hlt] at hsp

private theorem posOp1_mpz_loop1_wp {Γ : Env}
    {iObj : LcnfObj} {xs : List (BitVec 64)} {Rest : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kCont : Val i64 → Expr Val Cont [i64]}
    (hcanon : MpzCanon iObj) (hxs : xs = iObj.limbs.take iObj.arrSize)
    (hm : (array64 (iObj.addr + 16#64) iObj.limbs ⋆ Rest) m)
    (hk : wp Γ Q X (kCont (if xs.all (· == 0xffffffffffffffff#64) then 1#64 else 0#64)) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun p_12 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool,
                          args := (Arg.var p_12.snd.fst,
                                   Arg.var (BitVec.ofNat 64 iObj.arrSize), ()) } fun p_13 =>
              Expr.jnz (Arg.var p_13.fst)
                (Expr.group (sig := [[i64]])
                  (fun _Js1 =>
                    Blocks.cons
                      (fun p_14 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var p_12.snd.fst, Arg.imm 1, ()) } fun p_15 =>
                        Expr.jump Js.fst (Arg.var p_14.fst, Arg.var p_15.fst, ()))
                      Blocks.nil)
                  (fun Js1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var iObj.addr, Arg.imm 16, ()) } fun p_14 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.imm 8, Arg.var p_12.snd.fst, ()) } fun p_15 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var p_14.fst, Arg.var p_15.fst, ()) } fun p_16 =>
                    Expr.load i64 (Arg.var p_16.fst) fun p_17 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool,
                                args := (Arg.var p_17, Arg.var 0xffffffffffffffff#64, ()) }
                      fun p_18 =>
                    Expr.jnz (Arg.var p_18.fst)
                      (Expr.jump Js1.fst (Arg.imm 0, ()))
                      (Expr.jump Js1.fst (Arg.var p_12.fst, ()))))
                (kCont p_12.fst))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 1, Arg.imm 0, ())) m := by
  have hnlMax := hcanon.2.2.2.2.2.2.2.2
  have hnlLeCap := hcanon.2.2.2.2.2.2.2.1
  have hcapLen := hcanon.2.2.2.2.2.2.1
  have hnl64 : iObj.arrSize < 2 ^ 64 := by omega
  have hnlTo : (BitVec.ofNat 64 iObj.arrSize).toNat = iObj.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl64]
  have hxsLen : xs.length = iObj.arrSize := by
    rw [hxs, List.length_take, Nat.min_eq_left (by omega)]
  refine FC.Ext.wp_loop_inv
    (fun (ps : Tup Val [i64, i64]) mL =>
      mL = m ∧ ∃ j : Nat, j ≤ iObj.arrSize ∧ ps.2.1 = BitVec.ofNat 64 j ∧
        ps.1 = if (xs.take j).all (· == 0xffffffffffffffff#64) then 1#64 else 0#64)
    (fun (ps : Tup Val [i64, i64]) _ => iObj.arrSize - ps.2.1.toNat) ?_ ?_
  · intro Jlp hJlp
    change LeanQbe.T.wp _ _ _ _ _
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJlp (1#64, 0#64, ()) m ⟨rfl, 0, Nat.zero_le _, rfl, by simp⟩
  · intro Jlp ⟨allOnes, jBV, ⟨⟩⟩ mL ⟨hmL, j, hjLe, hjEq, hAO⟩ hRec
    subst mL; subst hjEq
    have hj64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt hjLe hnl64
    have hjTo : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
    r2b_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ult, decide_eq_true_eq, hjTo, hnlTo] at hc
      have hjLimb : (BitVec.ofNat 64 j).toNat < iObj.limbs.length := by omega
      have hld := r2b_c0_load_array64_add16_mul8 hm hjLimb
      refine wp_join_group
        (P := fun (xs1 : Tup Val [i64]) m1 =>
          m1 = m ∧
          xs1.1 = if (xs.take (j + 1)).all (· == 0xffffffffffffffff#64) then 1#64 else 0#64)
        ?_ ?_
      · intro _ ⟨ao1, ⟨⟩⟩ m1 ⟨hm1Eq, hao1⟩
        subst m1
        r2b_lets
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        have hj1Eq : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hnl64)]
        refine hRec (ao1, BitVec.ofNat 64 j + 1#64, ()) m ?_
          ⟨rfl, j + 1, hc, hj1Eq, hao1⟩
        dsimp only
        have hj1To : (BitVec.ofNat 64 j + 1#64).toNat = j + 1 := by
          rw [hj1Eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hnl64)]
        rw [hjTo, hj1To]; omega
      · intro J1 hJ1
        r2b_lets
        refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ iObj.limbs[j]
          (by simpa [Arg.val_var, hjTo] using hld) ?_
        r2b_lets
        have hjXs : j < xs.length := by omega
        have hget : iObj.limbs[j]'(by omega) = xs[j] := by simp [hxs, List.getElem_take]
        rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun hne => ?_, fun heq => ?_⟩
        · simp only [decide_eq_true_eq] at hne
          rw [wp_jump]; dsimp only [vals, Arg.val_imm]
          have hne' : xs[j] ≠ 0xffffffffffffffff#64 := by rw [← hget]; exact hne
          have hallF : (xs.take (j + 1)).all (· == 0xffffffffffffffff#64) = false := by
            rw [list_all_take_succ hjXs]; simp [hne']
          exact hJ1 (0#64, ()) m ⟨rfl, by simp [hallF]⟩
        · simp only [decide_eq_false_iff_not, Classical.not_not] at heq
          rw [wp_jump]; dsimp only [vals, Arg.val_var]
          have heq' : xs[j] = 0xffffffffffffffff#64 := by rw [← hget]; exact heq
          have hallEq : (xs.take (j + 1)).all (· == 0xffffffffffffffff#64) =
              (xs.take j).all (· == 0xffffffffffffffff#64) := by
            rw [list_all_take_succ hjXs]; simp [heq']
          exact hJ1 (allOnes, ()) m ⟨rfl, by rw [hAO, hallEq]⟩
    · simp only [BitVec.ult, decide_eq_false_iff_not, hjTo, hnlTo] at hc
      have hjEnd : j = iObj.arrSize := by omega
      subst hjEnd
      dsimp only at hAO
      rw [hxs, List.take_take, Nat.min_self, ← hxs] at hAO
      rw [hAO]
      exact hk

private theorem posOp1_mpz_loop2_wp {Γ : Env}
    {rt out : BitVec 64} {st1 : RtC0State} {iObj sObj : LcnfObj} {objs : List LcnfObj}
    {k : Nat} {xs outXs0 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : MpzCanon iObj) (hxs : xs = iObj.limbs.take iObj.arrSize)
    (hleMax : (mpzLimbsSucc xs).length ≤ 33554429)
    (houtLen : outXs0.length = (mpzLimbsSucc xs).length)
    (hm : (array64 (out + 16#64) outXs0 ⋆ (array64 (iObj.addr + 16#64) iObj.limbs ⋆
        (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
          cell64 (out + 8#64)
            (BitVec.ofNat 64 (mpzLimbsSucc xs).length |||
              (BitVec.ofNat 64 (mpzLimbsSucc xs).length <<< 32)) ⋆
          cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
          lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R))) m)
    (hpost : ∀ outXs m',
      outXs = mpzLimbsSucc xs →
      (array64 (out + 16#64) outXs ⋆ (array64 (iObj.addr + 16#64) iObj.limbs ⋆
        (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
          cell64 (out + 8#64)
            (BitVec.ofNat 64 (mpzLimbsSucc xs).length |||
              (BitVec.ofNat 64 (mpzLimbsSucc xs).length <<< 32)) ⋆
          cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
          lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R))) m' →
      Q (out, ()) m') :
    wp Γ Q X
      (posOp1MpzLoop2Expr iObj.addr (BitVec.ofNat 64 iObj.arrSize) out
        (if xs.all (· == 0xffffffffffffffff#64) then 1#64 else 0#64)) m := by
  let _ := hleMax
  have hnlMax := hcanon.2.2.2.2.2.2.2.2
  have hnlLeCap := hcanon.2.2.2.2.2.2.2.1
  have hcapLen := hcanon.2.2.2.2.2.2.1
  have hnl64 : iObj.arrSize < 2 ^ 64 := by omega
  have hnlTo : (BitVec.ofNat 64 iObj.arrSize).toNat = iObj.arrSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl64]
  have hxsLen : xs.length = iObj.arrSize := by
    rw [hxs, List.length_take, Nat.min_eq_left (by omega)]
  have hnewLenEq : (mpzLimbsSucc xs).length =
      if xs.all (· == 0xffffffffffffffff#64) then iObj.arrSize + 1 else iObj.arrSize := by
    rw [mpzLimbsSucc_length, hxsLen]
  dsimp only [posOp1MpzLoop2Expr]
  refine FC.Ext.wp_loop_inv
    (fun (ps : Tup Val [i64, i64]) mL =>
      ∃ (outXs : List (BitVec 64)) (j : Nat),
        j ≤ iObj.arrSize ∧ ps.2.1 = BitVec.ofNat 64 j ∧
        outXs.length = (mpzLimbsSucc xs).length ∧
        mpzLimbsSuccAux 1#64 (xs.take j) = (outXs.take j, ps.1) ∧
        (array64 (out + 16#64) outXs ⋆ (array64 (iObj.addr + 16#64) iObj.limbs ⋆
          (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
            cell64 (out + 8#64)
              (BitVec.ofNat 64 (mpzLimbsSucc xs).length |||
                (BitVec.ofNat 64 (mpzLimbsSucc xs).length <<< 32)) ⋆
            cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
            lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R))) mL)
    (fun (ps : Tup Val [i64, i64]) _ => iObj.arrSize - ps.2.1.toNat) ?_ ?_
  · intro Jlp hJlp
    change LeanQbe.T.wp _ _ _ _ _
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJlp (1#64, 0#64, ()) m
      ⟨outXs0, 0, Nat.zero_le _, rfl, houtLen, by simp [mpzLimbsSuccAux], hm⟩
  · intro Jlp ⟨cBV, jBV, ⟨⟩⟩ mL ⟨outXs, j, hjLe, hjEq, houtL, hAux, hmL⟩ hRec
    subst hjEq
    have hj64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt hjLe hnl64
    have hjTo : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
    r2b_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ult, decide_eq_true_eq, hjTo, hnlTo] at hc
      have hjLimb : (BitVec.ofNat 64 j).toNat < iObj.limbs.length := by omega
      have hmL' : (array64 (iObj.addr + 16#64) iObj.limbs ⋆ (array64 (out + 16#64) outXs ⋆
          (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
            cell64 (out + 8#64)
              (BitVec.ofNat 64 (mpzLimbsSucc xs).length |||
                (BitVec.ofNat 64 (mpzLimbsSucc xs).length <<< 32)) ⋆
            cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
            lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R))) mL := by
        rw [← Std.ExtHashMap.sep_assoc,
          Std.ExtHashMap.sep_comm (array64 (iObj.addr + 16#64) iObj.limbs)
            (array64 (out + 16#64) outXs),
          Std.ExtHashMap.sep_assoc]
        exact hmL
      have hld := r2b_c0_load_array64_add16_mul8 (i := BitVec.ofNat 64 j) hmL' hjLimb
      r2b_lets
      refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ iObj.limbs[j]
        (by simpa only [Arg.val_var, Arg.val_imm, lift2, hjTo,
          show (16 : BitVec 64) = 16#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl] using hld)
        ?_
      r2b_lets
      have hget : iObj.limbs[j]'(by omega) = xs[j]'(by omega) := by
        simp [hxs, List.getElem_take]
      let sumBV := iObj.limbs[j] + cBV
      have hjOut : (BitVec.ofNat 64 j).toNat < outXs.length := by
        rw [houtL, hnewLenEq]; split <;> omega
      obtain ⟨hok, hmStore⟩ :=
        r2b_c0_store_array64_add16_mul8 (a := out) (i := BitVec.ofNat 64 j) sumBV hmL hjOut
      rw [wp_store]; dsimp only [Arg.val_var, Arg.val_imm]
      refine ⟨by simpa only [show (16 : BitVec 64) = 16#64 from rfl,
        show (8 : BitVec 64) = 8#64 from rfl, hjTo] using hok, ?_⟩
      let outXs1 := outXs.set j sumBV
      have hm1 : (array64 (out + 16#64) outXs1 ⋆ (array64 (iObj.addr + 16#64) iObj.limbs ⋆
          (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
            cell64 (out + 8#64)
              (BitVec.ofNat 64 (mpzLimbsSucc xs).length |||
                (BitVec.ofNat 64 (mpzLimbsSucc xs).length <<< 32)) ⋆
            cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
            lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R)))
          (storeMem mL i64 (out + 16#64 + 8#64 * BitVec.ofNat 64 j) sumBV) := by
        simpa only [hjTo, outXs1, sumBV] using hmStore
      have hAux1 : ∀ c' : BitVec 64,
          c' = (if sumBV ≠ 0#64 then 0#64 else cBV) →
          mpzLimbsSuccAux 1#64 (xs.take (j + 1)) = (outXs1.take (j + 1), c') := by
        intro c' hc'
        dsimp only at hAux
        have hsum : sumBV = xs[j] + cBV := congrArg (· + cBV) hget
        rw [hsum] at hc'
        rw [list_take_succ_getElem xs (by omega), mpzLimbsSuccAux_snoc, hAux,
          list_take_succ_set_self outXs (by rw [houtL, hnewLenEq]; split <;> omega) sumBV,
          hc']
        dsimp only; simp only [hsum]
      refine wp_join_group
        (P := fun (ps3 : Tup Val [i64]) m3 =>
          m3 = storeMem mL i64 (out + 16#64 + 8#64 * BitVec.ofNat 64 j) sumBV ∧
          mpzLimbsSuccAux 1#64 (xs.take (j + 1)) = (outXs1.take (j + 1), ps3.1))
        ?_ ?_
      · intro _ ⟨c', ⟨⟩⟩ m3 ⟨hm3Eq, hAux'⟩
        subst m3
        r2b_lets
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        have hj1Eq : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hnl64)]
        refine hRec (c', BitVec.ofNat 64 j + 1#64, ()) _ ?_
          ⟨outXs1, j + 1, hc, hj1Eq, by simp [outXs1, houtL], hAux', hm1⟩
        dsimp only
        have hj1To : (BitVec.ofNat 64 j + 1#64).toNat = j + 1 := by
          rw [hj1Eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hnl64)]
        rw [hjTo, hj1To]; omega
      · intro J3 hJ3
        r2b_lets
        rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun hne => ?_, fun heq => ?_⟩
        · simp only [decide_eq_true_eq] at hne
          rw [wp_jump]; dsimp only [vals, Arg.val_imm]
          exact hJ3 (0#64, ()) _ ⟨rfl, hAux1 0#64 (by
            simpa only [show (16 : BitVec 64) = 16#64 from rfl,
              show (8 : BitVec 64) = 8#64 from rfl] using by
              have : iObj.limbs[j] + cBV ≠ 0#64 := hne
              simp [sumBV, this])⟩
        · simp only [decide_eq_false_iff_not, Classical.not_not] at heq
          rw [wp_jump]; dsimp only [vals, Arg.val_var]
          exact hJ3 (cBV, ()) _ ⟨rfl, hAux1 cBV (by
            have : iObj.limbs[j] + cBV = 0#64 := heq
            simp [sumBV, this])⟩
    · simp only [BitVec.ult, decide_eq_false_iff_not, hjTo, hnlTo] at hc
      have hjEnd : j = iObj.arrSize := by omega
      subst hjEnd
      dsimp only at hAux
      rw [hxs, List.take_take, Nat.min_self, ← hxs] at hAux
      have hsucc := (mpzLimbsSucc_eq_aux xs).1
      have htakeOut : (mpzLimbsSuccAux 1#64 xs).1 = outXs.take iObj.arrSize := by
        rw [hAux]
      dsimp only [posOp1MpzCarryLoopExpr]
      refine wp_join_group (P := fun _ mE => ∃ outXsF, outXsF = mpzLimbsSucc xs ∧
        (array64 (out + 16#64) outXsF ⋆ (array64 (iObj.addr + 16#64) iObj.limbs ⋆
          (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
            cell64 (out + 8#64)
              (BitVec.ofNat 64 (mpzLimbsSucc xs).length |||
                (BitVec.ofNat 64 (mpzLimbsSucc xs).length <<< 32)) ⋆
            cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
            lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R))) mE) ?_ ?_
      · intro _ ⟨⟩ mE ⟨outXsF, hEqF, hmE⟩
        r2b_ret
        exact hpost outXsF mE hEqF hmE
      · intro Jexit hJexit
        r2b_lets
        rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun hAO1 => ?_, fun hAO0 => ?_⟩
        · have hAll : xs.all (· == 0xffffffffffffffff#64) = true := by
            by_cases h : xs.all (· == 0xffffffffffffffff#64) = true
            · exact h
            · simp [h] at hAO1
          simp only [hAll, ↓reduceIte] at hnewLenEq hsucc
          have hOutLast : iObj.arrSize < outXs.length := by rw [houtL, hnewLenEq]; omega
          obtain ⟨hokL, hmStoreL⟩ :=
            r2b_c0_store_array64_add16_mul8 (a := out) (i := BitVec.ofNat 64 iObj.arrSize)
              1#64 hmL (by rw [hnlTo]; exact hOutLast)
          r2b_lets
          rw [wp_store]; dsimp only [Arg.val_var, Arg.val_imm]
          refine ⟨by simpa only [show (16 : BitVec 64) = 16#64 from rfl,
            show (8 : BitVec 64) = 8#64 from rfl, hnlTo] using hokL, ?_⟩
          rw [wp_jump]; dsimp only [vals]
          refine hJexit () _ ⟨outXs.set iObj.arrSize 1#64, ?_, ?_⟩
          · rw [list_set_last_of_len outXs (by rw [houtL, hnewLenEq]) 1#64, ← htakeOut, hsucc]
          · simpa only [hnlTo, show (16 : BitVec 64) = 16#64 from rfl,
              show (8 : BitVec 64) = 8#64 from rfl,
              show (1 : BitVec 64) = 1#64 from rfl] using hmStoreL
        · have hAll : xs.all (· == 0xffffffffffffffff#64) = false := by
            by_cases h : xs.all (· == 0xffffffffffffffff#64) = true
            · simp [h] at hAO0
            · exact Bool.eq_false_iff.mpr h
          simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hnewLenEq hsucc
          rw [wp_jump]; dsimp only [vals]
          refine hJexit () mL ⟨outXs, ?_, hmL⟩
          have hOutTake : outXs.take iObj.arrSize = outXs :=
            List.take_of_length_le (by rw [houtL, hnewLenEq]; exact Nat.le_refl _)
          rw [← hOutTake, ← htakeOut, hsucc, List.append_nil]

private theorem posOp1_mpz_wp {Γ : Env}
    (hr2b_alloc_mpz : Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec)
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hmpz : ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
      mpzAllocPost rt st sObj objs R (mpzLimbsSucc (iObj.limbs.take iObj.arrSize)) m Q X) :
    wp Γ Q X (posOp1MpzExpr rt idxV) m := by
  rcases hmpz with ⟨iObj, hiMem, hiAddr, hiCanon, halloc⟩
  subst hiAddr
  obtain ⟨k, hkLen, hobjk⟩ := List.getElem_of_mem hiMem
  have hfocus : lcnfHeap objs = lcnfObjMem iObj ⋆ lcnfHeap (objs.eraseIdx k) := by
    rw [lcnfHeap_focus objs hkLen, hobjk, ← lcnfHeap_eraseIdx objs]
  have hiTag := hiCanon.2.2.2.2.2.1
  have hmI : (cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
      (array64 (iObj.addr + 16#64) iObj.limbs ⋆ cell64 iObj.addr iObj.header ⋆
      lcnfHeap (objs.eraseIdx k) ⋆ rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ R)) m := by
    rw [hfocus, r2b_lcnfObjMem_mpz_eq hiTag] at hm
    exact sep_cast hm (by ac_rfl)
  have hmArr : (array64 (iObj.addr + 16#64) iObj.limbs ⋆
      (cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆ cell64 iObj.addr iObj.header ⋆
      lcnfHeap (objs.eraseIdx k) ⋆ rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ R)) m :=
    sep_cast hmI (by ac_rfl)
  let xs := iObj.limbs.take iObj.arrSize
  let newLimbs := mpzLimbsSucc xs
  have hnlMax := hiCanon.2.2.2.2.2.2.2.2
  have hnlLeCap := hiCanon.2.2.2.2.2.2.2.1
  have hcapLen := hiCanon.2.2.2.2.2.2.1
  have hxsLen : xs.length = iObj.arrSize := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have hnewLenEq : newLimbs.length =
      if xs.all (· == 0xffffffffffffffff#64) then iObj.arrSize + 1 else iObj.arrSize := by
    dsimp only [newLimbs]; rw [mpzLimbsSucc_length, hxsLen]
  have hnewLt64 : newLimbs.length < 2 ^ 64 := by rw [hnewLenEq]; split <;> omega
  have hnl64 : iObj.arrSize < 2 ^ 64 := by omega
  dsimp only [posOp1MpzExpr]
  r2b_lets
  have hldMeta := loadVal_cell64 (a := iObj.addr + 8#64) hmI
  refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _ iObj.mpzMeta
    (by simpa only [Arg.val_var, Arg.val_imm, lift2,
      show (8 : BitVec 64) = 8#64 from rfl] using hldMeta) ?_
  r2b_lets
  rw [bv64_sext32_toNat]
  have hsh : iObj.mpzMeta >>> 32 = BitVec.ofNat 64 iObj.arrSize :=
    mpzCanon_meta_shift hiCanon
  rw [show (0 : BitVec 64) - 1 = 0xffffffffffffffff#64 from bv64_0_sub_1, hsh]
  refine posOp1_mpz_loop1_wp
    (kCont := fun allOnes =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64
          args := (Arg.var (BitVec.ofNat 64 iObj.arrSize), Arg.var allOnes, ()) } fun p_14 =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "r2b_alloc_mpz"
        (Arg.var rt, Arg.var p_14.fst, Arg.var p_14.fst, ()) fun p_15 =>
      posOp1MpzLoop2Expr iObj.addr (BitVec.ofNat 64 iObj.arrSize) p_15.fst allOnes)
    hiCanon rfl hmArr ?_
  r2b_lets
  have haddEq :
      BitVec.ofNat 64 iObj.arrSize +
          (if xs.all (· == 0xffffffffffffffff#64) then 1#64 else 0#64) =
        BitVec.ofNat 64 newLimbs.length := by
    rw [hnewLenEq]; split
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt hnl64, Nat.mod_eq_of_lt (by omega : iObj.arrSize + 1 < 2 ^ 64)]
    · simp
  have hnewTo : (BitVec.ofNat 64 newLimbs.length).toNat = newLimbs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewLt64]
  rw [haddEq]
  dsimp only [mpzAllocPost] at halloc
  by_cases hbig : 33554429 < newLimbs.length
  · rw [ite_eq_left hbig] at halloc
    r2b_call hr2b_alloc_mpz
    dsimp only [r2bAllocMpzSpec, vals, Tup.map, Arg.val]
    rw [hnewTo, ite_eq_right (by omega)]
    exact halloc
  · have hsmall : newLimbs.length ≤ 33554429 := Nat.not_lt.mp hbig
    rw [ite_eq_right hbig] at halloc
    rcases halloc with ⟨hneed, hkpost⟩
    r2b_call hr2b_alloc_mpz
    dsimp only [r2bAllocMpzSpec, vals, Tup.map, Arg.val]
    rw [hnewTo, ite_eq_left ⟨Nat.le_refl _, hsmall⟩]
    refine ⟨st, lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R, hneed,
      (by rw [← Std.ExtHashMap.sep_assoc (rtC0Inv rt st),
        ← Std.ExtHashMap.sep_assoc (rtC0Inv rt st)]; exact hm),
      fun out st1 m1 hout0 hout8 hpr1 hrem1 _ hm1 => ?_⟩
    rw [Std.ExtHashMap.sep_comm
        ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _)
        (region (out + 16#64) (8 * newLimbs.length)),
      Std.ExtHashMap.sep_assoc (region (out + 16#64) (8 * newLimbs.length))] at hm1
    obtain ⟨outXs0, houtXs0Len, hmOutArr⟩ :=
      region_to_array64_sep (a := out + 16#64) (n := newLimbs.length) (by omega) hm1
    have hmLoop2 : (array64 (out + 16#64) outXs0 ⋆ (array64 (iObj.addr + 16#64) iObj.limbs ⋆
        (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
          cell64 (out + 8#64)
            (BitVec.ofNat 64 newLimbs.length ||| (BitVec.ofNat 64 newLimbs.length <<< 32)) ⋆
          cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆
          lcnfHeap (objs.eraseIdx k) ⋆ lcnfObjMem sObj ⋆ R))) m1 := by
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) hmOutArr
      rw [hfocus, r2b_lcnfObjMem_mpz_eq hiTag,
        Std.ExtHashMap.sep_comm
          (cell64 iObj.addr iObj.header ⋆ cell64 (iObj.addr + 8#64) iObj.mpzMeta)
          (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_assoc (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_comm_l (lcnfObjMem sObj) (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_assoc (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_comm_l _ (array64 (iObj.addr + 16#64) iObj.limbs)] at hm'
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m'' hm'' => ?_) hm'
      rw [← Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _),
        Std.ExtHashMap.sep_comm (lcnfObjMem sObj),
        ← Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _),
        ← Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _),
        ← Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _)
          (cell64 iObj.addr iObj.header) (cell64 (iObj.addr + 8#64) iObj.mpzMeta)] at hm''
      exact hm''
    refine posOp1_mpz_loop2_wp hiCanon rfl hsmall houtXs0Len hmLoop2 fun outXs m2 houtEq hm2 => ?_
    have hcanonOut : MpzCanon (mkMpzObj out 1#32 newLimbs) :=
      mkMpzObj_canon hout0 hout8 hsmall
    have hmemOut : (rtC0Inv rt st1 ⋆ lcnfObjMem (mkMpzObj out 1#32 newLimbs) ⋆
        lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m2 := by
      rw [houtEq, ← Std.ExtHashMap.sep_assoc (array64 (iObj.addr + 16#64) iObj.limbs),
        ← Std.ExtHashMap.sep_assoc (array64 (out + 16#64) newLimbs)] at hm2
      refine Std.ExtHashMap.sep_mono (fun m' hm' => ?_) (fun _ h => h) hm2
      rw [← Std.ExtHashMap.sep_assoc (array64 (iObj.addr + 16#64) iObj.limbs),
        ← Std.ExtHashMap.sep_assoc (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_comm (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_assoc
          (((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _) ⋆
            cell64 iObj.addr iObj.header)
          (cell64 (iObj.addr + 8#64) iObj.mpzMeta) (array64 (iObj.addr + 16#64) iObj.limbs),
        Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _)
          (cell64 iObj.addr iObj.header)
          (cell64 (iObj.addr + 8#64) iObj.mpzMeta ⋆ array64 (iObj.addr + 16#64) iObj.limbs),
        ← Std.ExtHashMap.sep_assoc (cell64 iObj.addr iObj.header)
          (cell64 (iObj.addr + 8#64) iObj.mpzMeta) (array64 (iObj.addr + 16#64) iObj.limbs),
        ← r2b_lcnfObjMem_mpz_eq hiTag,
        Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _)
          (lcnfObjMem iObj) (lcnfHeap (objs.eraseIdx k)),
        ← hfocus,
        Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _)
          (lcnfHeap objs) (lcnfObjMem sObj),
        Std.ExtHashMap.sep_comm (lcnfHeap objs) (lcnfObjMem sObj),
        ← Std.ExtHashMap.sep_assoc
          ((rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord) ⋆ cell64 (out + 8#64) _)
          (lcnfObjMem sObj) (lcnfHeap objs),
        ← Std.ExtHashMap.sep_assoc (array64 (out + 16#64) newLimbs),
        ← Std.ExtHashMap.sep_assoc (array64 (out + 16#64) newLimbs),
        Std.ExtHashMap.sep_comm (array64 (out + 16#64) newLimbs),
        Std.ExtHashMap.sep_assoc (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord)
          (cell64 (out + 8#64) _) (array64 (out + 16#64) newLimbs),
        Std.ExtHashMap.sep_assoc (rtC0Inv rt st1) (cell64 out mpzHeaderWord),
        ← Std.ExtHashMap.sep_assoc (cell64 out mpzHeaderWord) (cell64 (out + 8#64) _)
          (array64 (out + 16#64) newLimbs),
        ← mkMpzObj_header_eq (r := out) (limbs := newLimbs),
        ← mkMpzObj_mpzMeta (r := out) (rc := 1#32) (limbs := newLimbs)] at hm'
      rw [r2b_lcnfObjMem_mpz_eq (o := mkMpzObj out 1#32 newLimbs) rfl]
      exact hm'
    exact hkpost out st1 m2 hout0 hout8 hpr1 hrem1 hcanonOut hmemOut

private theorem lcnf_string_pos_op1_wp {Γ : Env}
    (hr2b_alloc_mpz : Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec)
    (hr2b_utf8_decode_step : Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec)
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV endV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hPost :
      if (idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64 then
        if (idxV &&& 1#64) = 0#64 then
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
            mpzAllocPost rt st sObj objs R (mpzLimbsSucc (iObj.limbs.take iObj.arrSize)) m Q X
        else
          mpzAllocPost rt st sObj objs R [0x8000000000000000#64] m Q X
      else
        ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
          Q (strPosOpVal 1#64 (strPayload sObj) idxV endV, ()) m') :
    wp Γ Q X (posOp1Expr rt sObj.addr (BitVec.ofNat 64 (strPayload sObj).length) idxV) m := by
  let bs := strPayload sObj
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hszTo : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      ← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      Std.ExtHashMap.sep_comm (lcnfObjMem sObj) (rtC0Inv rt st)]
    exact hm
  dsimp only [posOp1Expr]
  r2b_lets
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [decide_eq_true_eq, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha0 : (idxV &&& 1#64) = 0#64 := hc
    rw [ite_eq_left (Or.inl ha0), ite_eq_left ha0] at hPost
    exact posOp1_mpz_wp hr2b_alloc_mpz hm hPost
  · simp only [decide_eq_false_iff_not, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha1 : (idxV &&& 1#64) ≠ 0#64 := hc
    r2b_lets
    r2b_sext
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      r2b_lets
      rw [wp_jnz]; dsimp only [Arg.val_var]
      refine ⟨fun hmax => ?_, fun hnotmax => ?_⟩
      · have hidxMax : idxV = 0xffffffffffffffff#64 :=
          bv64_eq_max_of_odd_shr1 ha1 (by simpa using hmax)
        rw [ite_eq_left (Or.inr hidxMax), ite_eq_right ha1] at hPost
        dsimp only [mpzAllocPost] at hPost
        rw [ite_eq_right (by decide)] at hPost
        rcases hPost with ⟨hneed, hkpost⟩
        r2b_call hr2b_alloc_mpz
        dsimp only [r2bAllocMpzSpec, vals, Tup.map, Arg.val]
        rw [ite_eq_left (by decide)]
        refine ⟨st, lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R, hneed,
          sep_cast hm (by ac_rfl),
          fun out st1 m1 hout0 hout8 hpr1 hrem1 _ hm1 => ?_⟩
        rw [show (1 : BitVec 64).toNat = 1 from rfl] at hm1
        have hmReg : (region (out + 16#64) (8 * 1) ⋆
            (rtC0Inv rt st1 ⋆ cell64 out mpzHeaderWord ⋆
              cell64 (out + 8#64) (1#64 ||| (1#64 <<< 32)) ⋆
              lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R)) m1 :=
          sep_cast hm1 (by ac_rfl)
        obtain ⟨xs0, hxs0Len, hmArr0⟩ :=
          region_to_array64_sep (a := out + 16#64) (n := 1) (by decide) hmReg
        obtain ⟨hok, hmStore⟩ := r2b_c0_store_array64_add16_mul8 0x8000000000000000#64
          (i := 0#64) hmArr0 (by rw [hxs0Len]; decide)
        r2b_lets
        rw [wp_store]; dsimp only [Arg.val_var, Arg.val_imm]
        refine ⟨by simpa using hok, ?_⟩
        r2b_ret
        have hxsEq : xs0.set 0 0x8000000000000000#64 = [0x8000000000000000#64] := by
          cases xs0 with
          | nil => simp at hxs0Len
          | cons _ tl =>
            cases tl with
            | nil => simp
            | cons _ _ => simp at hxs0Len
        have hcanonOut : MpzCanon (mkMpzObj out 1#32 [0x8000000000000000#64]) :=
          mkMpzObj_canon hout0 hout8 (by decide)
        have hmOut : (rtC0Inv rt st1 ⋆ lcnfObjMem (mkMpzObj out 1#32 [0x8000000000000000#64]) ⋆
            lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R)
            (storeMem m1 i64 (out + 16#64) 0x8000000000000000#64) := by
          have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
          have haddr : out + 16#64 + 8#64 * 0#64 = out + 16#64 := by
            rw [BitVec.mul_zero, BitVec.add_zero]
          have hmeta : (mkMpzObj out 1#32 [0x8000000000000000#64]).mpzMeta =
              (1#64 ||| (1#64 <<< 32)) := rfl
          rw [hzero, haddr] at hmStore
          rw [r2b_lcnfObjMem_mpz_eq rfl, mkMpzObj_header_eq, hmeta, ← hxsEq]
          exact sep_cast hmStore (by ac_rfl)
        exact hkpost out st1 _ hout0 hout8 hpr1 hrem1 hcanonOut hmOut
      · have hnotMax : idxV ≠ 0xffffffffffffffff#64 := by
          intro heq
          simp only [decide_eq_false_iff_not] at hnotmax
          apply hnotmax
          rw [heq]; decide
        rw [ite_eq_right (fun h => h.elim ha1 hnotMax)] at hPost
        r2b_ret
        have hlt263 := bv64_shr1_succ_lt_of_ne_max ha1 hnotMax
        have hbox :
            ((((idxV >>> 1) + 1#64) <<< BitVec.signExtend 64 1#32) ||| 1#64) =
              ((BitVec.ofNat 64 ((idxV >>> 1).toNat + 1)) <<< 1) ||| 1#64 := by
          rw [BitVec.shiftLeft_eq', bv64_sext1_toNat]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (idxV >>> 1).toNat + 1 < 2 ^ 64)]
        have hsp := hPost m (sep_cast hm (by ac_rfl))
        rw [strPosOpVal_op1, ite_eq_right ha1, ite_eq_right (Nat.not_lt_of_le hc)] at hsp
        rw [show (BitVec.signExtend 64 1#32) = 1#64 from rfl,
          show (1 : BitVec 64) = 1#64 from rfl] at *
        rwa [← hbox] at hsp
    · rw [BitVec.ule, decide_eq_false_iff_not] at hc
      have hszTo' : (BitVec.ofNat 64 (strPayload sObj).length).toNat = (strPayload sObj).length :=
        hszTo
      rw [hszTo'] at hc
      have hlt : (idxV >>> 1).toNat < bs.length := Nat.lt_of_not_le hc
      have hnotMax : idxV ≠ 0xffffffffffffffff#64 := by
        intro heq
        have hlt' : (idxV >>> 1).toNat < bs.length := hlt
        rw [heq] at hlt'
        have h1 : (0xffffffffffffffff#64 >>> 1).toNat = 2 ^ 63 - 1 := by decide
        have h2 : bs.length < 2 ^ 63 - 1 := Nat.lt_trans hszLt (by decide)
        rw [h1] at hlt'
        exact Nat.not_lt.mpr (Nat.le_of_lt hlt') h2
      rw [ite_eq_right (fun h => h.elim ha1 hnotMax)] at hPost
      obtain ⟨Rest, hmExp, _⟩ := strObj_expose_bytes hcanon hmS
      r2b_call hr2b_utf8_decode_step
      dsimp only [r2bUtf8DecodeStepSpec, vals, Tup.map, Arg.val]
      refine ⟨bs, Rest, hszTo.symm, hmExp, ?_⟩
      r2b_ret
      have hst := (utf8DecodeStepAt_pos hlt).2
      have hstLt : utf8DecodeStepAt bs (idxV >>> 1).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hst) hsz64
      have hsumLt : (idxV >>> 1).toNat + utf8DecodeStepAt bs (idxV >>> 1).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hst hsz64
      have hbox :
          ((((idxV >>> 1) + BitVec.ofNat 64 (utf8DecodeStepAt bs (idxV >>> 1).toNat)) <<<
              BitVec.signExtend 64 1#32) ||| 1#64) =
            ((BitVec.ofNat 64 ((idxV >>> 1).toNat +
              utf8DecodeStepAt bs (idxV >>> 1).toNat)) <<< 1) ||| 1#64 := by
        rw [BitVec.shiftLeft_eq', bv64_sext1_toNat]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstLt, Nat.mod_eq_of_lt hsumLt]
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rw [strPosOpVal_op1, ite_eq_right ha1, ite_eq_left hlt] at hsp
      rw [show (BitVec.signExtend 64 1#32) = 1#64 from rfl,
        show (1 : BitVec 64) = 1#64 from rfl] at *
      rwa [← hbox] at hsp

private theorem lcnf_string_pos_op2_wp {Γ : Env}
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV endV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (strPosOpVal 2#64 (strPayload sObj) idxV endV, ()) m') :
    wp Γ Q X (posOp2Expr (BitVec.ofNat 64 (strPayload sObj).length) idxV) m := by
  let bs := strPayload sObj
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  dsimp only [posOp2Expr]
  r2b_lets
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [decide_eq_true_eq, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha0 : (idxV &&& 1#64) = 0#64 := hc
    r2b_ret
    have hsp := hPost m (sep_cast hm (by ac_rfl))
    rwa [strPosOpVal_op2, ite_eq_left ha0] at hsp
  · simp only [decide_eq_false_iff_not, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha1 : (idxV &&& 1#64) ≠ 0#64 := hc
    r2b_lets
    r2b_sext
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      r2b_ret
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rwa [strPosOpVal_op2, ite_eq_right ha1, ite_eq_right (Nat.not_lt_of_le hc)] at hsp
    · simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      have hlt : (idxV >>> 1).toNat < bs.length := Nat.lt_of_not_le hc
      r2b_ret
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rwa [strPosOpVal_op2, ite_eq_right ha1, ite_eq_left hlt] at hsp

private theorem posOp3_clamp_wp {Γ : Env}
    {v : BitVec 64} {sz : Nat} (hsz64 : sz < 2 ^ 64) {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Val i64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (strPosClamp v sz))) m) :
    wp Γ Q X (posOp3ClampExpr v (BitVec.ofNat 64 sz) k) m := by
  let c := strPosClamp v sz
  have hcLe : c ≤ sz := by
    dsimp only [c, strPosClamp]
    split <;> first | exact Nat.min_le_right _ _ | exact Nat.le_refl _
  have hc64 : c < 2 ^ 64 := Nat.lt_of_le_of_lt hcLe hsz64
  dsimp only [posOp3ClampExpr]
  refine wp_join_group
    (P := fun (xs : Tup Val [i64]) m1 => match xs with
      | (bv, PUnit.unit) => m1 = m ∧ bv = BitVec.ofNat 64 c) ?_ ?_
  · intro _ ⟨bv, ⟨⟩⟩ m1 ⟨hm1Eq, hbv⟩
    subst hbv; cases hm1Eq
    exact hk
  · intro J_out hJ_out
    r2b_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [decide_eq_true_eq, show (1 : BitVec 64) = 1#64 from rfl,
        show (0 : BitVec 64) = 0#64 from rfl] at hc
      have ha1 : (v &&& 1#64) ≠ 0#64 := hc
      r2b_lets
      r2b_sext
      refine wp_unroll_group fun Js_1 hJs_1 => ?_
      r2b_lets
      rw [wp_jnz]; dsimp only [Arg.val_var]
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsz64] at hc
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        apply hJs_1
        r2b_lets
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        have hcEq : BitVec.ofNat 64 sz = BitVec.ofNat 64 c := by
          dsimp only [c, strPosClamp]
          rw [ite_eq_left ha1, Nat.min_eq_right (Nat.le_of_lt hc)]
        rw [hcEq]
        exact hJ_out (BitVec.ofNat 64 c, ()) m ⟨rfl, rfl⟩
      · simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsz64] at hc
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        apply hJs_1
        r2b_lets
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        have hle : (v >>> 1).toNat ≤ sz := Nat.not_lt.mp hc
        have hcEq : (v >>> 1) = BitVec.ofNat 64 c := by
          dsimp only [c, strPosClamp]
          rw [ite_eq_left ha1, Nat.min_eq_left hle]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hsz64)]
        rw [hcEq]
        exact hJ_out (BitVec.ofNat 64 c, ()) m ⟨rfl, rfl⟩
    · simp only [decide_eq_false_iff_not, Classical.not_not,
        show (1 : BitVec 64) = 1#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl] at hc
      rw [wp_jump]; dsimp only [vals, Arg.val_var]
      have hnot : (v &&& 1#64) = 0#64 := hc
      have hcEq : BitVec.ofNat 64 sz = BitVec.ofNat 64 c := by
        dsimp only [c, strPosClamp]; rw [ite_eq_right (by simp [hnot])]
      rw [hcEq]
      exact hJ_out (BitVec.ofNat 64 c, ()) m ⟨rfl, rfl⟩

private theorem posOp3_count_loop_wp {Γ : Env}
    (hr2b_utf8_decode_step : Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec)
    {sObj : LcnfObj} {b e : Nat} {Rest : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hcanon : StrCanon sObj) (hbe : b < e) (heLe : e ≤ (strPayload sObj).length)
    (hmSubE : (bytes (sObj.addr + 32#64) ((strPayload sObj).take e) ⋆ Rest) m)
    (hk : utf8CountFrom ((strPayload sObj).take e) b < 2 ^ 64 → wp Γ Q X
      (k (BitVec.ofNat 64 (utf8CountFrom ((strPayload sObj).take e) b), BitVec.ofNat 64 e, ()))
      m) :
    wp Γ Q X
      (posOp3CountLoopExpr sObj.addr (BitVec.ofNat 64 b) (BitVec.ofNat 64 e) k) m := by
  let bs := strPayload sObj
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have he64 : e < 2 ^ 64 := Nat.lt_of_le_of_lt heLe hsz64
  have heTo : (BitVec.ofNat 64 e).toNat = e := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he64]
  have htakeLen : (bs.take e).length = e := by rw [List.length_take, Nat.min_eq_left heLe]
  dsimp only [posOp3CountLoopExpr]
  refine FC.Ext.wp_loop_inv
    (fun (xs : Tup Val [i64, i64]) mL =>
      mL = m ∧ ∃ posN : Nat, b ≤ posN ∧ posN ≤ e ∧
        xs.2.1 = BitVec.ofNat 64 posN ∧
        xs.1.toNat + utf8CountFrom (bs.take e) posN = utf8CountFrom (bs.take e) b ∧
        xs.1.toNat + (e - posN) ≤ e)
    (fun (xs : Tup Val [i64, i64]) _ => e - xs.2.1.toNat) ?_ ?_
  · intro Jlp hJlp
    change LeanQbe.T.wp _ _ _ _ _
    rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
    exact hJlp (0#64, BitVec.ofNat 64 b, ()) m
      ⟨rfl, b, Nat.le_refl _, Nat.le_of_lt hbe, rfl,
        by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add],
        by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add]
           exact Nat.sub_le _ _⟩
  · intro Jlp ⟨nlen, pos, ⟨⟩⟩ mL ⟨hmL, posN, hbp, hpe, hposEq, hcntEq, hbnd⟩ hRec
    cases hmL
    dsimp only at hposEq hcntEq hbnd
    subst hposEq
    have hpos64 : posN < 2 ^ 64 := Nat.lt_of_le_of_lt hpe he64
    have hposTo : (BitVec.ofNat 64 posN).toNat = posN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpos64]
    r2b_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hpos64, Nat.mod_eq_of_lt he64] at hc
      have hltTake : posN < (bs.take e).length := by rw [htakeLen]; exact hc
      have hstepPos := utf8DecodeStepAt_pos hltTake
      rw [htakeLen] at hstepPos
      have hnlenLt : nlen.toNat + 1 < 2 ^ 64 := by
        have : nlen.toNat + 1 ≤ e + 1 := by omega
        exact Nat.lt_of_le_of_lt this
          (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt heLe hszLt))
            strMaxCap_lt_pow64)
      have hnlen1 : (nlen + 1#64).toNat = nlen.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hnlenLt]
      r2b_call hr2b_utf8_decode_step
      dsimp only [r2bUtf8DecodeStepSpec, vals, Tup.map, Arg.val]
      refine ⟨bs.take e, Rest, by rw [htakeLen, heTo], hmSubE, ?_⟩
      r2b_lets
      rw [wp_jump]; dsimp only [vals, Arg.val_var, Arg.val_imm]
      have hposNext : posN + utf8DecodeStepAt (bs.take e) posN ≤ e := hstepPos.2
      have hposAdd : BitVec.ofNat 64 posN +
          BitVec.ofNat 64 (utf8DecodeStepAt (bs.take e) posN) =
          BitVec.ofNat 64 (posN + utf8DecodeStepAt (bs.take e) posN) :=
        (BitVec.ofNat_add _ _).symm
      have hposNextTo :
          (BitVec.ofNat 64 (posN + utf8DecodeStepAt (bs.take e) posN)).toNat =
            posN + utf8DecodeStepAt (bs.take e) posN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposNext he64)]
      have hstepCnt := utf8CountFrom_step hltTake
      apply hRec
      · dsimp only; rw [hposTo, hposAdd, hposNextTo]
        have := hstepPos.1; omega
      · refine ⟨rfl, posN + utf8DecodeStepAt (bs.take e) posN,
          Nat.le_trans hbp (Nat.le_add_right _ _), hposNext,
          by rw [hposTo]; exact hposAdd, ?_, ?_⟩
        · dsimp only; rw [hstepCnt] at hcntEq
          rw [show (1 : BitVec 64) = 1#64 from rfl, hnlen1]; omega
        · dsimp only; rw [show (1 : BitVec 64) = 1#64 from rfl, hnlen1]
          have := hstepPos.1; omega
    · simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hpos64, Nat.mod_eq_of_lt he64] at hc
      have hposE : posN = e := Nat.le_antisymm hpe (Nat.not_lt.mp hc)
      rw [hposE] at hcntEq
      have hcnt0 : utf8CountFrom (bs.take e) e = 0 := by
        apply utf8CountFrom_end; rw [htakeLen]; exact Nat.lt_irrefl _
      rw [hcnt0, Nat.add_zero] at hcntEq
      have hcntLt : utf8CountFrom (bs.take e) b < 2 ^ 64 := hcntEq ▸ nlen.isLt
      have hnlenBv : nlen = BitVec.ofNat 64 (utf8CountFrom (bs.take e) b) := by
        rw [← hcntEq]; bv_omega
      subst hnlenBv
      rw [hposE]
      exact hk hcntLt

private theorem posOp3_empty_wp {Γ : Env}
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hav : st.hasFree (strAllocBytes 1) ∨ strAllocBytes 1 ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hpostK : ∀ r st' m',
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      StrCanon (mkStrObj r 1#32 1 [] 0) →
      (rtC0Inv rt st' ⋆ lcnfObjMem (mkStrObj r 1#32 1 [] 0) ⋆
        lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
        (Arg.var rt, Arg.imm 1, Arg.imm 0, Arg.imm 0, ()) fun p =>
      Expr.ret (Arg.var p.fst, ())) m := by
  r2b_call hr2b_str_alloc_cap
  dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
  rw [show (0 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    ite_eq_left str_empty_valid]
  refine ⟨st, lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R, hav, sep_cast hm (by ac_rfl),
    fun r st1 m1 hr0 hr8 hpr1 hrem1 _ hm1 => ?_⟩
  r2b_ret
  let rObj := mkStrObj r 1#32 1 [] 0
  have hcanR : StrCanon rObj :=
    mkStrObj_canon hr0 hr8 rc1_nonneg (Nat.le_refl _) str_one_le_max (Nat.two_pow_pos 64)
  have hmR : (rtC0Inv rt st1 ⋆ lcnfObjMem rObj ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m1 := by
    have hparts : (cell64 r strHeaderWord ⋆
        cell64 (r + 8#64) (BitVec.ofNat 64 (([] : List UInt8).length + 1)) ⋆
        cell64 (r + 16#64) (BitVec.ofNat 64 1) ⋆
        cell64 (r + 24#64) (BitVec.ofNat 64 0) ⋆
        bytes (r + 32#64) [] ⋆
        bytes (r + 32#64 + BitVec.ofNat 64 ([] : List UInt8).length) [(0 : UInt8)] ⋆
        region (r + 32#64 + BitVec.ofNat 64 ([] : List UInt8).length + 1#64)
          (strAllocBytes 1 - (32 + ([] : List UInt8).length + 1)) ⋆
        (rtC0Inv rt st1 ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R)) m1 := by
      simp only [List.length_nil, Nat.zero_add,
        show (0 : BitVec 64) = 0#64 from rfl, show (1 : BitVec 64) = 1#64 from rfl,
        show r + 32#64 + 0#64 = r + 32#64 from by simp,
        bytes_nil_eq, region_zero] at hm1 ⊢
      exact sep_cast hm1 (by ac_rfl)
    exact sep_cast (mkStrObj_mem_of_parts str_one_le_max (Nat.le_refl _) hparts) (by ac_rfl)
  exact hpostK r st1 m1 hr0 hr8 hpr1 hrem1 hcanR hmR

private theorem posOp3_alloc_copy_wp {Γ : Env}
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {b e : Nat} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj) (hbe : b < e) (heLe : e ≤ (strPayload sObj).length)
    (hcntLt : utf8CountFrom ((strPayload sObj).take e) b < 2 ^ 64)
    (hav : st.hasFree (strAllocBytes ((((strPayload sObj).take e).drop b).length + 1)) ∨
      strAllocBytes ((((strPayload sObj).take e).drop b).length + 1) ≤ st.rem)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hpostK : ∀ r st' m',
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      StrCanon (mkStrObj r 1#32 (((strPayload sObj).take e).drop b).length.succ
        (((strPayload sObj).take e).drop b) (utf8CountFrom ((strPayload sObj).take e) b)) →
      (rtC0Inv rt st' ⋆
        lcnfObjMem (mkStrObj r 1#32 (((strPayload sObj).take e).drop b).length.succ
          (((strPayload sObj).take e).drop b) (utf8CountFrom ((strPayload sObj).take e) b)) ⋆
        lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (r, ()) m') :
    let bs := strPayload sObj
    let newSz := e - b
    let nlen := BitVec.ofNat 64 (utf8CountFrom (bs.take e) b)
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (BitVec.ofNat 64 newSz), Arg.imm 1, ()) }
        fun p_13 =>
      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "r2b_str_alloc_cap"
        (Arg.var rt, Arg.var p_13.fst, Arg.var (BitVec.ofNat 64 newSz), Arg.var nlen, ())
        fun p_14 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p_14.fst, Arg.imm 32, ()) } fun p_15 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var sObj.addr, Arg.imm 32, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.var (BitVec.ofNat 64 b), ()) } fun p =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "r2_mem_copy_bytes"
        (Arg.var p_15.fst, Arg.var p.fst, Arg.var (BitVec.ofNat 64 newSz), ()) fun _ =>
      Expr.ret (Arg.var p_14.fst, ())) m := by
  intro bs newSz nlen
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hbLe : b ≤ bs.length := Nat.le_trans (Nat.le_of_lt hbe) heLe
  have hnewLt : newSz < strMaxCap :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt heLe hszLt)
  have hnew64 : newSz < 2 ^ 64 := Nat.lt_trans hnewLt strMaxCap_lt_pow64
  have hnew1LeMax : newSz + 1 ≤ strMaxCap := Nat.succ_le_of_lt hnewLt
  have hnew164 : newSz + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hnew1LeMax strMaxCap_lt_pow64
  have hnewTo : (BitVec.ofNat 64 newSz).toNat = newSz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew64]
  have hnew1To : (BitVec.ofNat 64 newSz + 1#64).toNat = newSz + 1 := by
    rw [bv_ofNat_add1_mod64 newSz hnew64, BitVec.toNat_ofNat, Nat.mod_mod,
      Nat.mod_eq_of_lt hnew164]
  let sub := (bs.take e).drop b
  have hsubLen : sub.length = newSz := by
    simp [sub, bs, List.length_drop, List.length_take, Nat.min_eq_left heLe, newSz]
  r2b_call hr2b_str_alloc_cap
  dsimp only [r2bStrAllocCapSpec, vals, Tup.map, Arg.val]
  have hvalid : newSz < strMaxCap ∧ newSz < newSz + 1 ∧ newSz + 1 ≤ strMaxCap :=
    ⟨hnewLt, Nat.lt_succ_self _, hnew1LeMax⟩
  rw [show (1 : BitVec 64) = 1#64 from rfl, hnewTo, hnew1To, ite_eq_left hvalid]
  have hav' : st.hasFree (strAllocBytes (newSz + 1)) ∨ strAllocBytes (newSz + 1) ≤ st.rem := by
    rw [show ((bs.take e).drop b).length = newSz from hsubLen] at hav
    exact hav
  refine ⟨st, lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R, hav', sep_cast hm (by ac_rfl),
    fun dst st1 m1 hdst0 hdst8 hpr1 hrem1 _ hm1 => ?_⟩
  rw [bv_ofNat_add1_mod64 newSz hnew64, Nat.mod_eq_of_lt hnew164] at hm1
  have hmS1 : (lcnfObjMem sObj ⋆
      (region (dst + 32#64) newSz ⋆ rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
        cell64 (dst + 8#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
        cell64 (dst + 16#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
        cell64 (dst + 24#64) nlen ⋆
        bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
        region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
          (strAllocBytes (newSz + 1) - (32 + newSz + 1)) ⋆
        lcnfHeap objs ⋆ R)) m1 := sep_cast hm1 (by ac_rfl)
  rw [strObj_eq_bytes_rest hcanon] at hmS1
  have hspSub : bs = bs.take b ++ sub ++ bs.drop e := by
    dsimp only [sub]
    have h1 : (bs.take e).take b = bs.take b := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hbe)]
    conv => lhs; rw [← List.take_append_drop e bs, ← List.take_append_drop b (bs.take e), h1]
  have htakeB : (bs.take b).length = b := by rw [List.length_take, Nat.min_eq_left hbLe]
  have hspSum : (bs.take b).length + (sub ++ bs.drop e).length ≤ 2 ^ 64 := by
    rw [← List.length_append, ← List.append_assoc, ← hspSub]; exact Nat.le_of_lt hsz64
  have hsubDropSum : sub.length + (bs.drop e).length ≤ 2 ^ 64 := by
    have hle := Nat.le_add_left (sub ++ bs.drop e).length (bs.take b).length
    rw [← List.length_append, ← List.append_assoc, ← hspSub] at hle
    rw [List.length_append] at hle
    exact Nat.le_trans hle (Nat.le_of_lt hsz64)
  have happ1 := bytes_append (sObj.addr + 32#64) (bs.take b) (sub ++ bs.drop e) hspSum
  have happ2 := bytes_append (sObj.addr + 32#64 + BitVec.ofNat 64 b) sub (bs.drop e) hsubDropSum
  let restOuter :=
    bytes (sObj.addr + 32#64) (bs.take b) ⋆
      bytes (sObj.addr + 32#64 + BitVec.ofNat 64 b + BitVec.ofNat 64 newSz) (bs.drop e) ⋆
      strRest sObj ⋆ rtC0Inv rt st1 ⋆ cell64 dst strHeaderWord ⋆
      cell64 (dst + 8#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
      cell64 (dst + 16#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
      cell64 (dst + 24#64) nlen ⋆
      bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
      region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
        (strAllocBytes (newSz + 1) - (32 + newSz + 1)) ⋆
      lcnfHeap objs ⋆ R
  have hmSplit : (bytes (sObj.addr + 32#64 + BitVec.ofNat 64 b) sub ⋆
      region (dst + 32#64) newSz ⋆ restOuter) m1 := by
    dsimp only [bs] at hmS1 hspSub ⊢
    have hmA : (bytes (sObj.addr + 32#64) (bs.take b ++ (sub ++ bs.drop e)) ⋆
        (strRest sObj ⋆ region (dst + 32#64) newSz ⋆ rtC0Inv rt st1 ⋆
          cell64 dst strHeaderWord ⋆ cell64 (dst + 8#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
          cell64 (dst + 16#64) (BitVec.ofNat 64 (newSz + 1)) ⋆ cell64 (dst + 24#64) nlen ⋆
          bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
          region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
            (strAllocBytes (newSz + 1) - (32 + newSz + 1)) ⋆
          lcnfHeap objs ⋆ R)) m1 := by
      rw [← List.append_assoc, ← hspSub]; exact sep_cast hmS1 (by ac_rfl)
    rw [happ1, htakeB, happ2, hsubLen] at hmA
    dsimp only [restOuter]
    exact sep_cast hmA (by ac_rfl)
  r2b_call hr2_mem_copy_bytes
  dsimp only [r2MemCopyBytesSpec, vals, Tup.map, Arg.val]
  try simp only [show (32 : BitVec 64) = 32#64 from rfl]
  refine ⟨sub, newSz, restOuter, by rw [hnewTo]; exact hsubLen, by rw [hnewTo]; exact Nat.le_refl _,
    Nat.le_of_lt hnew64, hmSplit, fun m2 hm2 => ?_⟩
  rw [hnewTo, Nat.sub_self, region_zero] at hm2
  try simp only [emp_sep] at hm2
  try simp only [sep_emp] at hm2
  dsimp only [restOuter] at hm2
  have hmClosed : (lcnfObjMem sObj ⋆ bytes (dst + 32#64) sub ⋆ rtC0Inv rt st1 ⋆
      cell64 dst strHeaderWord ⋆ cell64 (dst + 8#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
      cell64 (dst + 16#64) (BitVec.ofNat 64 (newSz + 1)) ⋆ cell64 (dst + 24#64) nlen ⋆
      bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
      region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
        (strAllocBytes (newSz + 1) - (32 + newSz + 1)) ⋆
      lcnfHeap objs ⋆ R) m2 := by
    rw [strObj_eq_bytes_rest hcanon]
    dsimp only [bs] at hspSub ⊢
    have hmJ0 : (bytes (sObj.addr + 32#64) (bs.take b ++ (sub ++ bs.drop e)) ⋆
        (strRest sObj ⋆ bytes (dst + 32#64) sub ⋆ rtC0Inv rt st1 ⋆
          cell64 dst strHeaderWord ⋆ cell64 (dst + 8#64) (BitVec.ofNat 64 (newSz + 1)) ⋆
          cell64 (dst + 16#64) (BitVec.ofNat 64 (newSz + 1)) ⋆ cell64 (dst + 24#64) nlen ⋆
          bytes (dst + 32#64 + BitVec.ofNat 64 newSz) [(0 : UInt8)] ⋆
          region (dst + 32#64 + BitVec.ofNat 64 newSz + 1#64)
            (strAllocBytes (newSz + 1) - (32 + newSz + 1)) ⋆
          lcnfHeap objs ⋆ R)) m2 := by
      rw [happ1, htakeB, happ2, hsubLen]; exact sep_cast hm2 (by ac_rfl)
    rw [← List.append_assoc, ← hspSub] at hmJ0
    exact sep_cast hmJ0 (by ac_rfl)
  r2b_ret
  let rObj := mkStrObj dst 1#32 (sub.length + 1) sub (utf8CountFrom (bs.take e) b)
  have hsubMax : sub.length + 1 ≤ strMaxCap := by rw [hsubLen]; exact hnew1LeMax
  have hcanR : StrCanon rObj :=
    mkStrObj_canon hdst0 hdst8 rc1_nonneg (Nat.le_refl _) hsubMax hcntLt
  have hmR : (rtC0Inv rt st1 ⋆ lcnfObjMem rObj ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m2 := by
    have hparts : (cell64 dst strHeaderWord ⋆
        cell64 (dst + 8#64) (BitVec.ofNat 64 (sub.length + 1)) ⋆
        cell64 (dst + 16#64) (BitVec.ofNat 64 (sub.length + 1)) ⋆
        cell64 (dst + 24#64) (BitVec.ofNat 64 (utf8CountFrom (bs.take e) b)) ⋆
        bytes (dst + 32#64) sub ⋆
        bytes (dst + 32#64 + BitVec.ofNat 64 sub.length) [(0 : UInt8)] ⋆
        region (dst + 32#64 + BitVec.ofNat 64 sub.length + 1#64)
          (strAllocBytes (sub.length + 1) - (32 + sub.length + 1)) ⋆
        (rtC0Inv rt st1 ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R)) m2 := by
      rw [hsubLen]; exact sep_cast hmClosed (by ac_rfl)
    exact sep_cast (mkStrObj_mem_of_parts hsubMax (Nat.le_refl _) hparts) (by ac_rfl)
  exact hpostK dst st1 m2 hdst0 hdst8 hpr1 hrem1 hcanR hmR

private theorem posOp3_adjust_wp {Γ : Env}
    {sObj : LcnfObj} {idxV endV : BitVec 64} {Rest : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hcanon : StrCanon sObj)
    (hmExp : (bytes (sObj.addr + 32#64) (strPayload sObj) ⋆ Rest) m)
    (hk : wp Γ Q X
      (k (BitVec.ofNat 64 (strPosExtractRange (strPayload sObj) idxV endV).1)
        (BitVec.ofNat 64 (strPosExtractRange (strPayload sObj) idxV endV).2)) m) :
    wp Γ Q X
      (posOp3AdjustExpr sObj.addr (BitVec.ofNat 64 (strPayload sObj).length)
        (BitVec.ofNat 64 (strPosClamp idxV (strPayload sObj).length))
        (BitVec.ofNat 64 (strPosClamp endV (strPayload sObj).length)) k) m := by
  let bs := strPayload sObj
  let b0 := strPosClamp idxV bs.length
  let e0 := strPosClamp endV bs.length
  let range := strPosExtractRange bs idxV endV
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hbLe : b0 ≤ bs.length := by
    dsimp only [b0, strPosClamp]; split <;> first | exact Nat.min_le_right _ _ | exact Nat.le_refl _
  have heLe : e0 ≤ bs.length := by
    dsimp only [e0, strPosClamp]; split <;> first | exact Nat.min_le_right _ _ | exact Nat.le_refl _
  have hb64 : b0 < 2 ^ 64 := Nat.lt_of_le_of_lt hbLe hsz64
  have he64 : e0 < 2 ^ 64 := Nat.lt_of_le_of_lt heLe hsz64
  have hszTo : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  have hbTo : (BitVec.ofNat 64 b0).toNat = b0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
  have heTo : (BitVec.ofNat 64 e0).toNat = e0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he64]
  dsimp only [posOp3AdjustExpr]
  refine wp_join_group
    (P := fun (xs : Tup Val [i64, i64]) m1 =>
      m1 = m ∧ xs.1 = BitVec.ofNat 64 range.1 ∧ xs.2.1 = BitVec.ofNat 64 range.2) ?_ ?_
  · intro _ ⟨bv, ev, ⟨⟩⟩ m1 ⟨hm1Eq, hbv, hev⟩
    subst hm1Eq; subst hbv; subst hev; exact hk
  · intro Jout hJout
    r2b_lets
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · simp only [BitVec.ult, decide_eq_true_eq] at hlt
      have hbTo' : (BitVec.ofNat 64 (strPosClamp idxV (strPayload sObj).length)).toNat = b0 := hbTo
      have heTo' : (BitVec.ofNat 64 (strPosClamp endV (strPayload sObj).length)).toNat = e0 := heTo
      rw [hbTo', heTo'] at hlt
      have hlt' : b0 < e0 := hlt
      have hbLtSz : b0 < bs.length := Nat.lt_of_lt_of_le hlt' heLe
      refine wp_join_group
        (P := fun (xs1 : Tup Val [i64, i64]) m1 =>
          m1 = m ∧ xs1.1 = BitVec.ofNat 64 range.1 ∧ xs1.2.1 = BitVec.ofNat 64 range.2) ?_ ?_
      · intro _ ⟨bv1, ev1, ⟨⟩⟩ m1 ⟨hm1Eq, h1, h2⟩
        subst m1; subst h1; subst h2
        r2b_lets
        rw [wp_jump]; dsimp only [vals, Arg.val_var]
        exact hJout (BitVec.ofNat 64 range.1, BitVec.ofNat 64 range.2, ()) m ⟨rfl, rfl, rfl⟩
      · intro J1 hJ1
        have hldb := r2b_c0_load_bytes_add32 hmExp (i := BitVec.ofNat 64 b0)
          (by rw [hbTo]; exact hbLtSz) (Nat.le_of_lt hsz64)
        r2b_lets
        refine FC.C0Stepper.wp_load_of _ _ _ i8 _ _ _ _
          (by simpa only [Arg.val_var, Arg.val_imm, lift2,
            show (32 : BitVec 64) = 32#64 from rfl, hbTo'] using hldb) ?_
        r2b_lets
        rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun hcb => ?_, fun hncb => ?_⟩
        · have hbCont : isUtf8ContByte bs[b0]! = true := by
            have hbidx : (strPayload sObj)[(BitVec.ofNat 64 b0).toNat]'(
                by rw [hbTo]; exact hbLtSz) = bs[b0] := by congr 1
            have hcb' : BitVec.setWidth 64 (BitVec.ofNat 8 bs[b0].toNat) &&& 192#64 = 128#64 := by
              have h0 := of_decide_eq_true hcb
              rw [hbidx] at h0
              exact h0
            have h1 := (bv8_zext_mask_iff bs[b0] 192#64 128#64).mp hcb'
            change (bs[b0].toNat &&& 192) = 128 at h1
            simp only [isUtf8ContByte, getElem!_pos bs b0 hbLtSz, h1, decide_true]
          have hrEq : range = (bs.length, e0) := by
            dsimp only [range, strPosExtractRange, bs, b0, e0]
            rw [ite_eq_left hlt', ite_eq_left hbCont]
          rw [wp_jump]; dsimp only [vals, Arg.val_var]
          refine hJ1 (BitVec.ofNat 64 bs.length, BitVec.ofNat 64 e0, ()) m ?_
          rw [hrEq]; exact ⟨rfl, rfl, rfl⟩
        · have hbNotCont : isUtf8ContByte bs[b0]! = false := by
            have hbidx : (strPayload sObj)[(BitVec.ofNat 64 b0).toNat]'(
                by rw [hbTo]; exact hbLtSz) = bs[b0] := by congr 1
            have h1 : (bs[b0].toNat &&& 0xc0) ≠ 0x80 := fun hm => by
              have h0 := (bv8_zext_mask_iff bs[b0] 192#64 128#64).mpr hm
              change BitVec.setWidth 64 (BitVec.ofNat 8 bs[b0].toNat) &&&
                  (192 : BitVec 64) = (128 : BitVec 64) at h0
              rw [← hbidx] at h0
              exact of_decide_eq_false hncb h0
            simp only [isUtf8ContByte, getElem!_pos bs b0 hbLtSz, decide_eq_false h1]
          refine wp_join_group
            (P := fun (xs2 : Tup Val [i64]) m2 => m2 = m ∧ xs2.1 = BitVec.ofNat 64 range.2 ∧
              range.1 = b0) ?_ ?_
          · intro _ ⟨ev2, ⟨⟩⟩ m2 ⟨hm2Eq, he2, hr1⟩
            subst m2; subst he2
            r2b_lets
            rw [wp_jump]; dsimp only [vals, Arg.val_var]
            exact hJ1 (BitVec.ofNat 64 b0, BitVec.ofNat 64 range.2, ()) m ⟨rfl, hr1.symm ▸ rfl, rfl⟩
          · intro J2 hJ2
            r2b_lets
            rw [wp_jnz]; dsimp only [Arg.val_var]
            refine ⟨fun heLt => ?_, fun heGe => ?_⟩
            · simp only [BitVec.ult, decide_eq_true_eq] at heLt
              have hszTo' : (BitVec.ofNat 64 (strPayload sObj).length).toNat = bs.length := hszTo
              rw [heTo', hszTo'] at heLt
              have heLt' : e0 < bs.length := heLt
              refine wp_join_group
                (P := fun (xs3 : Tup Val [i64]) m3 =>
                  m3 = m ∧ xs3.1 = BitVec.ofNat 64 range.2 ∧ range.1 = b0) ?_ ?_
              · intro _ ⟨ev3, ⟨⟩⟩ m3 ⟨hm3Eq, he3, hr1⟩
                subst m3; subst he3
                r2b_lets
                rw [wp_jump]; dsimp only [vals, Arg.val_var]
                exact hJ2 (BitVec.ofNat 64 range.2, ()) m ⟨rfl, rfl, hr1⟩
              · intro J3 hJ3
                have hlde := r2b_c0_load_bytes_add32 hmExp (i := BitVec.ofNat 64 e0)
                  (by rw [heTo]; exact heLt') (Nat.le_of_lt hsz64)
                r2b_lets
                refine FC.C0Stepper.wp_load_of _ _ _ i8 _ _ _ _
                  (by simpa only [Arg.val_var, Arg.val_imm, lift2,
                    show (32 : BitVec 64) = 32#64 from rfl, heTo'] using hlde) ?_
                r2b_lets
                rw [wp_jnz]; dsimp only [Arg.val_var]
                refine ⟨fun hce => ?_, fun hnce => ?_⟩
                · have heCont : isUtf8ContByte bs[e0]! = true := by
                    have heidx : (strPayload sObj)[(BitVec.ofNat 64 e0).toNat]'(by
                        rw [heTo]; exact heLt') = bs[e0] := by congr 1
                    have hce' : BitVec.setWidth 64 (BitVec.ofNat 8 bs[e0].toNat) &&& 192#64 =
                        128#64 := by
                      have h0 := of_decide_eq_true hce
                      rw [heidx] at h0
                      exact h0
                    have h1 := (bv8_zext_mask_iff bs[e0] 192#64 128#64).mp hce'
                    change (bs[e0].toNat &&& 192) = 128 at h1
                    simp only [isUtf8ContByte, getElem!_pos bs e0 heLt', h1, decide_true]
                  have hrEq : range = (b0, bs.length) := by
                    dsimp only [range, strPosExtractRange, bs, b0, e0]
                    rw [ite_eq_left hlt',
                      ite_eq_right (fun h => Bool.false_ne_true (hbNotCont.symm.trans h)),
                      ite_eq_left ⟨heLt', heCont⟩]
                  rw [wp_jump]; dsimp only [vals, Arg.val_var]
                  refine hJ3 (BitVec.ofNat 64 bs.length, ()) m ?_
                  rw [hrEq]; exact ⟨rfl, rfl, rfl⟩
                · have heNotCont : isUtf8ContByte bs[e0]! = false := by
                    have heidx : (strPayload sObj)[(BitVec.ofNat 64 e0).toNat]'(by
                        rw [heTo]; exact heLt') = bs[e0] := by congr 1
                    have h1 : (bs[e0].toNat &&& 0xc0) ≠ 0x80 := fun hm => by
                      have h0 := (bv8_zext_mask_iff bs[e0] 192#64 128#64).mpr hm
                      change BitVec.setWidth 64 (BitVec.ofNat 8 bs[e0].toNat) &&&
                          (192 : BitVec 64) = (128 : BitVec 64) at h0
                      rw [← heidx] at h0
                      exact of_decide_eq_false hnce h0
                    simp only [isUtf8ContByte, getElem!_pos bs e0 heLt', decide_eq_false h1]
                  have hrEq : range = (b0, e0) := by
                    dsimp only [range, strPosExtractRange, bs, b0, e0]
                    rw [ite_eq_left hlt',
                      ite_eq_right (fun h => Bool.false_ne_true (hbNotCont.symm.trans h)),
                      ite_eq_right (fun h => Bool.false_ne_true (heNotCont.symm.trans h.2))]
                  rw [wp_jump]; dsimp only [vals, Arg.val_var]
                  refine hJ3 (BitVec.ofNat 64 e0, ()) m ?_
                  rw [hrEq]; exact ⟨rfl, rfl, rfl⟩
            · simp only [BitVec.ult, decide_eq_false_iff_not] at heGe
              have hszTo' : (BitVec.ofNat 64 (strPayload sObj).length).toNat = bs.length := hszTo
              rw [heTo', hszTo'] at heGe
              have hrEq : range = (b0, e0) := by
                dsimp only [range, strPosExtractRange, bs, b0, e0]
                rw [ite_eq_left hlt',
                  ite_eq_right (fun h => Bool.false_ne_true (hbNotCont.symm.trans h)),
                  ite_eq_right (fun h => heGe h.1)]
              rw [wp_jump]; dsimp only [vals, Arg.val_var]
              refine hJ2 (BitVec.ofNat 64 e0, ()) m ?_
              rw [hrEq]; exact ⟨rfl, rfl, rfl⟩
    · simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      have hbTo' : (BitVec.ofNat 64 (strPosClamp idxV (strPayload sObj).length)).toNat = b0 := hbTo
      have heTo' : (BitVec.ofNat 64 (strPosClamp endV (strPayload sObj).length)).toNat = e0 := heTo
      rw [hbTo', heTo'] at hge
      have hnot : ¬ b0 < e0 := hge
      have hrEq : range = (b0, e0) := by
        dsimp only [range, strPosExtractRange, bs, b0, e0]; rw [ite_eq_right hnot]
      rw [wp_jump]; dsimp only [vals, Arg.val_var]
      refine hJout (BitVec.ofNat 64 b0, BitVec.ofNat 64 e0, ()) m ?_
      rw [hrEq]; exact ⟨rfl, rfl, rfl⟩

private theorem lcnf_string_pos_op3_wp {Γ : Env}
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2b_utf8_decode_step : Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec)
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV endV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hPost :
      let bs := strPayload sObj
      let range := strPosExtractRange bs idxV endV
      let b := range.1
      let e := range.2
      let sub := if b < e then (bs.take e).drop b else []
      let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
      let reqBytes := strAllocBytes (sub.length + 1)
      (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        StrCanon (mkStrObj r 1#32 (sub.length + 1) sub subLen) →
        (rtC0Inv rt st' ⋆ lcnfObjMem (mkStrObj r 1#32 (sub.length + 1) sub subLen) ⋆
          lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
        Q (r, ()) m') :
    wp Γ Q X
      (posOp3Expr rt sObj.addr (BitVec.ofNat 64 (strPayload sObj).length) idxV endV) m := by
  rcases hPost with ⟨hav, hpostK⟩
  let bs := strPayload sObj
  let b0 := strPosClamp idxV bs.length
  let e0 := strPosClamp endV bs.length
  let range := strPosExtractRange bs idxV endV
  let b := range.1
  let e := range.2
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hb0Le : b0 ≤ bs.length := by
    dsimp only [b0, strPosClamp]; split <;> first | exact Nat.min_le_right _ _ | exact Nat.le_refl _
  have he0Le : e0 ≤ bs.length := by
    dsimp only [e0, strPosClamp]; split <;> first | exact Nat.min_le_right _ _ | exact Nat.le_refl _
  have hbLe : b ≤ bs.length := by
    dsimp only [b, range, strPosExtractRange, bs, b0, e0]
    split
    · split
      · exact Nat.le_refl _
      · split <;> exact hb0Le
    · exact hb0Le
  have heLe : e ≤ bs.length := by
    dsimp only [e, range, strPosExtractRange, bs, b0, e0]
    split
    · split
      · exact he0Le
      · split
        · exact Nat.le_refl _
        · exact he0Le
    · exact he0Le
  have hb64 : b < 2 ^ 64 := Nat.lt_of_le_of_lt hbLe hsz64
  have he64 : e < 2 ^ 64 := Nat.lt_of_le_of_lt heLe hsz64
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      ← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      Std.ExtHashMap.sep_comm (lcnfObjMem sObj) (rtC0Inv rt st)]
    exact hm
  obtain ⟨Rest, hmExp, _⟩ := strObj_expose_bytes hcanon hmS
  dsimp only [posOp3Expr]
  refine posOp3_clamp_wp hsz64 (posOp3_clamp_wp hsz64 ?_)
  refine posOp3_adjust_wp hcanon hmExp ?_
  dsimp only [posOp3SliceExpr]
  r2b_lets
  by_cases hbe : b < e
  · have hnotGe : (BitVec.ofNat 64 e).ule (BitVec.ofNat 64 b) = false := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt he64, Nat.mod_eq_of_lt hb64]
      exact decide_eq_false (Nat.not_le_of_lt hbe)
    let newSz := e - b
    have hnewLt : newSz < strMaxCap :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt heLe hszLt)
    have hnew64 : newSz < 2 ^ 64 := Nat.lt_trans hnewLt strMaxCap_lt_pow64
    have hnewSub : BitVec.ofNat 64 e - BitVec.ofNat 64 b = BitVec.ofNat 64 newSz := by
      apply BitVec.eq_of_toNat_eq
      rw [str_sub_mod_lt e b he64 (Nat.le_of_lt hbe), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnew64]
    have htakeLen : (bs.take e).length = e := by rw [List.length_take, Nat.min_eq_left heLe]
    have hspE : bs = bs.take e ++ bs.drop e := (List.take_append_drop e bs).symm
    have hlenSum : (bs.take e).length + (bs.drop e).length ≤ 2 ^ 64 := by
      rw [← List.length_append, ← hspE]; exact Nat.le_of_lt hsz64
    have happE := bytes_append (sObj.addr + 32#64) (bs.take e) (bs.drop e) hlenSum
    have hmSubE : (bytes (sObj.addr + 32#64) (bs.take e) ⋆
        (bytes (sObj.addr + 32#64 + BitVec.ofNat 64 e) (bs.drop e) ⋆ Rest)) m := by
      have hmE0 : (bytes (sObj.addr + 32#64) (bs.take e ++ bs.drop e) ⋆ Rest) m := by
        dsimp only [bs] at hspE hmExp ⊢; rw [← hspE]; exact hmExp
      rw [happE, htakeLen] at hmE0
      exact sep_cast hmE0 (by ac_rfl)
    rw [wp_jnz]; dsimp only [Arg.val_var]
    rw [hnotGe]
    refine ⟨fun hT => False.elim (Bool.false_ne_true hT), fun _ => ?_⟩
    r2b_lets
    rw [hnewSub]
    refine posOp3_count_loop_wp hr2b_utf8_decode_step hcanon hbe heLe hmSubE fun hcntLt => ?_
    have hav' : st.hasFree (strAllocBytes (((bs.take e).drop b).length + 1)) ∨
        strAllocBytes (((bs.take e).drop b).length + 1) ≤ st.rem := by
      simpa [bs, b, e, range, hbe] using hav
    refine posOp3_alloc_copy_wp hr2b_str_alloc_cap hr2_mem_copy_bytes hcanon hbe heLe hcntLt
      hav' hm ?_
    intro r st' m' hr0 hr8 hpr1 hrem1 hcanR hmR
    have hpostK' := hpostK r st' m' hr0 hr8 hpr1 hrem1
    simpa [bs, b, e, range, hbe] using hpostK' (by simpa [bs, b, e, range, hbe] using hcanR)
      (by simpa [bs, b, e, range, hbe] using hmR)
  · have hge : (BitVec.ofNat 64 e).ule (BitVec.ofNat 64 b) = true := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt he64, Nat.mod_eq_of_lt hb64]
      exact decide_eq_true (Nat.not_lt.mp hbe)
    rw [wp_jnz]; dsimp only [Arg.val_var]
    rw [hge]
    refine ⟨fun _ => ?_, fun hF => False.elim (Bool.false_ne_true hF.symm)⟩
    refine posOp3_empty_wp hr2b_str_alloc_cap (by simpa [bs, b, e, range, hbe] using hav) hm ?_
    intro r st' m' hr0 hr8 hpr1 hrem1 hcanR hmR
    have hpostK' := hpostK r st' m' hr0 hr8 hpr1 hrem1
    simpa [bs, b, e, range, hbe] using hpostK' (by simpa [bs, b, e, range, hbe] using hcanR)
      (by simpa [bs, b, e, range, hbe] using hmR)

private theorem lcnf_string_pos_op4_wp {Γ : Env}
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV endV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (strPosOpVal 4#64 (strPayload sObj) idxV endV, ()) m') :
    wp Γ Q X (posOp4Expr sObj.addr (BitVec.ofNat 64 (strPayload sObj).length) idxV) m := by
  let bs := strPayload sObj
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      ← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      Std.ExtHashMap.sep_comm (lcnfObjMem sObj) (rtC0Inv rt st)]
    exact hm
  obtain ⟨Rest, hmExp, _⟩ := strObj_expose_bytes hcanon hmS
  dsimp only [posOp4Expr]
  r2b_lets
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [decide_eq_true_eq, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha0 : (idxV &&& 1#64) = 0#64 := hc
    r2b_ret
    have hsp := hPost m (sep_cast hm (by ac_rfl))
    rwa [strPosOpVal_op4, ite_eq_left ha0] at hsp
  · simp only [decide_eq_false_iff_not, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha1 : (idxV &&& 1#64) ≠ 0#64 := hc
    r2b_lets
    r2b_sext
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      r2b_ret
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rwa [strPosOpVal_op4, ite_eq_right ha1, dite_eq_right (Nat.not_lt_of_le hc)] at hsp
    · simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      have hlt : (idxV >>> 1).toNat < bs.length := Nat.lt_of_not_le hc
      r2b_lets
      try rw [show (32 : BitVec 64) = 32#64 from rfl]
      refine FC.C0Stepper.wp_load_of _ _ _ i8 _ _ _
        (BitVec.ofNat 8 bs[(idxV >>> 1).toNat].toNat)
        (by simpa only [Arg.val_var, lift2] using
          r2b_c0_load_bytes_add32 hmExp hlt (Nat.le_of_lt hsz64)) ?_
      r2b_ret
      have hspec := hPost m (sep_cast hm (by ac_rfl))
      rw [strPosOpVal_op4, ite_eq_right ha1, dite_eq_left hlt] at hspec
      have hbvEq : BitVec.ofNat 8 bs[(idxV >>> 1).toNat].toNat =
          bs[(idxV >>> 1).toNat].toBitVec :=
        BitVec.eq_of_toNat_eq
          (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bs[(idxV >>> 1).toNat].toBitVec.isLt)
      rwa [hbvEq]

private theorem lcnf_string_pos_op5_wp {Γ : Env}
    {rt : BitVec 64} {sObj : LcnfObj} {objs : List LcnfObj}
    {idxV endV : BitVec 64} {st : RtC0State} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcanon : StrCanon sObj)
    (hm : (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m)
    (hPost : ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (strPosOpVal 5#64 (strPayload sObj) idxV endV, ()) m') :
    wp Γ Q X (posOp5Expr sObj.addr (BitVec.ofNat 64 (strPayload sObj).length) idxV) m := by
  let bs := strPayload sObj
  have hszLt := str_payload_lt_max sObj hcanon
  have hsz64 : bs.length < 2 ^ 64 := Nat.lt_trans hszLt strMaxCap_lt_pow64
  have hszTo : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz64]
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      ← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      Std.ExtHashMap.sep_comm (lcnfObjMem sObj) (rtC0Inv rt st)]
    exact hm
  obtain ⟨Rest, hmExp, _⟩ := strObj_expose_bytes hcanon hmS
  dsimp only [posOp5Expr]
  r2b_lets
  rw [wp_jnz]; dsimp only [Arg.val_var]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [decide_eq_true_eq, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha0 : (idxV &&& 1#64) = 0#64 := hc
    r2b_ret
    have hsp := hPost m (sep_cast hm (by ac_rfl))
    rwa [strPosOpVal_op5, ite_eq_left ha0] at hsp
  · simp only [decide_eq_false_iff_not, show (1 : BitVec 64) = 1#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl] at hc
    have ha1 : (idxV &&& 1#64) ≠ 0#64 := hc
    r2b_lets
    r2b_sext
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      r2b_ret
      have hsp := hPost m (sep_cast hm (by ac_rfl))
      rwa [strPosOpVal_op5, ite_eq_right ha1, ite_eq_left hc] at hsp
    · simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hc
      rw [Nat.mod_eq_of_lt hsz64] at hc
      have hng : ¬ bs.length < (idxV >>> 1).toNat := hc
      r2b_lets
      rw [wp_jnz]; dsimp only [Arg.val_var]
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · simp only [decide_eq_true_eq] at hc
        have heq : (idxV >>> 1).toNat = bs.length := by
          have := congrArg BitVec.toNat hc; rwa [hszTo] at this
        r2b_ret
        have hnl : ¬ (idxV >>> 1).toNat < bs.length := by rw [heq]; exact Nat.lt_irrefl _
        have hsp := hPost m (sep_cast hm (by ac_rfl))
        rwa [strPosOpVal_op5, ite_eq_right ha1, ite_eq_right hng, dite_eq_right hnl] at hsp
      · simp only [decide_eq_false_iff_not] at hc
        have hne : (idxV >>> 1).toNat ≠ bs.length := by
          intro he; apply hc; rw [← hszTo] at he; bv_omega
        have hlt : (idxV >>> 1).toNat < bs.length :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hng) hne
        r2b_lets
        try rw [show (32 : BitVec 64) = 32#64 from rfl]
        refine FC.C0Stepper.wp_load_of _ _ _ i8 _ _ _
          (BitVec.ofNat 8 bs[(idxV >>> 1).toNat].toNat)
          (by simpa only [Arg.val_var, lift2] using
            r2b_c0_load_bytes_add32 hmExp hlt (Nat.le_of_lt hsz64)) ?_
        r2b_lets
        rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · simp only [decide_eq_true_eq, show (192 : BitVec 64) = 192#64 from rfl,
            show (128 : BitVec 64) = 128#64 from rfl] at hc
          have hmNe : (bs[(idxV >>> 1).toNat].toNat &&& 0xc0) ≠ 0x80 := by
            intro h0; apply hc; apply BitVec.eq_of_toNat_eq
            rw [bv8_zext_mask_eq]; exact h0
          r2b_ret
          have hsp := hPost m (sep_cast hm (by ac_rfl))
          rwa [strPosOpVal_op5, ite_eq_right ha1, ite_eq_right hng, dite_eq_left hlt,
            ite_eq_left hmNe] at hsp
        · simp only [decide_eq_false_iff_not, Classical.not_not] at hc
          have hmEq : (bs[(idxV >>> 1).toNat].toNat &&& 0xc0) = 0x80 :=
            (bv8_zext_mask_iff _ (192 : BitVec 64) (128 : BitVec 64)).mp hc
          r2b_ret
          have hsp := hPost m (sep_cast hm (by ac_rfl))
          rw [strPosOpVal_op5, ite_eq_right ha1, ite_eq_right hng, dite_eq_left hlt,
            ite_eq_right (Classical.not_not.mpr hmEq)] at hsp
          rwa [show (0#64 : BitVec 64) = 0 from rfl] at hsp

/-! ## 4. Main Router: `lcnf_string_pos_op_wp` -/

/-- `Γ`-parametric WP soundness proof for `lcnf_string_pos_op`. -/
public theorem lcnf_string_pos_op_wp (Γ : Env)
    (hr2b_alloc_mpz : Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec)
    (hr2b_str_alloc_cap : Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec)
    (hr2b_utf8_decode_step : Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec)
    (hr2b_utf8_decode_cp : Γ.Has "r2b_utf8_decode_cp" r2bUtf8DecodeCpSpec)
    (hr2_mem_copy_bytes : Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec) :
    ∀ xs m Q X,
      lcnfStringPosOpSpec xs m Q X → Func.wp Γ lcnf_string_pos_op_body xs m Q X := by
  intro ⟨rt, op, s, idxV, endV, ⟨⟩⟩ m Q X
    ⟨st, sObj, objs, R, hsAddr, hcanon, _, hm, hPost⟩
  subst hsAddr
  dsimp only [Func.wp, lcnf_string_pos_op_body]
  change LeanQbe.T.wp _ _ _ _ _
  have hmS : (lcnfObjMem sObj ⋆ (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      ← Std.ExtHashMap.sep_assoc (lcnfObjMem sObj),
      Std.ExtHashMap.sep_comm (lcnfObjMem sObj) (rtC0Inv rt st)]
    exact hm
  have h1bv : (1 : BitVec 64) = 1#64 := rfl
  have hszSub1 : BitVec.ofNat 64 ((strPayload sObj).length + 1) - 1#64 =
      BitVec.ofNat 64 (strPayload sObj).length := by
    rw [← h1bv]; exact str_sz_sub1_eq sObj hcanon
  refine FC.C0Stepper.wp_load_of _ _ _ i64 _ _ _
      (BitVec.ofNat 64 ((strPayload sObj).length + 1))
      (by simpa only [Arg.val_var, Arg.val_imm, lift2,
        show (8 : BitVec 64) = 8#64 from rfl] using str_load_sz hcanon hmS) ?_
  r2b_lets
  try rw [h1bv] at *
  try rw [hszSub1] at *
  by_cases hop0 : op = 0#64
  · subst hop0
    rw [ite_eq_right (fun h => bv64_1_ne_0.symm h.1), ite_eq_left (Or.inl rfl)] at hPost
    rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun _ => ?_, fun hF => False.elim (by simp at hF)⟩
    exact lcnf_string_pos_op0_wp hr2b_utf8_decode_cp hcanon hm hPost
  · rw [wp_jnz]; dsimp only [Arg.val_var]
    refine ⟨fun hT => False.elim (by
      simp only [decide_eq_true_eq, show (0 : BitVec 64) = 0#64 from rfl] at hT
      exact hop0 hT), fun _ => ?_⟩
    r2b_lets
    by_cases hop1 : op = 1#64
    · subst hop1
      dsimp only at hPost
      have hPost1 :
          if (idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64 then
            if (idxV &&& 1#64) = 0#64 then
              ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
                mpzAllocPost rt st sObj objs R (mpzLimbsSucc (iObj.limbs.take iObj.arrSize)) m Q X
            else
              mpzAllocPost rt st sObj objs R [0x8000000000000000#64] m Q X
          else
            ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
              Q (strPosOpVal 1#64 (strPayload sObj) idxV endV, ()) m' := by
        split
        · next hdisj => rwa [ite_eq_left ⟨rfl, hdisj⟩] at hPost
        · next hdisj => rwa [ite_eq_right (fun h => hdisj h.2),
            ite_eq_left (Or.inr (Or.inl rfl))] at hPost
      rw [wp_jnz]; dsimp only [Arg.val_var]
      refine ⟨fun _ => ?_, fun hF => False.elim (by simp at hF)⟩
      exact lcnf_string_pos_op1_wp hr2b_alloc_mpz hr2b_utf8_decode_step hcanon hm hPost1
    · rw [wp_jnz]; dsimp only [Arg.val_var]
      refine ⟨fun hT => False.elim (by simp only [decide_eq_true_eq] at hT; exact hop1 hT),
        fun _ => ?_⟩
      r2b_lets
      by_cases hop2 : op = 2#64
      · subst hop2
        rw [ite_eq_right (fun h => bv64_2_ne_1 h.1),
          ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))] at hPost
        rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun _ => ?_, fun hF => False.elim (by simp at hF)⟩
        exact lcnf_string_pos_op2_wp hcanon hm hPost
      · rw [wp_jnz]; dsimp only [Arg.val_var]
        refine ⟨fun hT => False.elim (by
          simp only [decide_eq_true_eq, show (2 : BitVec 64) = 2#64 from rfl] at hT
          exact hop2 hT), fun _ => ?_⟩
        r2b_lets
        by_cases hop3 : op = 3#64
        · subst hop3
          rw [ite_eq_right (fun h => absurd h.1 (by decide)),
            ite_eq_right (by simp [hop0, hop1, hop2]), ite_eq_left rfl] at hPost
          rw [wp_jnz]; dsimp only [Arg.val_var]
          refine ⟨fun _ => ?_, fun hF => False.elim (by simp at hF)⟩
          exact lcnf_string_pos_op3_wp hr2b_str_alloc_cap hr2b_utf8_decode_step
            hr2_mem_copy_bytes hcanon hm hPost
        · rw [wp_jnz]; dsimp only [Arg.val_var]
          refine ⟨fun hT => False.elim (by
            simp only [decide_eq_true_eq, show (3 : BitVec 64) = 3#64 from rfl] at hT
            exact hop3 hT), fun _ => ?_⟩
          r2b_lets
          by_cases hop4 : op = 4#64
          · subst hop4
            rw [ite_eq_right (fun h => bv64_4_ne_1 h.1),
              ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl rfl))))] at hPost
            rw [wp_jnz]; dsimp only [Arg.val_var]
            refine ⟨fun _ => ?_, fun hF => False.elim (by simp at hF)⟩
            exact lcnf_string_pos_op4_wp hcanon hm hPost
          · rw [wp_jnz]; dsimp only [Arg.val_var]
            refine ⟨fun hT => False.elim (by
              simp only [decide_eq_true_eq, show (4 : BitVec 64) = 4#64 from rfl] at hT
              exact hop4 hT), fun _ => ?_⟩
            r2b_lets
            by_cases hop5 : op = 5#64
            · subst hop5
              rw [ite_eq_right (fun h => bv64_5_ne_1 h.1),
                ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at hPost
              rw [wp_jnz]; dsimp only [Arg.val_var]
              refine ⟨fun _ => ?_, fun hF => False.elim (by simp at hF)⟩
              exact lcnf_string_pos_op5_wp hcanon hm hPost
            · rw [wp_jnz]; dsimp only [Arg.val_var]
              refine ⟨fun hT => False.elim (by
                simp only [decide_eq_true_eq, show (5 : BitVec 64) = 5#64 from rfl] at hT
                exact hop5 hT), fun _ => ?_⟩
              rw [ite_eq_right (fun h => hop1 h.1),
                ite_eq_right (by simp [hop0, hop1, hop2, hop4, hop5]),
                ite_eq_right hop3] at hPost
              rw [wp_exit]; dsimp only [vals, Arg.val_var, Arg.val_imm]
              exact hPost

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings
