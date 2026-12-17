/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT (`ObsSem.ct`) Proofs for `mlkem_ct_memeq_mask`

Certifies the constant-time Fujisaki-Okamoto ciphertext comparison mask (`0xff` iff equal,
`0x00` iff unequal) both functionally (`mlkem_ct_memeq_mask_wp`) and under DOIT `ObsSem.ct`
(`mlkem_ct_memeq_mask_ct`, trace depends solely on `(aPtr, bPtr, n)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

private theorem ct_zero_mask_u8 (diff : BitVec 32) :
    BitVec.setWidth 8 ((0 : BitVec 32) - BitVec.setWidth 32
      ((BitVec.setWidth 64 diff - (1 : BitVec 64)) >>>
        ((BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64))) =
      if diff = 0#32 then 0xff#8 else 0x00#8 := by
  have hd := diff.isLt
  have hsh : (BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64 = 63 := by decide
  rw [hsh]
  by_cases h0 : diff = 0#32
  · subst h0; decide
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < diff.toNat :=
      Classical.byContradiction fun h => h0 (BitVec.eq_of_toNat_eq (by
        have hz0 : (0#32 : BitVec 32).toNat = 0 := rfl; omega))
    have hsub : (BitVec.setWidth 64 diff - (1 : BitVec 64)).toNat = diff.toNat - 1 := by
      have h1n : (1 : BitVec 64).toNat = 1 := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_setWidth, h1n,
        Nat.mod_eq_of_lt (by omega : diff.toNat < 2 ^ 64)]
      have : 2 ^ 64 - 1 + diff.toNat = 2 ^ 64 + (diff.toNat - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hz : BitVec.setWidth 32 ((BitVec.setWidth 64 diff - (1 : BitVec 64)) >>> 63) = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow]
      change ((diff.toNat - 1) / 2 ^ 63) % 2 ^ 32 = 0; omega
    rw [hz]; decide

private theorem bv32_or_eq_zero_iff (a b : BitVec 32) :
    (a ||| b) = 0#32 ↔ a = 0#32 ∧ b = 0#32 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · have := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.1
    · have := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.2
  · rintro ⟨rfl, rfl⟩; decide

private theorem bv8_zext32_xor_eq_zero_iff (x y : BitVec 8) :
    BitVec.setWidth 32 x ^^^ BitVec.setWidth 32 y = 0#32 ↔ x = y := by
  constructor
  · intro hz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun v => v.getLsbD i) hz
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, show i < 32 by omega, decide_true,
      Bool.true_and, BitVec.getLsbD_zero] at h1
    cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all
  · intro heq; subst heq; simp

private theorem load_byte_off_readable (ro : RoState) (p : BitVec 64) (bs : List UInt8)
    (len off : Nat) (m : Mem 64) (hlen : bs.length = len) (hfit : off < len)
    (hmax : len < 2 ^ 64) (hr : BytesReadable ro m p bs) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) =
      some (bs[off]'(by omega)).toBitVec := by
  rcases hr with ⟨R, hm⟩ | ⟨hd, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs len off R m hlen hfit hmax hm
  · exact load_byte_off_ro_mem ro p bs len off R_ro m hd hlen hfit hmax hro

/-- WP soundness proof for `mlkem_ct_memeq_mask` against `mlkemCtMemeqMaskSpec`. -/
public theorem mlkem_ct_memeq_mask_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemCtMemeqMaskSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_ct_memeq_mask_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, ⟨⟩⟩ m Q X ⟨xs, ys, hxsL, hysL, hA, hB, hQ⟩
  unfold Func.wpRoInd mlkem_ct_memeq_mask_body
  dsimp only
  let Inv : Tup Val [i32, i64] → Mem 64 → Prop := fun (diff, i, ()) ml =>
    ml = m ∧ i.toNat ≤ n.toNat ∧ (diff = 0#32 ↔ xs.take i.toNat = ys.take i.toNat)
  refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => n.toNat - i.toNat) (fun J hJ => ?_)
    (fun J (diff, i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#32, 0#64, ()) m ⟨rfl, Nat.zero_le _, by simp⟩
  · rcases hI with ⟨rfl, hile, hdiff⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : i < n
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hcmp : BitVec.ult i n = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hiOf : BitVec.ofNat 64 i.toNat = i := by simp
      have hldA := load_byte_off_readable ro aPtr xs n.toNat i.toNat ml hxsL hiLt n.isLt hA
      have hldB := load_byte_off_readable ro bPtr ys n.toNat i.toNat ml hysL hiLt n.isLt hB
      rw [hiOf] at hldA hldB
      refine mlkem_wp_let ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine mlkem_wp_load hldA ?_
      refine mlkem_wp_let ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine mlkem_wp_load hldB ?_
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i8, i32, i64])
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      refine ih (_, i + 1#64, ()) ml hdec ⟨rfl, hi1Le, ?_⟩
      rw [hi1Eq, bv32_or_eq_zero_iff, hdiff]
      have hx_iff : BitVec.setWidth 32 (xs[i.toNat]'(by omega)).toBitVec ^^^
          BitVec.setWidth 32 (ys[i.toNat]'(by omega)).toBitVec = 0#32 ↔
          xs[i.toNat]'(by omega) = ys[i.toNat]'(by omega) := by
        rw [bv8_zext32_xor_eq_zero_iff]
        exact ⟨fun h => UInt8.eq_of_toBitVec_eq h, fun h => congrArg UInt8.toBitVec h⟩
      rw [hx_iff, List.take_succ_eq_append_getElem (by omega : i.toNat < xs.length),
        List.take_succ_eq_append_getElem (by omega : i.toNat < ys.length)]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2]
      · intro heq
        have hl1 : (xs.take i.toNat).length = (ys.take i.toNat).length := by
          simp [hxsL, hysL]
        have hsp := List.append_inj heq hl1
        exact ⟨hsp.1, List.cons.inj hsp.2 |>.1⟩
    · have hiEq : i.toNat = n.toNat := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i n = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i8, i32, i64])
      dsimp only [wpRoInd, vals, Arg.val]
      rw [ct_zero_mask_u8 diff]
      rw [hiEq, ← hxsL, List.take_length, hxsL, ← hysL, List.take_length] at hdiff
      by_cases hxy : xs = ys
      · have hd0 : diff = 0#32 := hdiff.mpr hxy
        simp only [hxy, hd0, ↓reduceIte] at hQ ⊢; exact hQ
      · have hdne : diff ≠ 0#32 := fun h => hxy (hdiff.mp h)
        simp only [hxy, hdne, ↓reduceIte] at hQ ⊢; exact hQ

/-- Public-only leakage trace for `mlkem_ct_memeq_mask`: depends solely on `(aPtr, bPtr, n)`. -/
public def mlkemCtMemeqMaskLeak (aPtr bPtr n : BitVec 64) : LeakTrace :=
  (List.range n.toNat).flatMap (fun i =>
    [.branch true, .load i8 (aPtr + BitVec.ofNat 64 i), .load i8 (bPtr + BitVec.ofNat 64 i)]) ++
  [.branch false]

/-- `mlkem_ct_memeq_mask` is DOIT constant-time (`Func.IsCTRo` over `ObsSem.ct`): trace depends
ONLY on `(aPtr, bPtr, n)`, 100% independent of secret ciphertexts in ML-KEM-768 FO decapsulation. -/
public theorem mlkem_ct_memeq_mask_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ mlkem_ct_memeq_mask_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64)
      (Sec := List UInt8 × List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.2.2)
      (fun pub sec =>
        sec.1.length = pub.2.2.toNat ∧ sec.2.1.length = pub.2.2.toNat ∧
        BytesReadable ro sec.2.2 pub.1 sec.1 ∧ BytesReadable ro sec.2.2 pub.2.1 sec.2.1)
      (fun pub => mlkemCtMemeqMaskLeak pub.1 pub.2.1 pub.2.2) := by
  intro ⟨aPtr, bPtr, n⟩ ⟨xs, ys, m⟩ tr₀ ⟨hxsL, hysL, hA, hB⟩
  unfold Func.wpGenRo mlkem_ct_memeq_mask_body
  dsimp only
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (aPtr + BitVec.ofNat 64 k), .load i8 (bPtr + BitVec.ofNat 64 k)]
  let Inv : Tup Val [i32, i64] → Mem 64 → LeakTrace → Prop := fun (_, i, ()) ml tr =>
    ml = m ∧ i.toNat ≤ n.toNat ∧ tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  refine mlkem_ct_loop_inv Inv (fun (_, i, ()) _ _ => n.toNat - i.toNat) (fun J hJ => ?_)
    (fun J (diff, i, ()) ml tr hI ih => ?_)
  · dsimp only [wpGenRo, vals, Arg.val]
    exact hJ (0#32, 0#64, ()) m tr₀ ⟨rfl, Nat.zero_le _, by simp⟩
  · rcases hI with ⟨rfl, hile, rfl⟩
    dsimp only [Blocks.get]
    refine mlkem_ct_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    refine ⟨by decide, mlkem_ct_jnz (fun hlt => ?_) (fun hge => ?_)⟩
    · have hiLt : i.toNat < n.toNat := bv_ult_true_lt hlt
      have hiOf : BitVec.ofNat 64 i.toNat = i := by simp
      have hldA := load_byte_off_readable ro aPtr xs n.toNat i.toNat ml hxsL hiLt n.isLt hA
      have hldB := load_byte_off_readable ro bPtr ys n.toNat i.toNat ml hysL hiLt n.isLt hB
      rw [hiOf] at hldA hldB
      refine mlkem_ct_let ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine ⟨by decide, mlkem_ct_load hldA ?_⟩
      refine mlkem_ct_let ?_; dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]
      refine ⟨by decide, mlkem_ct_load hldB ?_⟩
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i8, i32, i64]; refine ⟨by decide, ?_⟩)
      dsimp only [wpGenRo, vals, Arg.val]
      have hi1 := bv64_add_sext1_toNat (bv_ult_true_lt hlt)
      refine ih (_, i + BitVec.signExtend 64 (1 : BitVec 32), ()) ml _
        (by dsimp only; rw [hi1]; omega) ⟨rfl, by omega, ?_⟩
      dsimp only [Arg.val] at hlt
      rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton, hlt]
      simp only [stepEv, hiOf, List.append_assoc, List.cons_append, List.nil_append]
    · have hiEq : i.toNat = n.toNat := by have h := bv_ult_false_le hge; omega
      repeat (refine mlkem_ct_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
        lift1, lift2, i8, i32, i64]; refine ⟨by decide, ?_⟩)
      dsimp only [wpGenRo]
      dsimp only [Arg.val] at hge
      rw [hiEq, hge]
      simp [mlkemCtMemeqMaskLeak, stepEv, List.append_assoc]

#assert_std3 mlkem_ct_memeq_mask_wp
#assert_std3 mlkem_ct_memeq_mask_ct

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
