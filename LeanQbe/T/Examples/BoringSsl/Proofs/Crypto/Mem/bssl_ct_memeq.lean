/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional & DOIT CT Proofs for `bssl_ct_memeq`

Proves `bssl_ct_memeq_wp` against `Spec.Crypto.Mem.bsslCtMemeqSpec` (supporting both RAM and
`.rodata` operands via `BytesReadable`, aliasing, and `n = 0`), plus `bssl_ct_memeq_ct`
(`Func.IsCTRo`) and `bssl_ct_memeq_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_ct_memeq(a, b, n)` returns `1#64` iff `xs = ys` without mutating memory (RAM or
`.rodata`, aliasing allowed). -/
public theorem bssl_ct_memeq_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCtMemeqSpec ro a m Q X → Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body a m Q X := by
  rintro ⟨aPtr, bPtr, n, ⟨⟩⟩ m Q X ⟨xs, ys, hxL, hyL, hr1, hr2, hQ⟩
  unfold Func.wpRoInd bssl_ct_memeq_body
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (diff, i, ()) m' =>
    m' = m ∧ i.toNat ≤ n.toNat ∧ (diff = 0#64 ↔ xs.take i.toNat = ys.take i.toNat)
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]
  refine wpRoInd_loop_inv Inv (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (diff, i, ()) m' hInv ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero]
    exact hJ (0#64, 0#64, ()) m ⟨rfl, Nat.zero_le _, by simp⟩
  · rcases hInv with ⟨rfl, hile, hiff⟩
    by_cases hlt : i < n
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiX : i.toNat < xs.length := by omega
      have hiY : i.toNat < ys.length := by omega
      have hld1 := load_byte_bytesReadable ro m' aPtr xs i.toNat hiX (by omega) hr1
      have hld2 := load_byte_bytesReadable ro m' bPtr ys i.toNat hiY (by omega) hr2
      have hof : BitVec.ofNat 64 i.toNat = i := by simp
      rw [hof] at hld1 hld2
      have hcmp : BitVec.ult i n = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; exact hiLt
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, i8, i32, i64]
      refine ⟨fun _ => ⟨_, hld1, _, hld2, ?_⟩,
        fun hf => by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at hf; cases hf⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2]
      rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      refine ih (_, i + 1#64, ()) m' hdec ⟨rfl, hi1Le, ?_⟩
      rw [hi1Eq, bv_or_zero_iff, diff_byte_zero_iff, hiff,
        List.take_succ_eq_append_getElem hiX, List.take_succ_eq_append_getElem hiY]
      constructor
      · rintro ⟨hp, hb⟩; rw [hp, hb]
      · intro heq
        have hl1 : (xs.take i.toNat).length = (ys.take i.toNat).length := by
          simp [List.length_take, Nat.min_eq_left (by omega : i.toNat ≤ xs.length),
            Nat.min_eq_left (by omega : i.toNat ≤ ys.length)]
        have ha := List.append_inj heq hl1; exact ⟨ha.1, List.singleton_inj.mp ha.2⟩
    · have hiEq := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i n = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, i8, i32, i64]
      refine ⟨fun ht => (by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at ht; cases ht),
        fun _ => ?_⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2]
      rw [hiEq, ← hxL, List.take_length, hxL, ← hyL, List.take_length] at hiff
      have hres : (if xs = ys then 1#64 else 0#64) =
          1#64 ^^^ (diff ||| -diff) >>> 63 := by
        rw [← BitVec.zero_sub, ct_isZero64_spec diff]
        by_cases h : xs = ys
        · have : diff = 0#64 := hiff.mpr h; simp [h, this]
        · have : diff ≠ 0#64 := fun hd => h (hiff.mp hd); simp [h, this]
      simpa [← hres] using hQ

/-- `bssl_ct_memeq(a, b, n)` is DOIT constant-time (`Func.IsCTRo`): trace depends ONLY on
`(aPtr, bPtr, n)`, independent of secret contents `(xs, ys)` (RAM or `.rodata`). -/
public theorem bssl_ct_memeq_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_ct_memeq_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := List UInt8 × List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.1.length = pub.2.2.toNat ∧ sec.2.1.length = pub.2.2.toNat ∧
        pub.2.2.toNat < 2 ^ 64 ∧ BytesReadable ro sec.2.2 pub.1 sec.1 ∧
        BytesReadable ro sec.2.2 pub.2.1 sec.2.1)
      (fun pub => (List.range pub.2.2.toNat).flatMap (fun k =>
        [.branch true, .load i8 (pub.1 + BitVec.ofNat 64 k),
         .load i8 (pub.2.1 + BitVec.ofNat 64 k)]) ++ [.branch false]) := by
  intro ⟨aPtr, bPtr, n⟩ ⟨xs, ys, m⟩ tr₀ ⟨hl1, hl2, hn_lt, hr1, hr2⟩
  dsimp only at hl1 hl2 hn_lt hr1 hr2
  dsimp only [Func.wpGenRo, bssl_ct_memeq_body]; rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]; refine ⟨by decide, ?_⟩
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (aPtr + BitVec.ofNat 64 k), .load i8 (bPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop := fun rem (_, i, ()) m' tr =>
    m' = m ∧ i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧
      tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  dsimp only [wpGenRo]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨diff, i, ⟨⟩⟩ m' tr ⟨rfl, hile, hrem, rfl⟩; refine hc.1 (diff, i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < n.toNat := bv_ult_true_lt hlt
        have hld1 := load_byte_bytesReadable ro m' aPtr xs i.toNat (by omega) (by omega) hr1
        have hld2 := load_byte_bytesReadable ro m' bPtr ys i.toNat (by omega) (by omega) hr2
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hld1 hld2
        refine ⟨(xs[i.toNat]'(by omega)).toBitVec, hld1,
          (ys[i.toNat]'(by omega)).toBitVec, hld2, ?_⟩
        have hi1 := bv64_add_sext1_toNat hi_lt
        refine ih (n.toNat - (i.toNat + 1)) (by omega) _ _ _ ⟨rfl, by omega, by rw [hi1], ?_⟩
        rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hieq : i.toNat = n.toNat := by have := bv_ult_false_le hge; omega
        rw [hge]; simp [hieq, List.append_assoc, stepEv]
  dsimp only [vals, Arg.val]
  exact hJ n.toNat (0#64, BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨rfl, Nat.zero_le _, rfl, by simp⟩

/-- Non-vacuous witness: `bssl_ct_memeq` returns `1#64` on matching `[0x13, 0x01]` buffers. -/
public theorem bssl_ct_memeq_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let tag : List UInt8 := [0x13, 0x01]
    Func.wpRoInd ro Γ Ψ bssl_ct_memeq_body (0x20000#64, 0x20000#64, 2#64, ()) (tag.At 0x20000#64)
      (fun r m' => r.1 = 1#64 ∧ m' = tag.At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_ct_memeq_wp ro Γ Ψ _ _ _ _ ⟨[0x13, 0x01], [0x13, 0x01], rfl, rfl,
    Or.inl ⟨emp, by rw [sep_emp]⟩, Or.inl ⟨emp, by rw [sep_emp]⟩, ⟨rfl, rfl⟩⟩

#assert_std3 bssl_ct_memeq_wp
#assert_std3 bssl_ct_memeq_ct
#assert_std3 bssl_ct_memeq_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
