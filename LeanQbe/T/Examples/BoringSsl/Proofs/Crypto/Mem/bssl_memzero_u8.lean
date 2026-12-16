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
# FrameCalc V2.9 Functional & DOIT CT Proofs for `bssl_memzero_u8`

Proves `bssl_memzero_u8_wp` against `Spec.Crypto.Mem.bsslMemzeroU8Spec`, plus
`bssl_memzero_u8_ct_frame`, `bssl_memzero_u8_ct` (`Func.IsCTRo`), and `bssl_memzero_u8_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_memzero_u8(dst, n)` writes `List.replicate n 0` to `dst`, preserving frame `R`. -/
public theorem bssl_memzero_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslMemzeroU8Spec a m Q X → Func.wpRoInd ro Γ Ψ bssl_memzero_u8_body a m Q X := by
  rintro ⟨dstPtr, n, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨dstBs, hdstL, hm0⟩ := region_sep_elim hm; clear hm
  have hfit : dstBs.length ≤ 2 ^ 64 := hdstL ▸ Nat.le_of_lt n.isLt
  unfold Func.wpRoInd bssl_memzero_u8_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ n.toNat ∧ (List.replicate i.toNat 0 ++ dstBs.drop i.toNat).length = n.toNat ∧
    (Eq ((List.replicate i.toNat 0 ++ dstBs.drop i.toNat).At dstPtr) ⋆ R) m'
  sym =>
    fsteps_nogrp; ftactic =>
      refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
    · fsteps; tactic =>
        simp only [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero]
        refine ⟨Nat.zero_le _, by simp [hdstL], ?_⟩
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.replicate_zero, List.drop_zero,
          List.nil_append]; framecalc
    · ftactic => rename_i hile hcurL hm'
      fsteps
      · tactic =>
          simp only [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          exact (bv_step_lt ‹i < n›).2.2.2
      · tactic =>
          obtain ⟨hiLt, hi1Eq, hi1Le, _⟩ := bv_step_lt ‹i < n›
          simp only [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          refine ⟨hi1Le, by
            rw [List.length_append, List.length_replicate, List.length_drop, hdstL, hi1Eq]; omega,
            ?_⟩
          refine sep_eq_target (by framecalc) ?_; fold_pk
          rw [toBytes_1_bv8, hi1Eq]; exact list_rep_zero_splice dstBs i.toNat
      · tactic =>
          have hiEq := bv_eq_of_le_not_lt hile ‹¬ (i < n)›
          rw [List.drop_eq_nil_of_le (by omega), hiEq, List.append_nil] at hm'; exact hm'

/-- Frame-preserving `ObsSem.ct` spec for `bssl_memzero_u8(dst, n)`. -/
public theorem bssl_memzero_u8_ct_frame (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (dstPtr n : BitVec 64) (buf : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (tr₀ : LeakTrace)
    (hlen : buf.length = n.toNat) (hn : n.toNat < 2 ^ 64) (hm : (Eq (buf.At dstPtr) ⋆ R) m)
    (Q : PostG LeakTrace [])
    (hQ : ∀ m', (Eq ((List.replicate n.toNat 0).At dstPtr) ⋆ R) m' →
      Q () m' (tr₀ ++ memzeroLeak dstPtr n.toNat)) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ bssl_memzero_u8_body (dstPtr, n, ()) m tr₀ Q
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGenRo, bssl_memzero_u8_body]; rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]; refine ⟨by decide, ?_⟩
  let stepEv : Nat → LeakTrace := fun k => [.branch true, .store i8 (dstPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧
    tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
    (Eq ((List.replicate i.toNat 0 ++ buf.drop i.toNat).At dstPtr) ⋆ R) m'
  dsimp only [wpGenRo]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨i, ⟨⟩⟩ m' tr ⟨hile, hrem, rfl, hm'⟩; refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < n.toNat := bv_ult_true_lt hlt
        have hcurL : (List.replicate i.toNat 0 ++ buf.drop i.toNat).length = n.toNat := by
          simp [List.length_drop, hlen]; omega
        obtain ⟨hs, hm_st⟩ := store_byte_off dstPtr (List.replicate i.toNat 0 ++ buf.drop i.toNat)
          n.toNat i.toNat (BitVec.setWidth 8 (0 : BitVec 32)) R m' hcurL hi_lt hn hm'
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hs hm_st; refine ⟨hs, ?_⟩
        have hset : (List.replicate i.toNat 0 ++ buf.drop i.toNat).set i.toNat
            (UInt8.ofNat (BitVec.setWidth 8 (0 : BitVec 32)).toNat) =
            List.replicate (i.toNat + 1) 0 ++ buf.drop (i.toNat + 1) := by
          have h0 : UInt8.ofNat (BitVec.setWidth 8 (0 : BitVec 32)).toNat = (0 : UInt8) := by decide
          rw [h0, List.set_eq_take_append_cons_drop, ite_eq_left (by omega),
            List.take_left' (by simp), List.drop_append,
            List.drop_eq_nil_of_le (by simp), List.nil_append, List.length_replicate,
            show i.toNat + 1 - i.toNat = 1 by omega, List.drop_drop, List.replicate_succ',
            List.append_assoc]; rfl
        rw [hset] at hm_st
        have hi1 := bv64_add_sext1_toNat hi_lt
        refine ih (n.toNat - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, by rw [hi1], ?_, ?_⟩
        · rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rwa [hi1]
      · intro hge; have hieq : i.toNat = n.toNat := by have := bv_ult_false_le hge; omega
        rw [hge]; rw [List.drop_eq_nil_of_le (by omega), List.append_nil, hieq] at hm'
        simpa [memzeroLeak, stepEv, hieq, List.append_assoc] using hQ m' hm'
  dsimp only [vals, Arg.val]
  exact hJ n.toNat (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

/-- `bssl_memzero_u8(dst, n)` is DOIT constant-time (`Func.IsCTRo`): trace depends ONLY on
`(dst, n)`. -/
public theorem bssl_memzero_u8_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_memzero_u8_body
      (Pub := BitVec 64 × BitVec 64) (Sec := List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2, ())) (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = pub.2.toNat ∧ pub.2.toNat < 2 ^ 64 ∧
        (Eq (sec.1.At pub.1) ⋆ fun _ => True) sec.2)
      (fun pub => memzeroLeak pub.1 pub.2.toNat) :=
  fun ⟨d, n⟩ ⟨buf, m⟩ tr₀ ⟨hl, hn, hm⟩ =>
    bssl_memzero_u8_ct_frame ro Γ Ψ d n buf (fun _ => True) m tr₀ hl hn hm _ (fun _ _ => rfl)

/-- Non-vacuous witness: `bssl_memzero_u8` zeroes `[0xde, 0xad, 0xbe, 0xef]` to `[0, 0, 0, 0]`. -/
public theorem bssl_memzero_u8_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    let secret : List UInt8 := [0xde, 0xad, 0xbe, 0xef]
    Func.wpRoInd ro Γ Ψ bssl_memzero_u8_body (0x20000#64, 4#64, ()) (secret.At 0x20000#64)
      (fun () m' => m' = ([0, 0, 0, 0] : List UInt8).At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_memzero_u8_wp ro Γ Ψ _ _ _ _
    ⟨emp, by rw [sep_emp]; exact ⟨[0xde, 0xad, 0xbe, 0xef], rfl, rfl⟩,
      fun m' hm' => by rw [sep_emp] at hm'; exact hm'.symm⟩

#assert_std3 bssl_memzero_u8_wp
#assert_std3 bssl_memzero_u8_ct_frame
#assert_std3 bssl_memzero_u8_ct
#assert_std3 bssl_memzero_u8_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
