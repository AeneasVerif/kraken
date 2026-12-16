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
# FrameCalc V2.9 Functional & DOIT CT Proofs for `bssl_memcpy_u8`

Proves `bssl_memcpy_u8_wp` against `Spec.Crypto.Mem.bsslMemcpyU8Spec` (covering zero-length,
self-alias, disjoint mutable RAM, and disjoint `.rodata` sources), plus `bssl_memcpy_u8_ct_frame`,
`bssl_memcpy_u8_ct` (`Func.IsCTRo`), and `bssl_memcpy_u8_nonvacuous`.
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

private theorem memcpy_loop_core {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {dst src n : BitVec 64} {srcBs dstBs : List UInt8} {R : Mem 64 → Prop}
    {Extra : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hsrcL : srcBs.length = n.toNat) (hdstL : dstBs.length = n.toNat)
    (hm0 : (Eq (dstBs.At dst) ⋆ R) m) (hEx0 : Extra m)
    (hload : ∀ (m' : Mem 64) (i : Nat), (hi : i < n.toNat) →
      (Eq ((srcBs.take i ++ dstBs.drop i).At dst) ⋆ R) m' → Extra m' →
      loadVal (roLoadMem ro.mem m') i8 (src + BitVec.ofNat 64 i) =
        some (srcBs[i]'(by omega)).toBitVec)
    (hExStep : ∀ (m' : Mem 64) (addr : BitVec 64) (v : BitVec 8),
      Extra m' → storeOk m' i8 addr → Extra (storeMem m' i8 addr v))
    (hQ : ∀ m', (Eq (srcBs.At dst) ⋆ R) m' → Q () m') :
    Func.wpRoInd ro Γ Ψ bssl_memcpy_u8_body (dst, src, n, ()) m Q X := by
  unfold Func.wpRoInd bssl_memcpy_u8_body
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) m' =>
    i.toNat ≤ n.toNat ∧ Extra m' ∧
    (Eq ((srcBs.take i.toNat ++ dstBs.drop i.toNat).At dst) ⋆ R) m'
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (i, ()) m' hInv ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    rw [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero]
    refine hJ (0#64, ()) m ⟨Nat.zero_le _, hEx0, ?_⟩
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.drop_zero,
      List.nil_append]; exact hm0
  · rcases hInv with ⟨hile, hEx, hm'⟩
    by_cases hlt : i < n
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hcurL : (srcBs.take i.toNat ++ dstBs.drop i.toNat).length = n.toNat := by
        rw [List.length_append, List.length_take_of_le (by omega), List.length_drop, hdstL]
        omega
      have hld := hload m' i.toNat hiLt hm' hEx
      have hof : BitVec.ofNat 64 i.toNat = i := by simp
      rw [hof] at hld
      obtain ⟨hst, hmSt⟩ := store_byte_off dst (srcBs.take i.toNat ++ dstBs.drop i.toNat)
        n.toNat i.toNat (srcBs[i.toNat]'(by omega)).toBitVec R m' hcurL hiLt n.isLt hm'
      rw [hof] at hst hmSt
      have htl : (srcBs.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
      have hset : (srcBs.take i.toNat ++ dstBs.drop i.toNat).set i.toNat
          (UInt8.ofNat (srcBs[i.toNat]'(by omega)).toBitVec.toNat) =
          srcBs.take (i.toNat + 1) ++ dstBs.drop (i.toNat + 1) := by
        have hb : UInt8.ofNat (srcBs[i.toNat]'(by omega)).toBitVec.toNat =
            srcBs[i.toNat]'(by omega) := by simp
        rw [hb, List.set_eq_take_append_cons_drop, ite_eq_left (by omega),
          List.take_left' htl, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, htl, show i.toNat + 1 - i.toNat = 1 by omega, List.drop_drop,
          List.take_succ_eq_append_getElem (by omega), List.append_assoc]; rfl
      rw [hset] at hmSt
      have hEx' := hExStep m' (dst + i) (srcBs[i.toNat]'(by omega)).toBitVec hEx hst
      have hcmp : BitVec.ult i n = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; exact hiLt
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, i8, i32, i64]
      refine ⟨fun _ => ⟨_, hld, hst, ?_⟩,
        fun hf => by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at hf; cases hf⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2]
      rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      refine ih (i + 1#64, ()) _ hdec ⟨hi1Le, hEx', ?_⟩
      rwa [hi1Eq]
    · have hiEq := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i n = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not]; omega
      dsimp only [Blocks.get, wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, i8, i32, i64]
      refine ⟨fun ht => (by simp only [liftCmp, CmpOp.evalBits, Arg.val, hcmp] at ht; cases ht),
        fun _ => ?_⟩
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2]
      rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
        List.append_nil] at hm'
      exact hQ m' hm'

/-- Unified functional soundness of `bssl_memcpy_u8(dst, src, n)` against
`Spec.Crypto.Mem.bsslMemcpyU8Spec`. -/
public theorem bssl_memcpy_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslMemcpyU8Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_memcpy_u8_body a m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ m Q X hspec
  rcases hspec with ⟨rfl, hQ⟩ | ⟨rfl, hreg, hQ⟩ | ⟨srcBs, R, hsrcL, hm, hread, hQ⟩
  · unfold Func.wpRoInd bssl_memcpy_u8_body
    sym =>
      fsteps_nogrp; ftactic =>
        refine wpRoInd_loop_group (fun k (i, ()) m' => k = 0 ∧ i = 0#64 ∧ m' = m)
          (fun _ _ (i, ()) m' _ ⟨_, hi, hm'⟩ => by subst hi hm'; sym => fsteps)
          (fun J hJ => by
            sym => fsteps; tactic =>
              simp only [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero]
              exact hJ 0 (0#64, ()) m ⟨rfl, rfl, rfl⟩)
  · obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hreg
    obtain ⟨m1, m2, hmu, hmd, rfl, _⟩ := sep_iff.mp hm0
    have hmEq : (Eq (bs.At dst) ⋆ Eq m2) m := sep_iff.mpr ⟨bs.At dst, m2, hmu, hmd, rfl, rfl⟩
    refine memcpy_loop_core (Extra := fun _ => True) hbsL hbsL hmEq trivial
      (fun m' i hiLt hm' _ => by
        rw [List.take_append_drop] at hm'
        exact load_byte_off_ro ro dst bs n.toNat i (Eq m2) m' hbsL hiLt n.isLt hm')
      (fun _ _ _ _ _ => trivial)
      (fun m' hm' => by
        obtain ⟨a1, a2, rfl, _, rfl, rfl⟩ := sep_iff.mp hm'
        rw [hmu]; exact hQ)
  · obtain ⟨dstBs, hdstL, hm0⟩ := region_sep_elim hm
    rcases hread with hRam | ⟨hdisj, R_ro, hro⟩
    · refine memcpy_loop_core (Extra := fun _ => True) hsrcL hdstL hm0 trivial
        (fun m' i hiLt hm' _ => by
          obtain ⟨m1, m2, hu, hd, _, h2⟩ := sep_iff.mp hm'
          obtain ⟨R', hsrc⟩ := hRam m2 h2
          have hmSrc : (Eq (srcBs.At src) ⋆ (R' ⋆ Eq m1)) m' := by
            have h12 : (Eq m1 ⋆ (Eq (srcBs.At src) ⋆ R')) m' :=
              sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hsrc⟩
            fperm h12
          exact load_byte_off_ro ro src srcBs n.toNat i (R' ⋆ Eq m1) m' hsrcL hiLt n.isLt hmSrc)
        (fun _ _ _ _ _ => trivial) hQ
    · refine memcpy_loop_core (Extra := fun m' => m'.inter ro.mem = ∅) hsrcL hdstL hm0 hdisj
        (fun m' i hiLt _ hEx =>
          load_byte_off_ro_mem ro src srcBs n.toNat i R_ro m' hEx hsrcL hiLt n.isLt hro)
        (fun m' addr v hEx hst => storeMem_inter_eq_empty_of_disjoint hEx hst) hQ

/-- Frame-preserving `ObsSem.ct` spec for `bssl_memcpy_u8(dst, src, n)`. -/
public theorem bssl_memcpy_u8_ct_frame (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (dstPtr srcPtr n : BitVec 64) (dstBs srcBs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (tr₀ : LeakTrace)
    (hdstL : dstBs.length = n.toNat) (hsrcL : srcBs.length = n.toNat) (hn : n.toNat < 2 ^ 64)
    (hm : (Eq (dstBs.At dstPtr) ⋆ (Eq (srcBs.At srcPtr) ⋆ R)) m)
    (Q : PostG LeakTrace [])
    (hQ : ∀ m', (Eq (srcBs.At dstPtr) ⋆ (Eq (srcBs.At srcPtr) ⋆ R)) m' →
      Q () m' (tr₀ ++ memcpyLeak dstPtr srcPtr n.toNat)) :
    Func.wpGenRo ro ObsSem.ct Γ Ψ bssl_memcpy_u8_body (dstPtr, srcPtr, n, ()) m tr₀ Q
      (fun _ _ _ _ _ => False) := by
  dsimp only [Func.wpGenRo, bssl_memcpy_u8_body]; rw [wpGenRo_ct_let_eq]
  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]; refine ⟨by decide, ?_⟩
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i8 (srcPtr + BitVec.ofNat 64 k),
     .store i8 (dstPtr + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧
    tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
    (Eq ((srcBs.take i.toNat ++ dstBs.drop i.toNat).At dstPtr) ⋆
      (Eq (srcBs.At srcPtr) ⋆ R)) m'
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
        have hmSrc : (Eq (srcBs.At srcPtr) ⋆
            (Eq ((srcBs.take i.toNat ++ dstBs.drop i.toNat).At dstPtr) ⋆ R)) m' := by fperm hm'
        have hld := load_byte_off_ro ro srcPtr srcBs n.toNat i.toNat _ m' hsrcL hi_lt hn hmSrc
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        rw [hof] at hld
        refine ⟨(srcBs[i.toNat]'(by omega)).toBitVec, hld, ?_⟩
        have hcurL : (srcBs.take i.toNat ++ dstBs.drop i.toNat).length = n.toNat := by
          simp [List.length_take_of_le (by omega : i.toNat ≤ srcBs.length),
            List.length_drop, hdstL]; omega
        obtain ⟨hs, hm_st⟩ := store_byte_off dstPtr (srcBs.take i.toNat ++ dstBs.drop i.toNat)
          n.toNat i.toNat (srcBs[i.toNat]'(by omega)).toBitVec (Eq (srcBs.At srcPtr) ⋆ R) m'
          hcurL hi_lt hn hm'
        rw [hof] at hs hm_st; refine ⟨hs, ?_⟩
        have htl : (srcBs.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
        have hset : (srcBs.take i.toNat ++ dstBs.drop i.toNat).set i.toNat
            (UInt8.ofNat (srcBs[i.toNat]'(by omega)).toBitVec.toNat) =
            srcBs.take (i.toNat + 1) ++ dstBs.drop (i.toNat + 1) := by
          have hb : UInt8.ofNat (srcBs[i.toNat]'(by omega)).toBitVec.toNat =
              srcBs[i.toNat]'(by omega) := by simp
          rw [hb, List.set_eq_take_append_cons_drop, ite_eq_left (by omega),
            List.take_left' htl, List.drop_append,
            List.drop_eq_nil_of_le (by omega), List.nil_append, htl,
            show i.toNat + 1 - i.toNat = 1 by omega, List.drop_drop,
            List.take_succ_eq_append_getElem (by omega), List.append_assoc]; rfl
        rw [hset] at hm_st
        have hi1 := bv64_add_sext1_toNat hi_lt
        refine ih (n.toNat - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, by rw [hi1], ?_, ?_⟩
        · rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
        · rwa [hi1]
      · intro hge; have hieq : i.toNat = n.toNat := by have := bv_ult_false_le hge; omega
        rw [hge]; rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega),
          List.append_nil] at hm'
        simpa [memcpyLeak, stepEv, hieq, List.append_assoc] using hQ m' hm'
  dsimp only [vals, Arg.val]
  exact hJ n.toNat (BitVec.signExtend 64 (0 : BitVec 32), ()) m tr₀
    ⟨Nat.zero_le _, rfl, by simp, by simpa using hm⟩

/-- `bssl_memcpy_u8(dst, src, n)` satisfies `Func.IsCTRo`: trace depends ONLY on `(dst, src, n)`. -/
public theorem bssl_memcpy_u8_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ bssl_memcpy_u8_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64)
      (Sec := List UInt8 × List UInt8 × Mem 64)
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.1.length = pub.2.2.toNat ∧ sec.2.1.length = pub.2.2.toNat ∧
        pub.2.2.toNat < 2 ^ 64 ∧
        (Eq (sec.1.At pub.1) ⋆ (Eq (sec.2.1.At pub.2.1) ⋆ fun _ => True)) sec.2.2)
      (fun pub => memcpyLeak pub.1 pub.2.1 pub.2.2.toNat) :=
  fun ⟨d, s, n⟩ ⟨dB, sB, m⟩ tr₀ ⟨hd, hs, hn, hm⟩ =>
    bssl_memcpy_u8_ct_frame ro Γ Ψ d s n dB sB (fun _ => True) m tr₀ hd hs hn hm _ (fun _ _ => rfl)

/-- Non-vacuous witness: `bssl_memcpy_u8` copies `[0xca, 0xfe]` from `0x30000` to `0x20000`. -/
public theorem bssl_memcpy_u8_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (m : Mem 64)
    (hm : (Eq (([0, 0] : List UInt8).At 0x20000#64) ⋆
      Eq (([0xca, 0xfe] : List UInt8).At 0x30000#64)) m) :
    Func.wpRoInd ro Γ Ψ bssl_memcpy_u8_body (0x20000#64, 0x30000#64, 2#64, ()) m
      (fun () m' => (Eq (([0xca, 0xfe] : List UInt8).At 0x20000#64) ⋆
        Eq (([0xca, 0xfe] : List UInt8).At 0x30000#64)) m') (fun _ _ _ _ => False) := by
  refine bssl_memcpy_u8_wp ro Γ Ψ _ _ _ _ (Or.inr (Or.inr ⟨[0xca, 0xfe],
    Eq (([0xca, 0xfe] : List UInt8).At 0x30000#64), rfl,
    sep_mono (fun _ h => h ▸ ⟨[0, 0], rfl, rfl⟩) hm,
    Or.inl (fun _ hmr => ⟨emp, by rw [sep_emp]; exact hmr⟩), fun _ h => h⟩))

#assert_std3 bssl_memcpy_u8_wp
#assert_std3 bssl_memcpy_u8_ct_frame
#assert_std3 bssl_memcpy_u8_ct
#assert_std3 bssl_memcpy_u8_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
