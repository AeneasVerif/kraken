/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `keccak_finalize`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bv64_fin_lane_shift (pos : Nat) (hpos : pos < 200) :
    (BitVec.ofNat 64 pos >>> ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)) *
        (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (pos / 8)) ∧
    (BitVec.setWidth 64 (BitVec.setWidth 32
      ((BitVec.ofNat 64 pos &&& (7 : BitVec 64)) <<<
        ((BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64)))).toNat % 64 =
      (pos % 8) * 8 := by
  have hs3 : (BitVec.signExtend 64 (3 : BitVec 32)).toNat % 64 = 3 := rfl
  rw [hs3]
  have h1 : BitVec.ofNat 64 pos >>> 3 = BitVec.ofNat 64 (pos / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pos / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  have h2 : BitVec.ofNat 64 (pos / 8) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (pos / 8)) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pos / 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (pos / 8) < 2 ^ 64), Nat.mul_comm]
  have hand : BitVec.ofNat 64 pos &&& (7 : BitVec 64) = BitVec.ofNat 64 (pos % 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
      show ((7 : BitVec 64)).toNat = 7 from rfl,
      Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), show (7 : Nat) = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : pos % 8 < 2 ^ 64)]
  have hsh : BitVec.ofNat 64 (pos % 8) <<< 3 = BitVec.ofNat 64 ((pos % 8) * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : pos % 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 64)]
    omega
  refine ⟨by rw [h1, h2], ?_⟩
  rw [hand, hsh, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pos % 8) * 8 < 64)]

/-- WP soundness proof for `keccak_finalize` against `keccakFinalizeSpec`. -/
public theorem keccak_finalize_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hF : Γ.Has "bssl_keccak_f1600" (bsslKeccakF1600Spec ro)) :
    ∀ xs m Q X, keccakFinalizeSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ keccak_finalize_body xs m Q X := by
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X ⟨cfg, acc, R, hcfg, hro, hdisj, hm, hQ⟩
  obtain ⟨hcfg5, hrPos, hrLe, _, _⟩ := keccakConfigValid_props hcfg
  let rate := keccakRateBytes cfg
  let off := acc.length % rate
  have hoffLt : off < rate := Nat.mod_lt _ hrPos
  let st0 := keccakStreamAbsorbState rate acc
  have hst0L : st0.length = 25 := keccakStreamAbsorbState_length rate acc
  let Meta : Mem 64 → Prop :=
    cell (t := i32) (ctxPtr + 200#64) (BitVec.ofNat 32 cfg) ⋆
    cell (t := i32) (ctxPtr + 204#64) 0#32 ⋆
    cell64 (ctxPtr + 208#64) (BitVec.ofNat 64 (keccakReqOutLen cfg)) ⋆
    cell64 (ctxPtr + 216#64) (BitVec.ofNat 64 rate) ⋆
    cell64 (ctxPtr + 224#64) (BitVec.ofNat 64 off) ⋆
    cell64 (ctxPtr + 232#64) 0#64 ⋆ R
  have hm0 : (array64 ctxPtr st0 ⋆ Meta) m := by
    dsimp only [BsslKeccakAbsorbCtxMem, BsslKeccakCtxRawMem] at hm
    dsimp only [Meta, st0, rate, off]; fperm hm
  unfold Func.wpRoInd keccak_finalize_body
  let InvTerm : Tup Val [i64] → Mem 64 → Prop := fun (term, ()) ml =>
    ml = m ∧ term = BitVec.ofNat 64 (keccakDomainSep cfg).toNat
  refine wpRoInd_group1 (ts := [i64]) InvTerm (fun J hJ => ?_) (fun _ xs ml hI => ?_)
  · have hldCfg := load_cell_ro ro (t := i32) (a := ctxPtr + 200#64) (v := BitVec.ofNat 32 cfg)
      (by decide) (by dsimp only [Meta] at hm0; fperm hm0)
    dsimp only [wpRoInd, Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, liftCmp,
      CmpOp.evalBits, i32, i64]
    refine ⟨_, hldCfg, ?_⟩
    by_cases hc3 : cfg = 3
    · subst hc3
      refine ⟨fun _ => hJ (31#64, ()) m ⟨rfl, rfl⟩,
        fun hf => False.elim (by cases hf)⟩
    · have hne3 : BitVec.ofNat 32 cfg ≠ 3#32 := by
        intro h; have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : cfg < 2 ^ 32)] at this; exact hc3 this
      refine ⟨fun ht => absurd (of_decide_eq_true ht) hne3, fun _ => ?_⟩
      refine ⟨_, hldCfg, ?_⟩
      by_cases hc4 : cfg = 4
      · subst hc4
        refine ⟨fun _ => hJ (31#64, ()) m ⟨rfl, rfl⟩,
          fun hf => False.elim (by cases hf)⟩
      · have hne4 : BitVec.ofNat 32 cfg ≠ 4#32 := by
          intro h; have := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : cfg < 2 ^ 32)] at this; exact hc4 this
        refine ⟨fun ht => absurd (of_decide_eq_true ht) hne4, fun _ => ?_⟩
        have hdom6 : keccakDomainSep cfg = 0x06 := by
          unfold keccakDomainSep
          simp [show (cfg == 3) = false by simp [beq_eq_false_iff_ne, hc3],
                show (cfg == 4) = false by simp [beq_eq_false_iff_ne, hc4]]
        exact hJ (6#64, ()) m ⟨rfl, by rw [hdom6]; rfl⟩
  · rcases xs with ⟨term, ⟨⟩⟩
    rcases hI with ⟨rfl, rfl⟩
    have hldOff := load_cell64_ro ro (a := ctxPtr + 224#64) (v := BitVec.ofNat 64 off)
      (by dsimp only [Meta] at hm0; fperm hm0)
    obtain ⟨hmul0, hsh0⟩ := bv64_fin_lane_shift off (by omega)
    have hldSt0 := load_array64_at ro (off / 8) (by rw [hst0L]; omega) hm0
    let v1 := st0[off / 8]'(by rw [hst0L]; omega) ^^^
      (BitVec.ofNat 64 (keccakDomainSep cfg).toNat <<< (off % 8 * 8))
    obtain ⟨hst1, hm1⟩ := store_array64_at (off / 8) v1 (by rw [hst0L]; omega) hm0
    have hdisj1 : (storeMem ml i64 (ctxPtr + BitVec.ofNat 64 (8 * (off / 8))) v1).inter ro.mem =
        ∅ := storeMem_inter_eq_empty_of_disjoint hdisj hst1
    have hst1_eq : st0.set (off / 8) v1 = keccakXorByteAt st0 off (keccakDomainSep cfg) := by
      simp only [keccakXorByteAt, v1]
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hst0L]; omega)]; rfl
    rw [hst1_eq] at hm1
    let st1 := keccakXorByteAt st0 off (keccakDomainSep cfg)
    have hst1L : st1.length = 25 := by rw [keccakXorByteAt_length, hst0L]
    have hldRate := load_cell64_ro ro (a := ctxPtr + 216#64) (v := BitVec.ofNat 64 rate)
      (by dsimp only [Meta] at hm1; fperm hm1)
    have hrm1 : BitVec.ofNat 64 rate - (1 : BitVec 64) = BitVec.ofNat 64 (rate - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt
        (by omega : rate < 2 ^ 64)]; omega)]
      simp [Nat.mod_eq_of_lt (by omega : rate < 2 ^ 64), Nat.mod_eq_of_lt
        (by omega : rate - 1 < 2 ^ 64)]
    obtain ⟨hmul1, hsh1⟩ := bv64_fin_lane_shift (rate - 1) (by omega)
    have hldSt1 := load_array64_at ro ((rate - 1) / 8) (by rw [hst1L]; omega) hm1
    let v2 := st1[(rate - 1) / 8]'(by rw [hst1L]; omega) ^^^
      ((128 : BitVec 64) <<< ((rate - 1) % 8 * 8))
    obtain ⟨hst2, hm2⟩ := store_array64_at ((rate - 1) / 8) v2 (by rw [hst1L]; omega) hm1
    have hdisj2 : (storeMem _ i64 (ctxPtr + BitVec.ofNat 64 (8 * ((rate -
      1) / 8))) v2).inter ro.mem =
        ∅ := storeMem_inter_eq_empty_of_disjoint hdisj1 hst2
    have hst2_eq : st1.set ((rate - 1) / 8) v2 = keccakXorByteAt st1 (rate - 1) 0x80 := by
      simp only [keccakXorByteAt, v2]
      congr 2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hst1L]; omega)]; rfl
    rw [hst2_eq] at hm2
    let st2 := keccakXorByteAt st1 (rate - 1) 0x80
    have hst2L : st2.length = 25 := by rw [keccakXorByteAt_length, hst1L]
    dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
    refine ⟨_, hldOff, ?_⟩
    rw [hmul0]
    refine ⟨_, hldSt0, ?_⟩
    rw [hsh0]
    refine ⟨hst1, ?_⟩
    refine ⟨_, hldRate, ?_⟩
    rw [hrm1, hmul1]
    refine ⟨_, hldSt1, ?_⟩
    rw [hsh1]
    refine ⟨hst2, ?_⟩
    have hp0 : ctxPtr + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = ctxPtr := by
      simp [show (0 : BitVec 32) = 0#32 from rfl, bv64_signExtend_zero]
    rw [hp0]
    refine ⟨_, _, hF _ _ _ _ ⟨st2, Meta, hst2L, hro, hdisj2, hm2, fun m' hm' hdisj' => ?_⟩,
      fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩
    have hfinEq : keccakF1600Bv st2 = keccakFinalizeState cfg acc := rfl
    rw [hfinEq] at hm'
    refine hQ m' ?_ hdisj'
    dsimp only [BsslKeccakCtxRawMem, Meta, rate, off] at hm' ⊢
    fperm hm'

#assert_std3 keccak_finalize_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
