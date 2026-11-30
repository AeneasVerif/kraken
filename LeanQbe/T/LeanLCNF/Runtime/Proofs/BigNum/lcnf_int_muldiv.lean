/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_muldiv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2eHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_addsub_cmp_cases
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_muldiv_divmod
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation

/-!
# FrameCalc Proof for `lcnf_int_muldiv` (`Runtime.Proofs.BigNum.lcnf_int_muldiv`)

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem intMulDivRes_ediv_zero (a : Int) : intMulDivRes 7 a 0 = 0 := by
  rcases a with ⟨_ | m⟩ | ⟨m⟩ <;> simp [intMulDivRes, Int.ediv]

private theorem intMulDivRes_tdiv_zero (a : Int) : intMulDivRes 14 a 0 = 0 := by
  rcases a with ⟨_ | m⟩ | ⟨m⟩ <;> simp [intMulDivRes, Int.tdiv]

private theorem intMulDivRes_emod_zero (a : Int) : intMulDivRes 8 a 0 = a := by
  rcases a with ⟨_ | m⟩ | ⟨m⟩ <;> simp [intMulDivRes, Int.emod]
  simp [Int.subNatNat]

private theorem intMulDivRes_tmod_zero (a : Int) : intMulDivRes 15 a 0 = a := by
  rcases a with ⟨_ | m⟩ | ⟨m⟩ <;> simp [intMulDivRes, Int.tmod, Int.negSucc_eq]

private theorem l2e_int_mul_neg_iff {a b : Int} (_ha : a ≠ 0) (_hb : b ≠ 0) :
    (a * b < 0) ↔ ¬((a < 0) = (b < 0)) := by
  by_cases ha0 : a < 0 <;> by_cases hb0 : b < 0
  · have : 0 < a * b := Int.mul_pos_of_neg_of_neg ha0 hb0
    simp [ha0, hb0]; omega
  · have hb_pos : 0 < b := by omega
    have : a * b < 0 := Int.mul_neg_of_neg_of_pos ha0 hb_pos
    simp [ha0, hb0]; omega
  · have ha_pos : 0 < a := by omega
    have : a * b < 0 := Int.mul_neg_of_pos_of_neg ha_pos hb0
    simp [ha0, hb0]; omega
  · have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have : 0 < a * b := Int.mul_pos ha_pos hb_pos
    simp [ha0, hb0]; omega

private theorem muldiv_bv64_mul8 {n : Nat} (hn : n < 2 ^ 60) :
    (8 : BitVec 64) * BitVec.ofNat 64 n = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (BitVec.toNat (8 : BitVec 64) * (n % 2 ^ 64)) % 2 ^ 64 = (8 * n) % 2 ^ 64
  rw [show BitVec.toNat (8 : BitVec 64) = 8 by decide, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem muldiv_bv64_add {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem muldiv_mul_call_ret {Γ : Env}
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt op scr : BitVec 64}
    {st : RtC0State} {scrLimbs sA' sB' sRest : List (BitVec 64)} {objs : List LcnfObj}
    {aVal bVal : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hk : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      intRep res (intMulDivRes op.toNat aVal bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m')
    (hop6 : op.toNat = 6)
    (ha_pos : 0 < limbLenNat aVal.natAbs) (hb_pos : 0 < limbLenNat bVal.natAbs)
    (hna_lt : limbLenNat aVal.natAbs < 2 ^ 60) (hnb_lt : limbLenNat bVal.natAbs < 2 ^ 60)
    (hsA'_len : sA'.length = limbLenNat aVal.natAbs) (hsA'_val : limbsVal sA' = aVal.natAbs)
    (hsB'_len : sB'.length = limbLenNat bVal.natAbs) (hsB'_val : limbsVal sB' = bVal.natAbs)
    (hscr_eq : sA'.length + sB'.length + sRest.length = scrLimbs.length)
    (hle_rest : limbLenNat aVal.natAbs + limbLenNat bVal.natAbs ≤ sRest.length)
    (hz_max : limbLenNat (intMulDivRes op.toNat aVal bVal).natAbs ≤ mpzMaxLimbs)
    (halloc : (intMulDivRes op.toNat aVal bVal < -(2 ^ 62 : Int) ∨
        (2 ^ 62 : Int) ≤ intMulDivRes op.toNat aVal bVal) →
      canAllocBytes st (16 + 8 * limbLenNat (intMulDivRes op.toNat aVal bVal).natAbs))
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)) sB' ⋆
      array64 (scr + BitVec.ofNat 64
        (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))) sRest ⋆
      lcnfHeap objs ⋆ R) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal.natAbs)),
       Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
       Arg.var (BitVec.ofNat 64 (limbLenNat bVal.natAbs)),
       Arg.var (scr + BitVec.ofNat 64
         (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))), ())
      fun p_27 =>
      .let_ ⟨OpCode.xor i64,
          (Arg.var (if aVal < 0 then 1#64 else 0#64),
           Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p_28 =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
        (Arg.var rt, Arg.var p_28.fst,
         Arg.var (scr + BitVec.ofNat 64
           (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))),
         Arg.var p_27.fst, ())
        fun p => .ret (Arg.var p.fst, ())) m := by
  let na := limbLenNat aVal.natAbs
  let nb := limbLenNat bVal.natAbs
  have hna_bv : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hna_lt (by decide))]
  have hnb_bv : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnb_lt (by decide))]
  have hmMul : (array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sRest ⋆
      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
       cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
       lcnfHeap objs ⋆ R)) m := by
    framecalc
  have hleA : (BitVec.ofNat 64 na).toNat ≤ sA'.length := by
    rw [hna_bv, hsA'_len]; exact Nat.le_refl _
  have hleB : (BitVec.ofNat 64 nb).toNat ≤ sB'.length := by
    rw [hnb_bv, hsB'_len]; exact Nat.le_refl _
  have hleR : (BitVec.ofNat 64 na).toNat + (BitVec.ofNat 64 nb).toNat ≤ sRest.length := by
    rw [hna_bv, hnb_bv]; exact hle_rest
  have hltR : (BitVec.ofNat 64 na).toNat + (BitVec.ofNat 64 nb).toNat < 2 ^ 64 := by
    rw [hna_bv, hnb_bv]; exact Nat.lt_trans (Nat.add_lt_add hna_lt hnb_lt) (by decide)
  apply l2e_bn_mul_call_wp hMul hleA hleB hleR hltR hmMul
  intro sRest' m1 prod tn1 hsRest'_len htn_le hsRest'_val hm1
  dsimp only [prod, tn1] at htn_le hsRest'_val ⊢
  have hz_eq : intMulDivRes op.toNat aVal bVal = aVal * bVal := by simp [intMulDivRes, hop6]
  have htakeA : sA'.take na = sA' :=
    List.take_of_length_le (by rw [hsA'_len]; exact Nat.le_refl _)
  have htakeB : sB'.take nb = sB' :=
    List.take_of_length_le (by rw [hsB'_len]; exact Nat.le_refl _)
  rw [hna_bv, hnb_bv, htakeA, htakeB, hsA'_val, hsB'_val, ← Int.natAbs_mul, ← hz_eq]
    at htn_le hsRest'_val ⊢
  let z := intMulDivRes op.toNat aVal bVal
  let tn := limbLenNat z.natAbs
  have htn_max : tn ≤ mpzMaxLimbs := hz_max
  have htn_lt : tn < 2 ^ 60 := by unfold mpzMaxLimbs at htn_max; omega
  have htrim : trimLenLoop sRest' tn = tn :=
    l2e_trimLenLoop_of_le (by rw [hsRest'_len]; exact htn_le) (by rw [hsRest'_val])
  have ha_nz : aVal ≠ 0 := by
    intro h0; have : limbLenNat aVal.natAbs = 0 := by simp [h0, limbLenNat]
    omega
  have hb_nz : bVal ≠ 0 := by
    intro h0; have : limbLenNat bVal.natAbs = 0 := by simp [h0, limbLenNat]
    omega
  have hneg_iff : z < 0 ↔ ¬((aVal < 0) = (bVal < 0)) := by
    dsimp only [z]; rw [hz_eq]; exact l2e_int_mul_neg_iff ha_nz hb_nz
  have hz_nz : 0 < z.natAbs := by
    dsimp only [z]; rw [hz_eq, Int.natAbs_mul]
    exact Nat.mul_pos (Int.natAbs_pos.mpr ha_nz) (Int.natAbs_pos.mpr hb_nz)
  have hval : (if tn = 0 then (0 : Int)
      else if (if aVal < 0 then 1#64 else 0#64) ^^^
          (if bVal < 0 then 1#64 else 0#64) = 0#64
        then (limbsVal (sRest'.take tn) : Int)
      else -(limbsVal (sRest'.take tn) : Int)) = z := by
    have htn_pos : tn ≠ 0 := by have := limbLenNat_pos_iff.mpr hz_nz; omega
    rw [hsRest'_val, l2e_muldiv_xor_bits]
    simp only [htn_pos, ↓reduceIte]
    by_cases hneg : z < 0
    · simp [hneg_iff.mp hneg]; omega
    · have heq : (aVal < 0) = (bVal < 0) :=
        Classical.byContradiction fun hne => hneg (hneg_iff.mpr hne)
      simp [heq]; omega
  have halloc' : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * tn) :=
    halloc
  have hmOut : (rtC0Inv rt st ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sRest' ⋆ lcnfHeap objs ⋆
      (cell64 (rt + 33672#64) scr ⋆
       cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
       array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆ R)) m1 := by
    framecalc
  sym =>
    fsteps_nogrp
    · tactic =>
        apply addsub_call_from_limbs_ret hIntFromLimbs htn_lt
          (by rw [hsRest'_len]; exact htn_le) htn_max hwf.1 htrim hval halloc' hmOut
        intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
        exact muldiv_finish_hk hwf hk hsA'_len hsB'_len
          (by rw [hsRest'_len]; exact hscr_eq) hpm hrem hb' hrep' hpres' (by framecalc)

private theorem muldiv_divmod_group_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    {Q : Post [i64]} {X : XPost} {rt op scr : BitVec 64}
    {st : RtC0State} {scrLimbs sA' sB' sRest : List (BitVec 64)} {objs : List LcnfObj}
    {aVal bVal : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hk : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      intRep res (intMulDivRes op.toNat aVal bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m')
    (hb_pos : 0 < limbLenNat bVal.natAbs)
    (hna_lt : limbLenNat aVal.natAbs < 2 ^ 60) (hnb_lt : limbLenNat bVal.natAbs < 2 ^ 60)
    (hop_div : op.toNat ∈ [7, 8, 14, 15])
    (hsA'_len : sA'.length = limbLenNat aVal.natAbs) (hsA'_val : limbsVal sA' = aVal.natAbs)
    (hsB'_len : sB'.length = limbLenNat bVal.natAbs) (hsB'_val : limbsVal sB' = bVal.natAbs)
    (hscr_eq : sA'.length + sB'.length + sRest.length = scrLimbs.length)
    (hle_need : 2 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs) +
      max (limbLenNat aVal.natAbs) (limbLenNat bVal.natAbs) + 2 ≤ scrLimbs.length)
    (hz_max : limbLenNat (intMulDivRes op.toNat aVal bVal).natAbs ≤ mpzMaxLimbs)
    (halloc : (intMulDivRes op.toNat aVal bVal < -(2 ^ 62 : Int) ∨
        (2 ^ 62 : Int) ≤ intMulDivRes op.toNat aVal bVal) →
      canAllocBytes st (16 + 8 * limbLenNat (intMulDivRes op.toNat aVal bVal).natAbs))
    (hm : (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)) sB' ⋆
      array64 (scr + BitVec.ofNat 64
        (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))) sRest ⋆
      lcnfHeap objs ⋆ R) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _Js => Blocks.cons (fun p_30 =>
        .let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 14, ())⟩ fun p_31 =>
        .jnz (Arg.var p_31.fst)
          (.group (sig := [[i64]])
            (fun _Js => Blocks.cons (fun p_32 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                (Arg.var rt, Arg.var p_32.fst,
                 Arg.var (scr + BitVec.ofNat 64
                   (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))),
                 Arg.var p_30.fst, ())
                fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.eq i64, (Arg.var p_30.fst, Arg.imm 0, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
              (.let_ ⟨OpCode.xor i64,
                  (Arg.var (if aVal < 0 then 1#64 else 0#64),
                   Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
              .jump Js.fst (Arg.var p.fst, ())))
          (.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 15, ())⟩ fun p_32 =>
          .jnz (Arg.var p_32.fst)
            (.group (sig := [[i64]])
              (fun _Js => Blocks.cons (fun p_33 =>
                .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                  (Arg.var rt, Arg.var p_33.fst,
                   Arg.var (scr + BitVec.ofNat 64
                     (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                     BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
                   Arg.var p_30.snd.fst, ())
                  fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.eq i64, (Arg.var p_30.snd.fst, Arg.imm 0, ())⟩ fun p =>
              .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
                (.jump Js.fst (Arg.var (if aVal < 0 then 1#64 else 0#64), ())))
            (.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 7, ())⟩ fun p_33 =>
            .jnz (Arg.var p_33.fst)
              (.group (sig := [[]])
                (fun _Js => Blocks.cons (fun _p_34 =>
                  .group (sig := [[i64]])
                    (fun _Js => Blocks.cons (fun p_35 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                        (Arg.var rt, Arg.var p_35.fst,
                         Arg.var (scr + BitVec.ofNat 64
                           (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))),
                         Arg.var p_30.fst, ())
                        fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
                    fun Js =>
                    .let_ ⟨OpCode.eq i64, (Arg.var p_30.fst, Arg.imm 0, ())⟩ fun p =>
                    .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
                      (.let_ ⟨OpCode.xor i64,
                          (Arg.var (if aVal < 0 then 1#64 else 0#64),
                           Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
                      .jump Js.fst (Arg.var p.fst, ()))) Blocks.nil)
                fun Js =>
                .let_ ⟨OpCode.ne i64,
                    (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.imm 0, ())⟩ fun p_34 =>
                .jnz (Arg.var p_34.fst)
                  (.let_ ⟨OpCode.ne i64, (Arg.var p_30.snd.fst, Arg.imm 0, ())⟩ fun p_35 =>
                  .jnz (Arg.var p_35.fst)
                    (.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                      (Arg.var (scr + BitVec.ofNat 64
                         (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))),
                       Arg.var p_30.fst,
                       Arg.var (scr + BitVec.ofNat 64
                         (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                         BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs) +
                         BitVec.ofNat 64 (8 * limbLenNat bVal.natAbs)), ())
                      fun p_36 =>
                      .let_ ⟨OpCode.xor i64,
                          (Arg.var (if aVal < 0 then 1#64 else 0#64),
                           Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p_37 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                        (Arg.var rt, Arg.var p_37.fst,
                         Arg.var (scr + BitVec.ofNat 64
                           (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                           BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs) +
                           BitVec.ofNat 64 (8 * limbLenNat bVal.natAbs)),
                         Arg.var p_36.fst, ())
                        fun p => .ret (Arg.var p.fst, ()))
                    (.jump Js.fst ()))
                  (.jump Js.fst ()))
              (.group (sig := [[]])
                (fun _Js => Blocks.cons (fun _p_34 =>
                  .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                    (Arg.var rt, Arg.imm 0,
                     Arg.var (scr + BitVec.ofNat 64
                       (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                       BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
                     Arg.var p_30.snd.fst, ())
                    fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
                fun Js =>
                .let_ ⟨OpCode.eq i64,
                    (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.imm 0, ())⟩ fun p_34 =>
                .jnz (Arg.var p_34.fst) (.jump Js.fst ())
                  (.let_ ⟨OpCode.eq i64, (Arg.var p_30.snd.fst, Arg.imm 0, ())⟩ fun p_35 =>
                  .jnz (Arg.var p_35.fst) (.jump Js.fst ())
                    (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                      (Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
                       Arg.var (BitVec.ofNat 64 (limbLenNat bVal.natAbs)),
                       Arg.var (scr + BitVec.ofNat 64
                         (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                         BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
                       Arg.var p_30.snd.fst,
                       Arg.var (scr + BitVec.ofNat 64
                         (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                         BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs) +
                         BitVec.ofNat 64 (8 * limbLenNat bVal.natAbs)), ())
                      fun p_36 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                        (Arg.var rt, Arg.imm 0,
                         Arg.var (scr + BitVec.ofNat 64
                           (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                           BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs) +
                           BitVec.ofNat 64 (8 * limbLenNat bVal.natAbs)),
                         Arg.var p_36.fst, ())
                        fun p => .ret (Arg.var p.fst, ()))))))) Blocks.nil)
      fun Js =>
      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
        (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal.natAbs)),
         Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
         Arg.var (BitVec.ofNat 64 (limbLenNat bVal.natAbs)), ())
        fun p =>
        .let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_1 =>
        .let_ ⟨OpCode.slt i64, (Arg.var p.fst, Arg.var p_1.fst, ())⟩ fun p_2 =>
        .jnz (Arg.var p_2.fst)
          (.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var (scr + BitVec.ofNat 64
               (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
               BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
             Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal.natAbs)), ())
            fun _ => .jump Js.fst
              (Arg.imm 0, Arg.var (BitVec.ofNat 64 (limbLenNat aVal.natAbs)), ()))
          (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
            (Arg.var scr, Arg.var (BitVec.ofNat 64 (limbLenNat aVal.natAbs)),
             Arg.var (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
             Arg.var (BitVec.ofNat 64 (limbLenNat bVal.natAbs)),
             Arg.var (scr + BitVec.ofNat 64
               (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))),
             Arg.var (scr + BitVec.ofNat 64
               (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
               BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)), ())
            fun _ =>
            .call (as := [i64, i64]) (bs := [i64]) "bn_trim"
              (Arg.var (scr + BitVec.ofNat 64
                 (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs))),
               Arg.var (BitVec.ofNat 64 (limbLenNat aVal.natAbs)), ())
              fun p_q =>
              .call (as := [i64, i64]) (bs := [i64]) "bn_trim"
                (Arg.var (scr + BitVec.ofNat 64
                   (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)) +
                   BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)),
                 Arg.var (BitVec.ofNat 64 (limbLenNat bVal.natAbs)), ())
                fun p_r => .jump Js.fst (Arg.var p_q.fst, Arg.var p_r.fst, ()))) m := by
  let na := limbLenNat aVal.natAbs
  let nb := limbLenNat bVal.natAbs
  have hna_max' : na < 2 ^ 60 := hna_lt
  have hnb_max' : nb < 2 ^ 60 := hnb_lt
  let bufQ := scr + BitVec.ofNat 64 (8 * (na + nb))
  let bufR := bufQ + BitVec.ofNat 64 (8 * na)
  let bufOut := bufR + BitVec.ofNat 64 (8 * nb)
  let sQ := sRest.take na
  let sR := (sRest.drop na).take nb
  let sOut := sRest.drop (na + nb)
  have hna_nb_le : na + nb ≤ sRest.length := by
    have : sA'.length = na := hsA'_len
    have : sB'.length = nb := hsB'_len
    omega
  have hsQ_len : sQ.length = na := by simp [sQ]; omega
  have hsR_len : sR.length = nb := by simp [sR]; omega
  have hsOut_len : sOut.length = sRest.length - (na + nb) := by simp [sOut]
  have hsOut_le : max na nb + 2 ≤ sOut.length := by
    have : sA'.length = na := hsA'_len
    have : sB'.length = nb := hsB'_len
    omega
  have hbufOut_eq : bufOut = bufQ + BitVec.ofNat 64 (8 * (na + nb)) := by
    simp only [bufOut, bufR, BitVec.add_assoc]
    congr 1; rw [Nat.mul_add]; exact muldiv_bv64_add (by omega) (by omega)
  have hsplit := array64_split3 bufQ sRest na nb hna_nb_le
  have hm_split : (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 bufQ sQ ⋆ array64 bufR sR ⋆
      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
       cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
       array64 bufOut sOut ⋆ lcnfHeap objs ⋆ R)) m := by
    rw [hsplit] at hm
    rw [hbufOut_eq]
    framecalc
  have hb_nz : bVal ≠ 0 := by
    intro h0; have : nb = 0 := by simp [nb, h0, limbLenNat]
    omega
  apply wp_join_group (fun qr m' =>
    ∃ qLen rLen sQ' sR',
      let qNat := aVal.natAbs / bVal.natAbs
      let rNat := aVal.natAbs % bVal.natAbs
      qr = (BitVec.ofNat 64 qLen, BitVec.ofNat 64 rLen, ()) ∧
      qLen = limbLenNat qNat ∧ rLen = limbLenNat rNat ∧
      qLen ≤ na ∧ rLen ≤ nb ∧
      trimLenLoop sQ' qLen = qLen ∧ limbsVal (sQ'.take qLen) = qNat ∧
      trimLenLoop sR' rLen = rLen ∧ limbsVal (sR'.take rLen) = rNat ∧
      sQ'.length = na ∧ sR'.length = nb ∧
      (rtC0Inv rt st ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 bufQ sQ' ⋆ array64 bufR sR' ⋆ array64 bufOut sOut ⋆ lcnfHeap objs ⋆
        (cell64 (rt + 33672#64) scr ⋆
         cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
         array64 scr sA' ⋆ R)) m')
  · intro _ qr m_j ⟨qLen, rLen, sQ', sR', hqr, hq_len_eq, hr_len_eq, hq_le, hr_le,
      hq_trim, hq_val, hr_trim, hr_val, hsQ'_len, hsR'_len, hm_j⟩
    rw [hqr]
    apply muldiv_divmod_post_wp hIntFromLimbs hAddOne hSub hb_nz hop_div hna_max' hnb_max'
      hq_le hr_le hq_len_eq hr_len_eq hq_trim hq_val hr_trim hr_val
      hsB'_len hsB'_val hsQ'_len hsR'_len hsOut_le hwf.1 hz_max halloc hm_j
    intro res st' objs' sQ'' sR'' sOut'' m' hpm hrem hb' hrep' hpres'
      hsQ''_len hsR''_len hsOut''_len hm'
    have hjoin := array64_join3 bufQ sQ'' sR'' sOut'' na nb hsQ''_len hsR''_len
    have hm'_rest : (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 bufQ (sQ'' ++ sR'' ++ sOut'') ⋆ lcnfHeap objs' ⋆ R) m' := by
      rw [← hjoin, ← hbufOut_eq]
      framecalc
    exact muldiv_finish_hk hwf hk hsA'_len hsB'_len
      (by simp only [List.length_append]; omega) hpm hrem hb' hrep' hpres' hm'_rest
  · intro _ hJ
    apply muldiv_divmod_compute_wp hCmp hCopy hDivMod hTrim _ hb_pos hb_nz hna_max' hnb_max'
      rfl rfl hsA'_len hsA'_val hsB'_len hsB'_val hsQ_len hsR_len hm_split
    intro qLen rLen sQ' sR' m' qNat rNat hq_len hr_len hq_le hr_le hq_trim hq_val
      hr_trim hr_val hsQ'_len hsR'_len hm'
    exact hJ _ _ ⟨qLen, rLen, sQ', sR', rfl, hq_len, hr_len, hq_le, hr_le, hq_trim, hq_val,
      hr_trim, hr_val, hsQ'_len, hsR'_len, by framecalc⟩

public theorem lcnf_int_muldiv_wp (Γ : Env)
    (hIntLen : Γ.Has "bn_int_len" bnIntLenSpec)
    (hReqScr : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoadInt : Γ.Has "bn_load_int" bnLoadIntSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) :
    ∀ xs m Q X, lcnfIntMulDivSpec xs m Q X → Func.wp Γ lcnf_int_muldiv.body xs m Q X := by
  unfold lcnfIntMulDivSpec Func.wp
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X
    ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, haRep, hbRep, hop,
      hscrLen, htn_max, halloc, hm, hk⟩
  have hna_max : limbLenNat aVal.natAbs ≤ mpzMaxLimbs := l2e_intRep_limbLen_le haRep
  have hnb_max : limbLenNat bVal.natAbs ≤ mpzMaxLimbs := l2e_intRep_limbLen_le hbRep
  have hna_lt : limbLenNat aVal.natAbs ≤ 33554429 := hna_max
  have hnb_lt : limbLenNat bVal.natAbs ≤ 33554429 := hnb_max
  have hm1 : (lcnfHeap objs ⋆ (bigNumRtInv rt st scr scrLimbs ⋆ R)) m := by framecalc
  dsimp only [lcnf_int_muldiv]
  apply l2e_int_bn_int_len_call_wp hIntLen haRep hm1
  apply l2e_int_bn_int_len_call_wp hIntLen hbRep hm1
  let na := limbLenNat aVal.natAbs
  let nb := limbLenNat bVal.natAbs
  apply wp_join_group (fun _ _ => False)
  · intro _ _ _ hF; exact False.elim hF
  · intro _ _
    sym =>
      fsteps_nogrp
      · tactic =>
          apply wp_join_group (fun xs m' => xs = (BitVec.ofNat 64 (max na nb), ()) ∧ m' = m)
          · intro _ xs m_j ⟨hxs, hm_eq⟩
            cases hxs
            subst m_j
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hmReq : (cell64 (rt + 33672#64) scr ⋆
                      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                      (rtC0Inv rt st ⋆ array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R)) m := by
                    unfold bigNumRtInv at hm; framecalc
                  have hneed_eq : 2#64 * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) +
                      BitVec.ofNat 64 (max na nb) + 2#64 =
                      BitVec.ofNat 64 (2 * (na + nb) + max na nb + 2) := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                    omega
                  have hneed_le : (2#64 * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) +
                      BitVec.ofNat 64 (max na nb) + 2#64).toNat ≤ scrLimbs.length := by
                    rw [hneed_eq, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : 2 * (na + nb) + max na nb + 2 < 2 ^ 64)]
                    exact hscrLen
                  apply l2e_int_bn_require_scratch_call_wp hReqScr hwf hneed_le hmReq
                  let sA := scrLimbs.take na
                  let sB := (scrLimbs.drop na).take nb
                  let sRest := scrLimbs.drop (na + nb)
                  have hsA_len : sA.length = na := by simp [sA]; omega
                  have hsB_len : sB.length = nb := by simp [sB]; omega
                  have hsRest_len : sRest.length = scrLimbs.length - (na + nb) := by simp [sRest]
                  have hsplit := array64_split3 scr scrLimbs na nb (by omega)
                  have hmLoad : (lcnfHeap objs ⋆ array64 scr sA ⋆
                      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                       cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                       array64 (scr + BitVec.ofNat 64 (8 * na)) sB ⋆
                       array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sRest ⋆ R)) m := by
                    unfold bigNumRtInv at hm
                    rw [hsplit] at hm
                    framecalc
                  have hbufB : scr + (8 : BitVec 64) * BitVec.ofNat 64 na =
                      scr + BitVec.ofNat 64 (8 * na) :=
                    l2e_bv64_mul8_add (by omega : na < 2 ^ 60)
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        apply l2e_int_bn_load_int_call_wp hLoadInt haRep hsA_len hmLoad
                        intro sA' m2 hsA'_len hsA'_val hm2'
                        have hmLoadB : (lcnfHeap objs ⋆
                            array64 (scr + (8 : BitVec 64) * BitVec.ofNat 64 na) sB ⋆
                            (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                             cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                             array64 scr sA' ⋆
                             array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sRest ⋆ R)) m2 := by
                          rw [hbufB]; framecalc
                        apply l2e_int_bn_load_int_call_wp hLoadInt hbRep hsB_len hmLoadB
                        intro sB' m3 hsB'_len hsB'_val hm3'
                        have ⟨hlenA, hnegA⟩ := l2e_info_lshr1_and1 (len := na)
                          (negBit := if aVal < 0 then 1#64 else 0#64) (by omega)
                          (by by_cases h : aVal < 0 <;> simp [h])
                        have ⟨hlenB, hnegB⟩ := l2e_info_lshr1_and1 (len := nb)
                          (negBit := if bVal < 0 then 1#64 else 0#64) (by omega)
                          (by by_cases h : bVal < 0 <;> simp [h])
                        have hm8a : (8 : BitVec 64) * BitVec.ofNat 64 na =
                            BitVec.ofNat 64 (8 * na) := muldiv_bv64_mul8 (by omega)
                        have hm8b : (8 : BitVec 64) * BitVec.ofNat 64 nb =
                            BitVec.ofNat 64 (8 * nb) := muldiv_bv64_mul8 (by omega)
                        have hm8ab : (8 : BitVec 64) * (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) =
                            BitVec.ofNat 64 (8 * (na + nb)) := by
                          rw [muldiv_bv64_add (by omega) (by omega),
                            muldiv_bv64_mul8 (by omega)]
                        have hscr_eq : sA'.length + sB'.length + sRest.length =
                            scrLimbs.length := by rw [hsA'_len, hsB'_len, hsRest_len]; omega
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              rw [hlenA] at hc
                              have hna0 : na = 0 :=
                                l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
                              have hsA0 : sA' = [] :=
                                List.eq_nil_of_length_eq_zero (hsA'_len.trans hna0)
                              have ha0 : aVal = 0 := by
                                have : aVal.natAbs = 0 := by rw [← hsA'_val, hsA0]; simp [limbsVal]
                                omega
                              have hop6 : op.toNat = 6 := by rw [‹op = 6#64›]; decide
                              have hz0 : intMulDivRes op.toNat aVal bVal = 0 := by
                                simp [intMulDivRes, hop6, ha0]
                              exact muldiv_finish_hk hwf hk hsA'_len hsB'_len hscr_eq
                                (preservesMeta_refl st) (Nat.le_refl _) hwf.1
                                (by rw [hz0]; simp [intRep]) (fun _ h => h) (by framecalc)
                          · tactic =>
                              rw [hlenB] at hc
                              have hnb0 : nb = 0 :=
                                l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
                              have hsB0 : sB' = [] :=
                                List.eq_nil_of_length_eq_zero (hsB'_len.trans hnb0)
                              have hb0 : bVal = 0 := by
                                have : bVal.natAbs = 0 := by rw [← hsB'_val, hsB0]; simp [limbsVal]
                                omega
                              have hop6 : op.toNat = 6 := by rw [‹op = 6#64›]; decide
                              have hz0 : intMulDivRes op.toNat aVal bVal = 0 := by
                                simp [intMulDivRes, hop6, hb0]
                              exact muldiv_finish_hk hwf hk hsA'_len hsB'_len hscr_eq
                                (preservesMeta_refl st) (Nat.le_refl _) hwf.1
                                (by rw [hz0]; simp [intRep]) (fun _ h => h) (by framecalc)
                          · tactic =>
                              have hna_ne_c : ¬BitVec.ofNat 64 na = 0#64 := by
                                rw [← hlenA]; assumption
                              have hnb_ne_c : ¬BitVec.ofNat 64 nb = 0#64 := by
                                rw [← hlenB]; assumption
                              have hna_ne : na ≠ 0 := fun h0 => hna_ne_c (by simp [h0])
                              have hnb_ne : nb ≠ 0 := fun h0 => hnb_ne_c (by simp [h0])
                              have hop6 : op.toNat = 6 := by rw [‹op = 6#64›]; decide
                              rw [hlenA, hnegA, hlenB, hnegB, hm8ab, hm8a]
                              dsimp only []
                              apply muldiv_mul_call_ret hMul hIntFromLimbs hwf hk hop6
                                (by omega) (by omega) (by omega) (by omega)
                                hsA'_len hsA'_val hsB'_len hsB'_val hscr_eq (by omega)
                                htn_max halloc
                              framecalc
                          · tactic =>
                              have hnb_c : BitVec.ofNat 64 nb = 0#64 := by
                                rw [← hlenB]; assumption
                              have hnb0 : nb = 0 := l2e_ofNat64_eq_zero (by omega) hnb_c
                              have hsB0 : sB' = [] :=
                                List.eq_nil_of_length_eq_zero (hsB'_len.trans hnb0)
                              have hb0 : bVal = 0 := by
                                have : bVal.natAbs = 0 := by rw [← hsB'_val, hsB0]; simp [limbsVal]
                                omega
                              have hop7 : op.toNat = 7 := by rw [‹op = 7#64›]; decide
                              have hz0 : intMulDivRes op.toNat aVal bVal = 0 := by
                                rw [hop7, hb0]; exact intMulDivRes_ediv_zero aVal
                              exact muldiv_finish_hk hwf hk hsA'_len hsB'_len hscr_eq
                                (preservesMeta_refl st) (Nat.le_refl _) hwf.1
                                (by rw [hz0]; simp [intRep]) (fun _ h => h) (by framecalc)
                          · tactic =>
                              have hnb_c : BitVec.ofNat 64 nb = 0#64 := by
                                rw [← hlenB]; assumption
                              have hnb0 : nb = 0 := l2e_ofNat64_eq_zero (by omega) hnb_c
                              have hsB0 : sB' = [] :=
                                List.eq_nil_of_length_eq_zero (hsB'_len.trans hnb0)
                              have hb0 : bVal = 0 := by
                                have : bVal.natAbs = 0 := by rw [← hsB'_val, hsB0]; simp [limbsVal]
                                omega
                              have hop14 : op.toNat = 14 := by rw [‹op = 14#64›]; decide
                              have hz0 : intMulDivRes op.toNat aVal bVal = 0 := by
                                rw [hop14, hb0]; exact intMulDivRes_tdiv_zero aVal
                              exact muldiv_finish_hk hwf hk hsA'_len hsB'_len hscr_eq
                                (preservesMeta_refl st) (Nat.le_refl _) hwf.1
                                (by rw [hz0]; simp [intRep]) (fun _ h => h) (by framecalc)
                          · tactic =>
                              have hnb_c : BitVec.ofNat 64 nb = 0#64 := by
                                rw [← hlenB]; assumption
                              have hnb0 : nb = 0 := l2e_ofNat64_eq_zero (by omega) hnb_c
                              have hsB0 : sB' = [] :=
                                List.eq_nil_of_length_eq_zero (hsB'_len.trans hnb0)
                              have hb0 : bVal = 0 := by
                                have : bVal.natAbs = 0 := by rw [← hsB'_val, hsB0]; simp [limbsVal]
                                omega
                              have hne6 : op ≠ 6#64 := ‹_›
                              have hne7 : op ≠ 7#64 := ‹_›
                              have hne14 : op ≠ 14#64 := ‹_›
                              have hop815 : op.toNat = 8 ∨ op.toNat = 15 := by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                                rcases op with ⟨⟨opn, hoplt⟩⟩
                                rcases hop with h6 | h7 | h8 | h14 | h15
                                · exact False.elim (hne6 (BitVec.eq_of_toNat_eq (by simp [h6])))
                                · exact False.elim (hne7 (BitVec.eq_of_toNat_eq (by simp [h7])))
                                · exact Or.inl h8
                                · exact False.elim (hne14 (BitVec.eq_of_toNat_eq (by simp [h14])))
                                · exact Or.inr h15
                              have hz_a : intMulDivRes op.toNat aVal bVal = aVal := by
                                rw [hb0]
                                rcases hop815 with h8 | h15
                                · rw [h8]; exact intMulDivRes_emod_zero aVal
                                · rw [h15]; exact intMulDivRes_tmod_zero aVal
                              rw [hlenA, hnegA]
                              have hmA : (rtC0Inv rt st ⋆ array64 scr sA' ⋆ lcnfHeap objs ⋆
                                  (cell64 (rt + 33672#64) scr ⋆
                                   cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                                   array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
                                   array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sRest ⋆
                                   R)) m3 := by
                                framecalc
                              apply addsub_zero_side_call_ret hIntFromLimbs (by omega) hsA'_len
                                hsA'_val rfl hz_a htn_max halloc hwf.1 hmA
                              intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
                              exact muldiv_finish_hk hwf hk hsA'_len hsB'_len hscr_eq hpm hrem hb'
                                hrep' hpres' (by framecalc)
                          · tactic =>
                              have hnb_ne_c : ¬BitVec.ofNat 64 nb = 0#64 := by
                                rw [← hlenB]; assumption
                              have hnb_ne : nb ≠ 0 := fun h0 => hnb_ne_c (by simp [h0])
                              have hne6 : op ≠ 6#64 := ‹_›
                              have hop_div : op.toNat ∈ [7, 8, 14, 15] := by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hop ⊢
                                rcases op with ⟨⟨opn, hoplt⟩⟩
                                rcases hop with h6 | h7 | h8 | h14 | h15
                                · exact False.elim (hne6 (BitVec.eq_of_toNat_eq (by simp [h6])))
                                · exact Or.inl h7
                                · exact Or.inr (Or.inl h8)
                                · exact Or.inr (Or.inr (Or.inl h14))
                                · exact Or.inr (Or.inr (Or.inr h15))
                              rw [hlenA, hnegA, hlenB, hnegB, hm8ab, hm8a, hm8b]
                              apply muldiv_divmod_group_wp hIntFromLimbs hCmp hCopy hDivMod hTrim
                                hAddOne hSub hwf hk (by omega) (by omega) (by omega) hop_div
                                hsA'_len hsA'_val hsB'_len hsB'_val hscr_eq hscrLen
                                htn_max halloc
                              framecalc
          · intro _ _
            sym =>
              fsteps_nogrp <;>
                tactic =>
                  refine ⟨Prod.ext (congrArg (BitVec.ofNat 64) ?_) rfl, rfl⟩
                  rw [Nat.mod_eq_of_lt (by omega : na < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)] at hc
                  rw [Nat.max_def]; split <;> omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
