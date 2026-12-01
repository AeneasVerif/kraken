/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2eHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation

/-!
# Case & Call Helpers for `lcnf_int_addsub_cmp`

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

public theorem l2e_trimLenLoop_of_le {xs : List (BitVec 64)} {n : Nat}
    (hle : n ≤ xs.length) (hn : n = limbLenNat (limbsVal (xs.take n))) :
    trimLenLoop xs n = n := by
  have htr := limbLenNat_trimLenLoop (xs := xs) (n := n) hle
  rw [← hn] at htr
  exact htr.symm

public theorem l2e_cmpResult64Int_eq_zero {a b : Int} :
    l2e_cmpResult64Int a b = 0#64 ↔ a = b := by
  unfold l2e_cmpResult64Int
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] <;>
    first | decide | omega

public theorem l2e_cmpResult64Int_slt_zero {a b : Int} :
    BitVec.slt (l2e_cmpResult64Int a b) 0#64 = true ↔ a < b := by
  unfold l2e_cmpResult64Int
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] <;>
    first | decide | omega

public theorem l2e_cmpResult64Int_sle_zero {a b : Int} :
    BitVec.sle (l2e_cmpResult64Int a b) 0#64 = true ↔ a ≤ b := by
  unfold l2e_cmpResult64Int
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> simp [h1, h2] <;>
    first | decide | omega

public theorem l2e_cmpResult64_eq_zero {a b : Nat} :
    cmpResult64 a b = 0#64 ↔ a = b := by
  unfold cmpResult64
  by_cases h1 : a < b <;> by_cases h2 : a > b <;> simp [h1, h2] <;>
    first | decide | omega

public theorem l2e_cmpResult64_sgt_zero {a b : Nat} :
    BitVec.slt 0#64 (cmpResult64 a b) = true ↔ b < a := by
  unfold cmpResult64
  by_cases h1 : a < b <;> by_cases h2 : a > b <;> simp [h1, h2] <;>
    first | decide | omega

public theorem addsub_finish_hk {rt op scr : BitVec 64} {st st' : RtC0State}
    {scrLimbs sA' sB' sOut' : List (BitVec 64)} {objs objs' : List LcnfObj}
    {aVal bVal : Int} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64} {res : BitVec 64}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hk : ∀ (res : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
      (objs' : List LcnfObj) (m' : Mem 64),
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      (if op.toNat = 4 then intRep res (aVal + bVal) objs' ∧ ∀ o ∈ objs, o ∈ objs'
       else if op.toNat = 5 then intRep res (aVal - bVal) objs' ∧ ∀ o ∈ objs, o ∈ objs'
       else if op.toNat = 10 then (res = if aVal = bVal then 1#64 else 0#64) ∧ objs' = objs
       else if op.toNat = 11 then (res = if aVal < bVal then 1#64 else 0#64) ∧ objs' = objs
       else (res = if aVal ≤ bVal then 1#64 else 0#64) ∧ objs' = objs) →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m')
    (hsA : sA'.length = limbLenNat aVal.natAbs)
    (hsB : sB'.length = limbLenNat bVal.natAbs)
    (hscr_eq : (sA' ++ sB' ++ sOut').length = scrLimbs.length)
    (hpm : st'.PreservesMeta st) (hrem : st'.rem ≤ st.rem) (hb' : st'.Bounded48)
    (hres : if op.toNat = 4 then intRep res (aVal + bVal) objs' ∧ ∀ o ∈ objs, o ∈ objs'
      else if op.toNat = 5 then intRep res (aVal - bVal) objs' ∧ ∀ o ∈ objs, o ∈ objs'
      else if op.toNat = 10 then (res = if aVal = bVal then 1#64 else 0#64) ∧ objs' = objs
      else if op.toNat = 11 then (res = if aVal < bVal then 1#64 else 0#64) ∧ objs' = objs
      else (res = if aVal ≤ bVal then 1#64 else 0#64) ∧ objs' = objs)
    (hm' : (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)))
        sOut' ⋆
      lcnfHeap objs' ⋆ R) m') :
    Q (res, ()) m' := by
  apply hk res st' (sA' ++ sB' ++ sOut') objs' m' hpm hrem
    (l2e_bigNumRtWf_with_state_len hwf hb' hscr_eq) hres
  have hj := array64_join3 scr sA' sB' sOut'
    (limbLenNat aVal.natAbs) (limbLenNat bVal.natAbs) hsA hsB
  unfold bigNumRtInv
  rw [hscr_eq, ← hj]
  framecalc

public theorem addsub_call_from_limbs_ret {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt buf : BitVec 64} {negVal : BitVec 64} {n : Nat}
    {st : RtC0State} {xs : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64} {z : Int}
    (hn_lt : n < 2 ^ 60) (hn_le : n ≤ xs.length) (hn_max : n ≤ mpzMaxLimbs)
    (hb : st.Bounded48) (htrim : trimLenLoop xs n = n)
    (hval : (if n = 0 then (0 : Int)
      else if negVal = 0#64 then (limbsVal (xs.take n) : Int)
      else -(limbsVal (xs.take n) : Int)) = z)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * n))
    (hm : (rtC0Inv rt st ⋆ array64 buf xs ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      (rtC0Inv rt st' ⋆ array64 buf xs ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
      (Arg.var rt, Arg.var negVal, Arg.var buf, Arg.var (BitVec.ofNat 64 n), ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  apply l2e_int_bn_int_from_limbs_call_wp hIntFromLimbs hn_lt hn_le hn_max hb htrim
    (by dsimp only [Arg.val]; exact hval) halloc hm
  intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
  sym =>
    fsteps_nogrp
    ftactic => exact hk res st' objs' m' hpm hrem hb' hrep' hpres' hm'

public theorem addsub_zero_side_call_ret {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt buf : BitVec 64} {n : Nat}
    {st : RtC0State} {xs : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64} {z sumVal : Int}
    (hn_lt : n < 2 ^ 60) (hn_len : xs.length = n) (hx_val : limbsVal xs = z.natAbs)
    (ht_eq : limbLenNat z.natAbs = n) (hsum : sumVal = z)
    (hz_max : limbLenNat sumVal.natAbs ≤ mpzMaxLimbs)
    (halloc : (sumVal < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ sumVal) →
      canAllocBytes st (16 + 8 * limbLenNat sumVal.natAbs))
    (hb : st.Bounded48)
    (hm : (rtC0Inv rt st ⋆ array64 buf xs ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res sumVal objs' → (∀ o ∈ objs, o ∈ objs') →
      (rtC0Inv rt st' ⋆ array64 buf xs ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
      (Arg.var rt, Arg.var (if z < 0 then 1#64 else 0#64),
       Arg.var buf, Arg.var (BitVec.ofNat 64 n), ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have htake : xs.take n = xs := List.take_of_length_le (by omega)
  have htrim : trimLenLoop xs n = n :=
    l2e_trimLenLoop_of_le (by omega) (by rw [htake, hx_val, ht_eq])
  have hn_max : n ≤ mpzMaxLimbs := by rw [← ht_eq, ← hsum]; exact hz_max
  have halloc' : (sumVal < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ sumVal) →
      canAllocBytes st (16 + 8 * n) := by
    rw [← ht_eq, ← hsum]; exact halloc
  have hval : (if n = 0 then (0 : Int)
      else if (if z < 0 then 1#64 else 0#64) = 0#64 then (limbsVal (xs.take n) : Int)
      else -(limbsVal (xs.take n) : Int)) = sumVal := by
    rw [hsum, htake, hx_val]
    by_cases hn0 : n = 0
    · have hz0 : z = 0 := by
        by_cases hz' : z = 0
        · exact hz'
        · have := limbLenNat_pos_iff.mpr (Int.natAbs_pos.mpr hz'); omega
      simp [hn0, hz0]
    · simp only [hn0, ↓reduceIte]
      by_cases hneg : z < 0 <;> simp [hneg] <;> omega
  exact addsub_call_from_limbs_ret hIntFromLimbs hn_lt (by omega) hn_max hb htrim hval halloc' hm hk

public theorem addsub_add_call_ret {Γ : Env}
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt scr : BitVec 64}
    {na nb : Nat} {aVal bEff : Int} {negVal : BitVec 64}
    {st : RtC0State} {sA' sB' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (ha_nz : aVal ≠ 0)
    (ha_len : sA'.length = na) (ha_val : limbsVal sA' = aVal.natAbs)
    (hb_len : sB'.length = nb) (hb_val : limbsVal sB' = bEff.natAbs)
    (hout_le : max na nb + 1 ≤ sOut.length) (hlt : max na nb + 1 < 2 ^ 60)
    (hz_nat : (aVal + bEff).natAbs = aVal.natAbs + bEff.natAbs)
    (hneg_eq : (aVal + bEff < 0) ↔ negVal = 1#64)
    (hneg_bits : negVal = 0#64 ∨ negVal = 1#64)
    (hz_max : limbLenNat (aVal + bEff).natAbs ≤ mpzMaxLimbs)
    (halloc : ((aVal + bEff) < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ (aVal + bEff)) →
      canAllocBytes st (16 + 8 * limbLenNat (aVal + bEff).natAbs))
    (hwf_b : st.Bounded48)
    (hm : (rtC0Inv rt st ⋆ array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
      lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sOut' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res (aVal + bEff) objs' → (∀ o ∈ objs, o ∈ objs') →
      sOut'.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 scr sA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut' ⋆
        lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
       Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
       Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), ())
      fun p => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
        (Arg.var rt, Arg.var negVal,
         Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var p.fst, ())
        fun p => .ret (Arg.var p.fst, ())) m := by
  have hna_bv : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnb_bv : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmA : (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ F)) m := by framecalc
  apply l2e_bn_add_call_wp hAdd (by omega) (by omega) (by omega) (by omega) hmA
  intro sOut' m1 sum tn1 hsOut'_len htn_le hsOut'_val hm1
  dsimp only [sum, tn1] at htn_le hsOut'_val ⊢
  have htkA : sA'.take na = sA' := List.take_of_length_le (by omega)
  have htkB : sB'.take nb = sB' := List.take_of_length_le (by omega)
  rw [hna_bv, hnb_bv, htkA, htkB, ha_val, hb_val, ← hz_nat] at htn_le hsOut'_val ⊢
  let tn := limbLenNat (aVal + bEff).natAbs
  have htn_lt : tn < 2 ^ 60 := by unfold mpzMaxLimbs at hz_max; omega
  have htrim : trimLenLoop sOut' tn = tn :=
    l2e_trimLenLoop_of_le (by rw [hsOut'_len]; exact htn_le) (by rw [hsOut'_val])
  have hnz_nat : 0 < (aVal + bEff).natAbs := by
    rw [hz_nat]; have := Int.natAbs_pos.mpr ha_nz; omega
  have hval : (if tn = 0 then (0 : Int)
      else if negVal = 0#64 then (limbsVal (sOut'.take tn) : Int)
      else -(limbsVal (sOut'.take tn) : Int)) = aVal + bEff := by
    have htn_pos : tn ≠ 0 := by have := limbLenNat_pos_iff.mpr hnz_nat; omega
    rw [hsOut'_val]
    simp only [htn_pos, ↓reduceIte]
    by_cases hneg : negVal = 0#64
    · have hnlt : ¬(aVal + bEff < 0) := by
        intro h; have h1 := hneg_eq.mp h; rw [hneg] at h1; cases h1
      simp only [hneg, ↓reduceIte]; omega
    · have h1 : negVal = 1#64 := by
        rcases hneg_bits with h | h <;> first | exact absurd h hneg | exact h
      have hlt' : aVal + bEff < 0 := hneg_eq.mpr h1
      simp only [hneg, ↓reduceIte]; omega
  have hmOut : (rtC0Inv rt st ⋆ array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut' ⋆
      lcnfHeap objs ⋆ (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆ F)) m1 := by
    framecalc
  apply addsub_call_from_limbs_ret hIntFromLimbs htn_lt (by rw [hsOut'_len]; exact htn_le)
    hz_max hwf_b htrim hval halloc hmOut
  intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
  exact hk res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut'_len (by framecalc)

public theorem addsub_sub_call_ret {Γ : Env}
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt xBuf yBuf outBuf : BitVec 64}
    {nx ny : Nat} {xVal yVal : Int} {negVal : BitVec 64}
    {st : RtC0State} {xXs yXs outXs : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hlt_nat : yVal.natAbs < xVal.natAbs)
    (hx_len : xXs.length = nx) (hx_val : limbsVal xXs = xVal.natAbs)
    (hy_len : yXs.length = ny) (hy_val : limbsVal yXs = yVal.natAbs)
    (hout_le : nx ≤ outXs.length) (hx_lt : nx < 2 ^ 60) (hy_lt : ny < 2 ^ 60)
    (hz_nat : (xVal + yVal).natAbs = xVal.natAbs - yVal.natAbs)
    (hneg_eq : (xVal + yVal < 0) ↔ negVal = 1#64)
    (hneg_bits : negVal = 0#64 ∨ negVal = 1#64)
    (hz_max : limbLenNat (xVal + yVal).natAbs ≤ mpzMaxLimbs)
    (halloc : ((xVal + yVal) < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ (xVal + yVal)) →
      canAllocBytes st (16 + 8 * limbLenNat (xVal + yVal).natAbs))
    (hwf_b : st.Bounded48)
    (hm : (rtC0Inv rt st ⋆ array64 xBuf xXs ⋆ array64 yBuf yXs ⋆
      array64 outBuf outXs ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' outXs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res (xVal + yVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      outXs'.length = outXs.length →
      (rtC0Inv rt st' ⋆ array64 xBuf xXs ⋆ array64 yBuf yXs ⋆
        array64 outBuf outXs' ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
      (Arg.var xBuf, Arg.var (BitVec.ofNat 64 nx),
       Arg.var yBuf, Arg.var (BitVec.ofNat 64 ny), Arg.var outBuf, ())
      fun p => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
        (Arg.var rt, Arg.var negVal, Arg.var outBuf, Arg.var p.fst, ())
        fun p => .ret (Arg.var p.fst, ())) m := by
  have hnx_bv : (BitVec.ofNat 64 nx).toNat = nx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hny_bv : (BitVec.ofNat 64 ny).toNat = ny := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmS : (array64 xBuf xXs ⋆ array64 yBuf yXs ⋆ array64 outBuf outXs ⋆
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ F)) m := by framecalc
  have hle_limbs : limbsVal (yXs.take (BitVec.ofNat 64 ny).toNat) ≤
      limbsVal (xXs.take (BitVec.ofNat 64 nx).toNat) := by
    rw [hnx_bv, hny_bv, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      hx_val, hy_val]
    omega
  apply l2e_bn_sub_call_wp hSub (by omega) (by omega) (by omega) hle_limbs hmS
  intro outXs' m1 diff tn1 houtXs'_len htn_le houtXs'_val hm1
  dsimp only [diff, tn1] at htn_le houtXs'_val ⊢
  have htkX : xXs.take nx = xXs := List.take_of_length_le (by omega)
  have htkY : yXs.take ny = yXs := List.take_of_length_le (by omega)
  rw [hnx_bv, hny_bv, htkX, htkY, hx_val, hy_val, ← hz_nat] at htn_le houtXs'_val ⊢
  let tn := limbLenNat (xVal + yVal).natAbs
  have htn_lt : tn < 2 ^ 60 := by unfold mpzMaxLimbs at hz_max; omega
  have htrim : trimLenLoop outXs' tn = tn :=
    l2e_trimLenLoop_of_le (by rw [houtXs'_len]; exact htn_le) (by rw [houtXs'_val])
  have hnz_nat : 0 < (xVal + yVal).natAbs := by omega
  have hval : (if tn = 0 then (0 : Int)
      else if negVal = 0#64 then (limbsVal (outXs'.take tn) : Int)
      else -(limbsVal (outXs'.take tn) : Int)) = xVal + yVal := by
    have htn_pos : tn ≠ 0 := by have := limbLenNat_pos_iff.mpr hnz_nat; omega
    rw [houtXs'_val]
    simp only [htn_pos, ↓reduceIte]
    by_cases hneg : negVal = 0#64
    · have hnlt : ¬(xVal + yVal < 0) := by
        intro h; have h1 := hneg_eq.mp h; rw [hneg] at h1; cases h1
      simp only [hneg, ↓reduceIte]; omega
    · have h1 : negVal = 1#64 := by
        rcases hneg_bits with h | h <;> first | exact absurd h hneg | exact h
      have hlt' : xVal + yVal < 0 := hneg_eq.mpr h1
      simp only [hneg, ↓reduceIte]; omega
  have hmOut : (rtC0Inv rt st ⋆ array64 outBuf outXs' ⋆ lcnfHeap objs ⋆
      (array64 xBuf xXs ⋆ array64 yBuf yXs ⋆ F)) m1 := by framecalc
  apply addsub_call_from_limbs_ret hIntFromLimbs htn_lt (by rw [houtXs'_len]; exact htn_le)
    hz_max hwf_b htrim hval halloc hmOut
  intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
  exact hk res st' objs' outXs' m' hpm hrem hb' hrep' hpres' houtXs'_len (by framecalc)

public theorem l2e_negB_eff_op5_pos {bVal : Int} (hbnz : bVal ≠ 0) :
    1#64 - (if bVal < 0 then 1#64 else 0#64) =
      if -bVal < 0 then 1#64 else 0#64 := by
  by_cases hb0 : bVal < 0
  · have hnb : ¬(-bVal < 0) := by omega
    simp only [hb0, hnb, ↓reduceIte]; decide
  · have hnb : -bVal < 0 := by omega
    simp only [hb0, hnb, ↓reduceIte]; decide

public theorem l2e_negB_eff_op5_zero {bVal : Int} (hb0 : bVal = 0) :
    (if bVal < 0 then 1#64 else 0#64) = if -bVal < 0 then 1#64 else 0#64 := by
  subst hb0; simp

public theorem l2e_cmp_post_eq_of_op10 {aVal bVal : Int} {op res : BitVec 64}
    {objs : List LcnfObj} (hop10 : op = 10#64)
    (hres : res = if aVal = bVal then 1#64 else 0#64) :
    if op.toNat = 4 then intRep res (aVal + bVal) objs ∧ ∀ o ∈ objs, o ∈ objs
    else if op.toNat = 5 then intRep res (aVal - bVal) objs ∧ ∀ o ∈ objs, o ∈ objs
    else if op.toNat = 10 then (res = if aVal = bVal then 1#64 else 0#64) ∧ objs = objs
    else if op.toNat = 11 then (res = if aVal < bVal then 1#64 else 0#64) ∧ objs = objs
    else (res = if aVal ≤ bVal then 1#64 else 0#64) ∧ objs = objs := by
  have h10 : op.toNat = 10 := by rw [hop10]; decide
  simp only [h10, ↓reduceIte]
  exact ⟨hres, trivial⟩

public theorem l2e_cmp_post_lt_of_op11 {aVal bVal : Int} {op res : BitVec 64}
    {objs : List LcnfObj} (hop11 : op = 11#64)
    (hres : res = if aVal < bVal then 1#64 else 0#64) :
    if op.toNat = 4 then intRep res (aVal + bVal) objs ∧ ∀ o ∈ objs, o ∈ objs
    else if op.toNat = 5 then intRep res (aVal - bVal) objs ∧ ∀ o ∈ objs, o ∈ objs
    else if op.toNat = 10 then (res = if aVal = bVal then 1#64 else 0#64) ∧ objs = objs
    else if op.toNat = 11 then (res = if aVal < bVal then 1#64 else 0#64) ∧ objs = objs
    else (res = if aVal ≤ bVal then 1#64 else 0#64) ∧ objs = objs := by
  have h11 : op.toNat = 11 := by rw [hop11]; decide
  simp only [h11, ↓reduceIte]
  exact ⟨hres, trivial⟩

public theorem l2e_cmp_post_le_of_not1011 {aVal bVal : Int} {op res : BitVec 64}
    {objs : List LcnfObj} (hne4 : op ≠ 4#64) (hne5 : op ≠ 5#64)
    (hne10 : op ≠ 10#64) (hne11 : op ≠ 11#64)
    (hres : res = if aVal ≤ bVal then 1#64 else 0#64) :
    if op.toNat = 4 then intRep res (aVal + bVal) objs ∧ ∀ o ∈ objs, o ∈ objs
    else if op.toNat = 5 then intRep res (aVal - bVal) objs ∧ ∀ o ∈ objs, o ∈ objs
    else if op.toNat = 10 then (res = if aVal = bVal then 1#64 else 0#64) ∧ objs = objs
    else if op.toNat = 11 then (res = if aVal < bVal then 1#64 else 0#64) ∧ objs = objs
    else (res = if aVal ≤ bVal then 1#64 else 0#64) ∧ objs = objs := by
  have h4 : op.toNat ≠ 4 := fun h => hne4 (BitVec.eq_of_toNat_eq (by simpa using h))
  have h5 : op.toNat ≠ 5 := fun h => hne5 (BitVec.eq_of_toNat_eq (by simpa using h))
  have h10 : op.toNat ≠ 10 := fun h => hne10 (BitVec.eq_of_toNat_eq (by simpa using h))
  have h11 : op.toNat ≠ 11 := fun h => hne11 (BitVec.eq_of_toNat_eq (by simpa using h))
  simp only [h4, h5, h10, h11, ↓reduceIte]
  exact ⟨hres, trivial⟩

public theorem l2e_ofNat64_eq_zero {n : Nat} (hlt : n < 2 ^ 64)
    (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  exact h1

public theorem addsub_opp_bn_cmp_branch_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt scr : BitVec 64}
    {na nb : Nat} {aVal bEff : Int}
    {st : RtC0State} {sA' sB' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (ha_lt : na < 2 ^ 60) (hb_lt : nb < 2 ^ 60)
    (ha_nz : aVal ≠ 0) (hb_nz : bEff ≠ 0)
    (ha_len : sA'.length = na) (ha_val : limbsVal sA' = aVal.natAbs)
    (hb_len : sB'.length = nb) (hb_val : limbsVal sB' = bEff.natAbs)
    (hout_le : max na nb + 1 ≤ sOut.length)
    (hne_sign : (if aVal < 0 then 1#64 else 0#64) ≠ (if bEff < 0 then 1#64 else 0#64))
    (hz_max : limbLenNat (aVal + bEff).natAbs ≤ mpzMaxLimbs)
    (halloc : ((aVal + bEff) < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ (aVal + bEff)) →
      canAllocBytes st (16 + 8 * limbLenNat (aVal + bEff).natAbs))
    (hwf_b : st.Bounded48)
    (hm : (rtC0Inv rt st ⋆ array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
      lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sOut' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res (aVal + bEff) objs' → (∀ o ∈ objs, o ∈ objs') →
      sOut'.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 scr sA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut' ⋆
        lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
       Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb), ())
      fun p =>
      Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_1 =>
      Expr.let_ ⟨OpCode.eq i64, (Arg.var p.fst, Arg.var p_1.fst, ())⟩ fun p_2 =>
      Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 1, ()))
        (Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_3 =>
        Expr.let_ ⟨OpCode.sgt i64, (Arg.var p.fst, Arg.var p_3.fst, ())⟩ fun p_4 =>
        Expr.jnz (Arg.var p_4.fst)
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
            (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
             Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
             Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), ())
            fun p => Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
              (Arg.var rt, Arg.var (if aVal < 0 then 1#64 else 0#64),
               Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var p.fst, ())
              fun p => Expr.ret (Arg.var p.fst, ()))
          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
            (Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
             Arg.var scr, Arg.var (BitVec.ofNat 64 na),
             Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), ())
            fun p => Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
              (Arg.var rt, Arg.var (if bEff < 0 then 1#64 else 0#64),
               Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var p.fst, ())
              fun p => Expr.ret (Arg.var p.fst, ())))) m := by
  have hmCmp : (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      (rtC0Inv rt st ⋆ array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
       lcnfHeap objs ⋆ F)) m := by framecalc
  have hna_bv : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnb_bv : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply l2e_bn_cmp_call_wp hCmp (by omega) (by omega) hmCmp
  rw [hna_bv, hnb_bv, List.take_of_length_le (by omega),
    List.take_of_length_le (by omega), ha_val, hb_val]
  dsimp only
  sym =>
    fsteps_nogrp
    · tactic =>
        have hc0 : cmpResult64 aVal.natAbs bEff.natAbs = 0#64 := ‹_›
        have heq_abs := l2e_cmpResult64_eq_zero.mp hc0
        have hsum0 : aVal + bEff = 0 := by
          by_cases ha0 : aVal < 0 <;> by_cases hb0 : bEff < 0 <;>
            simp [ha0, hb0] at hne_sign <;> omega
        exact hk 1#64 st objs sOut m (preservesMeta_refl st) (Nat.le_refl _) hwf_b
          (by rw [hsum0]; simp [intRep]) (fun _ h => h) rfl hm
    · tactic =>
        have hgt_c : BitVec.slt 0#64 (cmpResult64 aVal.natAbs bEff.natAbs) = true := ‹_›
        have hgt : bEff.natAbs < aVal.natAbs := l2e_cmpResult64_sgt_zero.mp hgt_c
        have hs := l2e_int_add_opp_sign_gt ha_nz hb_nz rfl rfl hne_sign hgt
        apply addsub_sub_call_ret hSub hIntFromLimbs hgt ha_len ha_val hb_len hb_val
          (by omega) ha_lt hb_lt hs.1 hs.2.2 (by by_cases h : aVal < 0 <;> simp [h])
          hz_max halloc hwf_b hm
        intro res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut' hm'
        exact hk res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut' hm'
    · tactic =>
        have hne0 : cmpResult64 aVal.natAbs bEff.natAbs ≠ 0#64 := by
          have : ¬cmpResult64 aVal.natAbs bEff.natAbs = 0#64 := by simpa using ‹_›
          exact this
        have hnsgt : ¬BitVec.slt 0#64 (cmpResult64 aVal.natAbs bEff.natAbs) = true := by
          have : BitVec.slt 0#64 (cmpResult64 aVal.natAbs bEff.natAbs) = false := by
            simpa using ‹BitVec.slt _ (cmpResult64 aVal.natAbs bEff.natAbs) = false›
          simp [this]
        have hle_abs : aVal.natAbs ≤ bEff.natAbs := by
          by_cases hlt : bEff.natAbs < aVal.natAbs
          · exact False.elim (hnsgt (l2e_cmpResult64_sgt_zero.mpr hlt))
          · omega
        have hneq_abs : aVal.natAbs ≠ bEff.natAbs :=
          fun h => hne0 (l2e_cmpResult64_eq_zero.mpr h)
        have hgt : aVal.natAbs < bEff.natAbs := by omega
        have hs := l2e_int_add_opp_sign_gt hb_nz ha_nz
          rfl rfl (fun h => hne_sign h.symm) hgt
        have hcomm : bEff + aVal = aVal + bEff := by omega
        have hmSwap : (rtC0Inv rt st ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
            array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
            lcnfHeap objs ⋆ F) m := by framecalc using hm
        apply addsub_sub_call_ret hSub hIntFromLimbs hgt hb_len hb_val ha_len ha_val
          (by omega) hb_lt ha_lt hs.1 hs.2.2 (by by_cases h : bEff < 0 <;> simp [h])
          (by rw [hcomm]; exact hz_max) (by rw [hcomm]; exact halloc) hwf_b hmSwap
        intro res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut' hm'
        rw [hcomm] at hrep'
        exact hk res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut' (by framecalc)

public theorem addsub_cmp_eval_branch_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    {Q : Post [i64]} {X : XPost} {scr op : BitVec 64}
    {na nb : Nat} {aVal bVal : Int}
    {sA' sB' : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (ha_lt : na < 2 ^ 64) (hb_lt : nb < 2 ^ 64)
    (ha_len : sA'.length = na) (ha_val : limbsVal sA' = aVal.natAbs)
    (hb_len : sB'.length = nb) (hb_val : limbsVal sB' = bVal.natAbs)
    (hm : (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆ F) m)
    (hfin : ∀ res,
      (if op.toNat = 10 then res = if aVal = bVal then 1#64 else 0#64
       else if op.toNat = 11 then res = if aVal < bVal then 1#64 else 0#64
       else res = if aVal ≤ bVal then 1#64 else 0#64) →
      Q (res, ()) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _Js => Blocks.cons (fun p =>
        Expr.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 10, ())⟩ fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.group (sig := [[i64]])
            (fun _Js => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_2 =>
            Expr.let_ ⟨OpCode.eq i64, (Arg.var p.fst, Arg.var p_2.fst, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
              (Expr.jump Js.fst (Arg.imm 0, ())))
          (Expr.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 11, ())⟩ fun p_2 =>
           Expr.jnz (Arg.var p_2.fst)
             (Expr.group (sig := [[i64]])
               (fun _Js => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
               fun Js =>
               Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_3 =>
               Expr.let_ ⟨OpCode.slt i64, (Arg.var p.fst, Arg.var p_3.fst, ())⟩ fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                 (Expr.jump Js.fst (Arg.imm 0, ())))
             (Expr.group (sig := [[i64]])
               (fun _Js => Blocks.cons (fun p => Expr.ret (Arg.var p.fst, ())) Blocks.nil)
               fun Js =>
               Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_3 =>
               Expr.let_ ⟨OpCode.sle i64, (Arg.var p.fst, Arg.var p_3.fst, ())⟩ fun p =>
               Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
                 (Expr.jump Js.fst (Arg.imm 0, ())))))
        Blocks.nil)
      fun Js =>
      Expr.let_ ⟨OpCode.ne i64, (Arg.var (if aVal < 0 then 1#64 else 0#64),
        Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.group (sig := [[Ty.bits 32]])
          (fun _Js_1 => Blocks.cons (fun p =>
            Expr.let_ ⟨OpCode.sext 32 64, (Arg.var p.fst, ())⟩
              fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
          fun Js =>
          Expr.let_ ⟨OpCode.ne i64, (Arg.var (if aVal < 0 then 1#64 else 0#64),
            Arg.imm 0, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.neg (Ty.bits 32), (Arg.imm 1, ())⟩
              fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
            (Expr.jump Js.fst (Arg.imm 1, ())))
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
          (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
           Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb), ())
          fun p =>
          Expr.group (sig := [[i64]])
            (fun _Js_1 => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            Expr.let_ ⟨OpCode.ne i64, (Arg.var (if aVal < 0 then 1#64 else 0#64),
              Arg.imm 0, ())⟩ fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_ ⟨OpCode.neg i64, (Arg.var p.fst, ())⟩
                fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
              (Expr.jump Js.fst (Arg.var p.fst, ())))) m := by
  refine wp_join_group (fun p m' =>
    p = (l2e_cmpResult64Int aVal bVal, ()) ∧ m' = m) ?_ ?_
  · intro Jc p mc ⟨hpc, hmc⟩; subst hpc; rw [hmc]
    sym =>
      fsteps
      · tactic =>
          have h10 : op.toNat = 10 := by rw [‹op = BitVec.ofNat 64 10›]; decide
          have hceq : l2e_cmpResult64Int aVal bVal = 0#64 := ‹_›
          simp [h10, l2e_cmpResult64Int_eq_zero.mp hceq]
      · tactic =>
          have h10 : op.toNat = 10 := by rw [‹op = BitVec.ofNat 64 10›]; decide
          have hcne : l2e_cmpResult64Int aVal bVal ≠ 0#64 := by simpa using hc
          have hne : aVal ≠ bVal := fun h => hcne (l2e_cmpResult64Int_eq_zero.mpr h)
          simp [h10, hne]
      · tactic =>
          have h11 : op.toNat = 11 := by rw [‹op = BitVec.ofNat 64 11›]; decide
          have hclt : BitVec.slt (l2e_cmpResult64Int aVal bVal) 0#64 = true := by simpa using hc
          simp [h11, l2e_cmpResult64Int_slt_zero.mp hclt]
      · tactic =>
          have h11 : op.toNat = 11 := by rw [‹op = BitVec.ofNat 64 11›]; decide
          have hcnlt : BitVec.slt (l2e_cmpResult64Int aVal bVal) 0#64 = false := by
            simpa using hc
          have hnlt : ¬aVal < bVal := fun h => by
            have := l2e_cmpResult64Int_slt_zero.mpr h; simp [hcnlt] at this
          simp [h11, hnlt]
      · tactic =>
          have hne10 : op.toNat ≠ 10 := fun h =>
            ‹¬op = BitVec.ofNat 64 10› (BitVec.eq_of_toNat_eq (by simpa using h))
          have hne11 : op.toNat ≠ 11 := fun h =>
            ‹¬op = BitVec.ofNat 64 11› (BitVec.eq_of_toNat_eq (by simpa using h))
          have hcle : BitVec.sle (l2e_cmpResult64Int aVal bVal) 0#64 = true := by simpa using hc
          simp [hne10, hne11, l2e_cmpResult64Int_sle_zero.mp hcle]
      · tactic =>
          have hne10 : op.toNat ≠ 10 := fun h =>
            ‹¬op = BitVec.ofNat 64 10› (BitVec.eq_of_toNat_eq (by simpa using h))
          have hne11 : op.toNat ≠ 11 := fun h =>
            ‹¬op = BitVec.ofNat 64 11› (BitVec.eq_of_toNat_eq (by simpa using h))
          have hcnle : BitVec.sle (l2e_cmpResult64Int aVal bVal) 0#64 = false := by
            simpa using hc
          have hnle : ¬aVal ≤ bVal := fun h => by
            have := l2e_cmpResult64Int_sle_zero.mpr h; simp [hcnle] at this
          simp [hne10, hne11, hnle]
  · intro Jc hJc
    sym =>
      fsteps_nogrp
      · tactic =>
          have hne_ab : (if aVal < 0 then 1#64 else 0#64) ≠
              (if bVal < 0 then 1#64 else 0#64) := by simpa using hc
          sym =>
            fsteps
            · tactic =>
                have ha0_ne : (if aVal < 0 then 1#64 else 0#64) ≠ 0#64 := by simpa using hc
                refine ⟨Prod.ext ?_ rfl, rfl⟩
                by_cases ha0 : aVal < 0 <;> by_cases hb0 : bVal < 0 <;>
                  simp [ha0, hb0] at ha0_ne hne_ab ⊢
                have hlt : aVal < bVal := by omega
                simp [l2e_cmpResult64Int, hlt]
            · tactic =>
                have hna0_eq : (if aVal < 0 then 1#64 else 0#64) = 0#64 := by simpa using hc
                refine ⟨Prod.ext ?_ rfl, rfl⟩
                by_cases ha0 : aVal < 0 <;> by_cases hb0 : bVal < 0 <;>
                  simp [ha0, hb0] at hna0_eq hne_ab ⊢
                have hgt : ¬aVal < bVal := by omega
                have hneq : aVal ≠ bVal := by omega
                simp [l2e_cmpResult64Int, hgt, hneq]
      · tactic =>
          have heq_ab : (if aVal < 0 then 1#64 else 0#64) =
              (if bVal < 0 then 1#64 else 0#64) := by simpa using hc
          have hna_bv : (BitVec.ofNat 64 na).toNat = na := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]
          have hnb_bv : (BitVec.ofNat 64 nb).toNat = nb := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]
          apply l2e_bn_cmp_call_wp hCmp (by omega) (by omega) hm
          rw [hna_bv, hnb_bv, List.take_of_length_le (by omega),
            List.take_of_length_le (by omega), ha_val, hb_val]
          dsimp only
          have hcmp := l2e_cmpResult64Int_of_same_sign (a := aVal) (b := bVal) rfl rfl heq_ab
          sym =>
            fsteps
            · tactic =>
                have ha0_ne : (if aVal < 0 then 1#64 else 0#64) ≠ 0#64 := by simpa using hc
                have ha0 : aVal < 0 := by
                  by_cases h : aVal < 0
                  · exact h
                  · simp [h] at ha0_ne
                simp only [ha0, ↓reduceIte] at hcmp
                have : (1#64 : BitVec 64) ≠ 0#64 := by decide
                simp only [this] at hcmp
                refine ⟨Prod.ext hcmp rfl, rfl⟩
            · tactic =>
                have hna0_eq : (if aVal < 0 then 1#64 else 0#64) = 0#64 := by simpa using hc
                have hna0 : ¬aVal < 0 := by
                  intro h; simp [h] at hna0_eq
                simp [hna0] at hcmp
                refine ⟨Prod.ext hcmp rfl, rfl⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
