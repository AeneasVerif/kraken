/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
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
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation

/-!
# Div/Mod Helpers for `lcnf_int_muldiv` (`Runtime.Proofs.BigNum.lcnf_int_muldiv_divmod`)

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

public theorem l2e_muldiv_last_limb_ne_zero {xs : List (BitVec 64)} {n k : Nat}
    (hlen : xs.length = n) (hval : limbsVal xs = k) (hn : n = limbLenNat k)
    (hk : k ≠ 0) : xs[n - 1]! ≠ 0#64 := by
  have hn_pos : 0 < n := by rw [hn]; exact limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hk)
  have hlt : n - 1 < xs.length := by omega
  have hdrop : xs.drop (n - 1) = [xs[n - 1]!] := by
    have h := List.drop_eq_getElem_cons hlt
    have hnil : xs.drop (n - 1 + 1) = [] := List.drop_of_length_le (by omega)
    rw [hnil] at h
    rw [getElem!_pos xs (n - 1) hlt]
    exact h
  have hsplit : xs = xs.take (n - 1) ++ [xs[n - 1]!] := by
    have h := List.take_append_drop (n - 1) xs
    rw [hdrop] at h; exact h.symm
  intro h0
  have hval_lt : k < 2 ^ (64 * (n - 1)) := by
    rw [← hval, hsplit, limbsVal_append, h0]
    simp only [limbsVal_cons, limbsVal_nil, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero,
      Nat.zero_add]
    have ht := limbsVal_lt_pow (xs.take (n - 1))
    have htl : (xs.take (n - 1)).length = n - 1 := by simp [List.length_take]; omega
    rwa [htl] at ht
  have hbad : limbLenNat k ≤ n - 1 := by
    unfold limbLenNat
    simp only [hk, ↓reduceIte]
    have hlog := (Nat.log2_lt hk).mpr hval_lt
    have : k.log2 / 64 < n - 1 := Nat.div_lt_of_lt_mul (by omega)
    omega
  omega

private theorem muldiv_tdiv_nonpos_neg_nonneg {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) :
    a.tdiv b ≤ 0 := by
  rcases a with m | m
  · have : m = 0 := by simp [Int.ofNat_eq_natCast] at ha; omega
    subst this; cases b <;> simp [Int.tdiv]
  · rcases b with k | k
    · rcases k with _ | k
      · simp [Int.tdiv]
      · exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    · simp only [Int.negSucc_eq] at hb; omega

public theorem l2e_muldiv_tdiv_facts (a b : Int) (_hb : b ≠ 0) :
    (a.tdiv b).natAbs = a.natAbs / b.natAbs ∧
    (a.natAbs / b.natAbs ≠ 0 → ((a.tdiv b < 0) ↔ ((a < 0) ≠ (b < 0)))) := by
  have h1 : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  refine ⟨h1, fun hnz => ?_⟩
  have hne : a.tdiv b ≠ 0 := fun h0 => hnz (by rw [← h1, h0]; rfl)
  by_cases ha : 0 ≤ a <;> by_cases hb' : 0 ≤ b
  · have hs : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha hb'
    simp [show ¬a < 0 by omega, show ¬b < 0 by omega]; omega
  · have hs : a.tdiv b ≤ 0 := Int.tdiv_nonpos_of_nonneg_of_nonpos ha (by omega)
    simp [show ¬a < 0 by omega, show b < 0 by omega]; omega
  · have hs : a.tdiv b ≤ 0 := muldiv_tdiv_nonpos_neg_nonneg (by omega) hb'
    simp [show a < 0 by omega, show ¬b < 0 by omega]; omega
  · have hs : 0 ≤ a.tdiv b := Int.tdiv_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp [show a < 0 by omega, show b < 0 by omega]; omega

public theorem l2e_muldiv_tmod_facts (a b : Int) :
    (a.tmod b).natAbs = a.natAbs % b.natAbs ∧
    (a.natAbs % b.natAbs ≠ 0 → ((a.tmod b < 0) ↔ a < 0)) := by
  refine ⟨Int.natAbs_tmod a b, fun hnz => ?_⟩
  cases a with
  | ofNat m =>
    have : (Int.ofNat m).tmod b = ↑(m % b.natAbs) := by cases b <;> rfl
    rw [this]; simp only [Int.ofNat_eq_natCast]; omega
  | negSucc m =>
    have hm_pos : 0 < (m + 1) % b.natAbs := by
      have : (m + 1) % b.natAbs ≠ 0 := by simpa [Int.natAbs] using hnz
      omega
    have : (Int.negSucc m).tmod b = -↑((m + 1) % b.natAbs) := by cases b <;> rfl
    rw [this]; simp only [Int.negSucc_eq]; omega

public theorem l2e_muldiv_ediv_emod_facts (a b : Int) (hb : b ≠ 0) :
    ((¬a < 0 ∨ a.natAbs % b.natAbs = 0) →
      a.ediv b = a.tdiv b ∧ a.emod b = ((a.natAbs % b.natAbs : Nat) : Int)) ∧
    ((a < 0 ∧ a.natAbs % b.natAbs ≠ 0) →
      (a.ediv b).natAbs = a.natAbs / b.natAbs + 1 ∧
      ((a.ediv b < 0) ↔ ((a < 0) ≠ (b < 0))) ∧
      a.emod b = ((b.natAbs - a.natAbs % b.natAbs : Nat) : Int)) := by
  have heq : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have hteq : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b
  have htm_abs : (a.tmod b).natAbs = a.natAbs % b.natAbs := Int.natAbs_tmod a b
  have htd_abs : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  have hem_ge : 0 ≤ a.emod b := Int.emod_nonneg a hb
  have hem_lt : a.emod b < (b.natAbs : Int) := Int.emod_lt a hb
  have hmul_sub : b * (a.ediv b - a.tdiv b) = a.tmod b - a.emod b := by
    rw [Int.mul_sub]; omega
  constructor
  · intro h
    rcases h with ha | hmod0
    · cases a with
      | ofNat m =>
        have hed : (Int.ofNat m).ediv b = (Int.ofNat m).tdiv b := by cases b <;> rfl
        have hem : (Int.ofNat m).emod b = ((m % b.natAbs : Nat) : Int) := by cases b <;> rfl
        exact ⟨hed, hem⟩
      | negSucc m =>
        have : Int.negSucc m < 0 := by simp [Int.negSucc_eq]
        exact absurd this ha
    · have htm0 : a.tmod b = 0 := by omega
      have hmul_nat : b.natAbs * (a.ediv b - a.tdiv b).natAbs = (a.emod b).natAbs := by
        rw [← Int.natAbs_mul, hmul_sub, htm0, Int.zero_sub, Int.natAbs_neg]
      have hdiff0 : (a.ediv b - a.tdiv b).natAbs = 0 := by
        by_cases h0 : (a.ediv b - a.tdiv b).natAbs = 0
        · exact h0
        · have : 1 ≤ (a.ediv b - a.tdiv b).natAbs := by omega
          have := Nat.mul_le_mul_left b.natAbs this
          omega
      have hed : a.ediv b = a.tdiv b := by omega
      have hem : a.emod b = 0 := by
        rw [hed] at hmul_sub; simp only [Int.sub_self, Int.mul_zero] at hmul_sub; omega
      exact ⟨hed, by rw [hem, hmod0]; rfl⟩
  · intro ⟨ha0, hmodnz⟩
    have htm_neg : a.tmod b = -((a.natAbs % b.natAbs : Nat) : Int) := by
      cases a with
      | ofNat m => simp only [Int.ofNat_eq_natCast] at ha0; omega
      | negSucc m =>
        have : (Int.negSucc m).tmod b = -(((m + 1) % b.natAbs : Nat) : Int) := by
          cases b <;> rfl
        exact this
    have hlt_mod : a.natAbs % b.natAbs < b.natAbs :=
      Nat.mod_lt _ (Int.natAbs_pos.mpr hb)
    have hmul_nat : b.natAbs * (a.ediv b - a.tdiv b).natAbs = (a.tmod b - a.emod b).natAbs := by
      rw [← Int.natAbs_mul, hmul_sub]
    have hpos : 0 < (a.ediv b - a.tdiv b).natAbs := by
      by_cases h0 : (a.ediv b - a.tdiv b).natAbs = 0
      · rw [h0, Nat.mul_zero] at hmul_nat; omega
      · omega
    have hlt2 : (a.ediv b - a.tdiv b).natAbs < 2 := by
      by_cases h2 : 2 ≤ (a.ediv b - a.tdiv b).natAbs
      · have := Nat.mul_le_mul_left b.natAbs h2; omega
      · omega
    have heq1 : (a.ediv b - a.tdiv b).natAbs = 1 := by omega
    have hneg_prod : a.tmod b - a.emod b = -(b.natAbs : Int) := by
      have : (a.tmod b - a.emod b).natAbs = b.natAbs := by rw [← hmul_nat, heq1, Nat.mul_one]
      omega
    have hem_eq : a.emod b = ((b.natAbs - a.natAbs % b.natAbs : Nat) : Int) := by omega
    have hdiv_step : b * (a.ediv b - a.tdiv b) = -(b.natAbs : Int) := by omega
    generalize hq : a.natAbs / b.natAbs = q at htd_abs ⊢
    by_cases hb0 : 0 ≤ b
    · have hbn : b = (b.natAbs : Int) := by omega
      have h1 : b * (a.ediv b - a.tdiv b) = b * (-1) := by rw [hdiv_step, ← hbn]; omega
      have hed_eq : a.ediv b = a.tdiv b - 1 := by
        have := Int.eq_of_mul_eq_mul_left hb h1; omega
      have hnp : a.tdiv b ≤ 0 := muldiv_tdiv_nonpos_neg_nonneg (by omega) hb0
      have htd : a.tdiv b = -(q : Int) := by omega
      rw [htd] at hed_eq
      refine ⟨by omega, ?_, hem_eq⟩
      simp [ha0, show ¬b < 0 by omega]; omega
    · have hbn : b = -(b.natAbs : Int) := by omega
      have h1 : b * (a.ediv b - a.tdiv b) = b * 1 := by rw [hdiv_step, ← hbn]; omega
      have hed_eq : a.ediv b = a.tdiv b + 1 := by
        have := Int.eq_of_mul_eq_mul_left hb h1; omega
      have hnn : 0 ≤ a.tdiv b := Int.tdiv_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have htd : a.tdiv b = (q : Int) := by omega
      rw [htd] at hed_eq
      refine ⟨by omega, ?_, hem_eq⟩
      simp [ha0, show b < 0 by omega]; omega

public theorem l2e_muldiv_trim_facts (xs : List (BitVec 64)) : ∀ n, n ≤ xs.length →
    trimLenLoop xs n ≤ n ∧
    limbsVal (xs.take (trimLenLoop xs n)) = limbsVal (xs.take n) ∧
    trimLenLoop xs n = limbLenNat (limbsVal (xs.take n)) ∧
    trimLenLoop xs (trimLenLoop xs n) = trimLenLoop xs n
  | 0, _ => by simp [trimLenLoop, limbLenNat]
  | k + 1, hk => by
    have hk_le : k ≤ xs.length := by omega
    have ih := l2e_muldiv_trim_facts xs k hk_le
    have htake : xs.take (k + 1) = xs.take k ++ [xs[k]!] := by
      rw [List.take_succ_eq_append_getElem (by omega), getElem!_pos xs k (by omega)]
    have hval_step : limbsVal (xs.take (k + 1)) =
        limbsVal (xs.take k) + (xs[k]!).toNat * 2 ^ (64 * k) := by
      rw [htake, limbsVal_append]
      simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero,
        List.length_take_of_le hk_le, Nat.mul_comm (2 ^ (64 * k))]
    by_cases hxe : xs[k]! = 0#64
    · have ht : trimLenLoop xs (k + 1) = trimLenLoop xs k := by
        simp only [trimLenLoop, hxe, beq_self_eq_true, ↓reduceIte]
      have hvs : limbsVal (xs.take (k + 1)) = limbsVal (xs.take k) := by
        rw [hval_step, hxe]; simp
      rw [ht, hvs]
      exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    · have hneq : (xs[k]! == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact hxe
      have ht : trimLenLoop xs (k + 1) = k + 1 := by
        simp only [trimLenLoop, hneq, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < (xs[k]!).toNat := by
        by_cases h0 : (xs[k]!).toNat = 0
        · exact absurd (BitVec.eq_of_toNat_eq (h0.trans (by simp : (0 : Nat) = (0#64).toNat))) hxe
        · omega
      have hge : 2 ^ (64 * k) ≤ limbsVal (xs.take (k + 1)) := by
        rw [hval_step]
        have : 2 ^ (64 * k) ≤ (xs[k]!).toNat * 2 ^ (64 * k) :=
          Nat.le_mul_of_pos_left _ hpos
        omega
      have hlt : limbsVal (xs.take (k + 1)) < 2 ^ (64 * (k + 1)) := by
        have h1 := limbsVal_lt_pow (xs.take (k + 1))
        rwa [List.length_take_of_le hk] at h1
      have hnz : limbsVal (xs.take (k + 1)) ≠ 0 := by
        have : 0 < 2 ^ (64 * k) := Nat.pow_pos (by decide); omega
      have hlen_eq : limbLenNat (limbsVal (xs.take (k + 1))) = k + 1 := by
        unfold limbLenNat
        simp only [hnz, ↓reduceIte]
        have hlog1 : 64 * k ≤ (limbsVal (xs.take (k + 1))).log2 :=
          (Nat.le_log2 hnz).mpr hge
        have hlog2 : (limbsVal (xs.take (k + 1))).log2 < 64 * (k + 1) :=
          (Nat.log2_lt hnz).mpr hlt
        omega
      rw [ht]
      refine ⟨by omega, rfl, hlen_eq.symm, ht⟩

public theorem l2e_muldiv_xor_bits (a b : Int) :
    (if a < 0 then 1#64 else 0#64) ^^^ (if b < 0 then 1#64 else 0#64) =
      if (a < 0) ≠ (b < 0) then 1#64 else 0#64 := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb] <;> decide

public theorem muldiv_finish_hk {Q : Post [i64]} {rt scr : BitVec 64}
    {st st' : RtC0State} {scrLimbs : List (BitVec 64)} {objs objs' : List LcnfObj}
    {aVal bVal z : Int} {res : BitVec 64} {sA' sB' sRest' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hk : ∀ (res' : BitVec 64) (st'' : RtC0State) (scrLimbs' : List (BitVec 64))
      (objs'' : List LcnfObj) (m'' : Mem 64),
      st''.PreservesMeta st → st''.rem ≤ st.rem → BigNumRtWf rt st'' scr scrLimbs' →
      intRep res' z objs'' → (∀ o ∈ objs, o ∈ objs'') →
      (bigNumRtInv rt st'' scr scrLimbs' ⋆ lcnfHeap objs'' ⋆ R) m'' → Q (res', ()) m'')
    (hsA : sA'.length = limbLenNat aVal.natAbs)
    (hsB : sB'.length = limbLenNat bVal.natAbs)
    (hscr_eq : sA'.length + sB'.length + sRest'.length = scrLimbs.length)
    (hpm : st'.PreservesMeta st) (hrem : st'.rem ≤ st.rem) (hb' : st'.Bounded48)
    (hres : intRep res z objs') (hpres : ∀ o ∈ objs, o ∈ objs')
    (hm' : (rtC0Inv rt st' ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
      array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * limbLenNat aVal.natAbs)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (limbLenNat aVal.natAbs + limbLenNat bVal.natAbs)))
        sRest' ⋆ lcnfHeap objs' ⋆ R) m') :
    Q (res, ()) m' := by
  have hlen_app : (sA' ++ sB' ++ sRest').length = scrLimbs.length := by
    simp only [List.length_append] at *; omega
  apply hk res st' (sA' ++ sB' ++ sRest') objs' m' hpm hrem
    (l2e_bigNumRtWf_with_state_len hwf hb' hlen_app) hres hpres
  have hj := array64_join3 scr sA' sB' sRest'
    (limbLenNat aVal.natAbs) (limbLenNat bVal.natAbs) hsA hsB
  unfold bigNumRtInv
  rw [hlen_app, ← hj]
  framecalc

public theorem muldiv_divmod_compute_wp {Γ : Env}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {Q : Post [i64]} {X : XPost} {scr : BitVec 64}
    {na nb : Nat} {aVal bVal : Int}
    {sA' sB' sQ sR : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (body : Cont [i64, i64])
    (hb_pos : 0 < nb) (hb_nz : bVal ≠ 0)
    (ha_lt : na < 2 ^ 60) (hb_lt : nb < 2 ^ 60)
    (hna_eq : na = limbLenNat aVal.natAbs) (hnb_eq : nb = limbLenNat bVal.natAbs)
    (ha_len : sA'.length = na) (ha_val : limbsVal sA' = aVal.natAbs)
    (hb_len : sB'.length = nb) (hb_val : limbsVal sB' = bVal.natAbs)
    (hq_len : sQ.length = na) (hr_len : sR.length = nb)
    (hm : (array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)) sR ⋆ F) m)
    (hk : ∀ (qLen rLen : Nat) (sQ' sR' : List (BitVec 64)) (m' : Mem 64),
      let qNat := aVal.natAbs / bVal.natAbs
      let rNat := aVal.natAbs % bVal.natAbs
      qLen = limbLenNat qNat → rLen = limbLenNat rNat →
      qLen ≤ na → rLen ≤ nb →
      trimLenLoop sQ' qLen = qLen → limbsVal (sQ'.take qLen) = qNat →
      trimLenLoop sR' rLen = rLen → limbsVal (sR'.take rLen) = rNat →
      sQ'.length = na → sR'.length = nb →
      (array64 scr sA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)) sR' ⋆ F) m' →
      body (BitVec.ofNat 64 qLen, BitVec.ofNat 64 rLen, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
       Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb), ())
      fun p =>
      .let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_1 =>
      .let_ ⟨OpCode.slt i64, (Arg.var p.fst, Arg.var p_1.fst, ())⟩ fun p_2 =>
      .jnz (Arg.var p_2.fst)
        (.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)),
           Arg.var scr, Arg.var (BitVec.ofNat 64 na), ())
          fun _ => .jump body (Arg.imm 0, Arg.var (BitVec.ofNat 64 na), ()))
        (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
          (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
           Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
           Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))),
           Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)), ())
          fun _ =>
          .call (as := [i64, i64]) (bs := [i64]) "bn_trim"
            (Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var (BitVec.ofNat 64 na), ())
            fun p_q =>
            .call (as := [i64, i64]) (bs := [i64]) "bn_trim"
              (Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)),
               Arg.var (BitVec.ofNat 64 nb), ())
              fun p_r => .jump body (Arg.var p_q.fst, Arg.var p_r.fst, ()))) m := by
  have hna_bv : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnb_bv : (BitVec.ofNat 64 nb).toNat = nb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmCmp : (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      (array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ ⋆
       array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)) sR ⋆ F)) m := by
    framecalc
  apply l2e_bn_cmp_call_wp hCmp (by omega) (by omega) hmCmp
  rw [hna_bv, hnb_bv, List.take_of_length_le (by omega),
    List.take_of_length_le (by omega), ha_val, hb_val]
  dsimp only
  sym =>
    fsteps_nogrp
    · tactic =>
        have hlt : aVal.natAbs < bVal.natAbs := by
          have hc' : (cmpResult64 aVal.natAbs bVal.natAbs).slt 0#64 = true := by simpa using hc
          unfold cmpResult64 at hc'
          by_cases hlt' : aVal.natAbs < bVal.natAbs
          · exact hlt'
          · by_cases heq' : aVal.natAbs = bVal.natAbs
            · simp [heq'] at hc'
            · have hgt' : aVal.natAbs > bVal.natAbs := by omega
              simp [hlt', hgt'] at hc'
        have hna_le_nb : na ≤ nb := by
          rw [hna_eq, hnb_eq]
          exact limbLenNat_mono (Nat.le_of_lt hlt)
        have hmCp : (array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)) sR ⋆
            array64 scr sA' ⋆
            (array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
             array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ ⋆ F)) m := by
          framecalc using hmCmp
        apply bn_copy_call_wp hCopy (by omega) (by omega) hmCp
        intro m' hm'
        sym =>
          fsteps_nogrp
          · tactic =>
              let sR' := sA'.take (BitVec.ofNat 64 na).toNat ++ sR.drop (BitVec.ofNat 64 na).toNat
              have hsR'_len : sR'.length = nb := by
                simp [sR', List.length_append, hna_bv, ha_len, hr_len]; omega
              have htakeA : sR'.take na = sA' := by
                have ht : sA'.take na = sA' := List.take_of_length_le (by omega)
                simp only [sR', hna_bv, ht]
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hsR'_val : limbsVal (sR'.take na) = aVal.natAbs % bVal.natAbs := by
                rw [htakeA, ha_val, Nat.mod_eq_of_lt hlt]
              have htrimR : trimLenLoop sR' na = na :=
                l2e_trimLenLoop_of_le (by omega)
                  (by rw [hsR'_val, Nat.mod_eq_of_lt hlt]; exact hna_eq)
              have hq0 : 0 = limbLenNat (aVal.natAbs / bVal.natAbs) := by
                rw [Nat.div_eq_of_lt hlt]; rfl
              have hqs0 : limbsVal (sQ.take 0) = aVal.natAbs / bVal.natAbs := by
                rw [Nat.div_eq_of_lt hlt]; rfl
              exact hk 0 na sQ sR' m' hq0 (by rw [Nat.mod_eq_of_lt hlt]; exact hna_eq)
                (by omega) hna_le_nb
                (by simp [trimLenLoop]) hqs0 htrimR hsR'_val hq_len hsR'_len (by framecalc)
    · tactic =>
        have hle : bVal.natAbs ≤ aVal.natAbs := by
          by_cases hle' : bVal.natAbs ≤ aVal.natAbs
          · exact hle'
          · have hlt' : aVal.natAbs < bVal.natAbs := by omega
            have h1 : (cmpResult64 aVal.natAbs bVal.natAbs).slt 0#64 = true := by
              simp [cmpResult64, hlt']
            rw [h1] at hc; cases hc
        have ha_pos : 0 < na := by
          rw [hna_eq]
          exact limbLenNat_pos_iff.mpr (by omega)
        have hlast : sB'[nb - 1]! ≠ 0#64 :=
          l2e_muldiv_last_limb_ne_zero hb_len hb_val hnb_eq (Int.natAbs_ne_zero.mpr hb_nz)
        have hmDiv : (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
            array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ ⋆
            array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) +
              BitVec.ofNat 64 (8 * na)) sR ⋆ F) m := by
          framecalc using hmCmp
        apply l2e_bn_divmod_call_wp hDivMod (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by rw [hnb_bv]; exact hlast) hmDiv
        intro sQ' sR' m1 hsQ'_len hsR'_len hq_val hr_val hm1
        rw [hna_bv, hnb_bv] at hq_val hr_val
        repeat rw [List.take_of_length_le (by omega)] at hq_val hr_val
        rw [ha_val, hb_val] at hq_val hr_val
        have hmTq : (array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ' ⋆
            (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
             array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) + BitVec.ofNat 64 (8 * na)) sR' ⋆ F))
            m1 := by
          framecalc
        apply l2e_bn_trim_call_wp hTrim (by rw [hna_bv]; omega) hmTq
        have hmTr : (array64 (scr + BitVec.ofNat 64 (8 * (na + nb)) +
              BitVec.ofNat 64 (8 * na)) sR' ⋆
            (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
             array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sQ' ⋆ F)) m1 := by
          framecalc using hm1
        apply l2e_bn_trim_call_wp hTrim (by rw [hnb_bv]; omega) hmTr
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [hna_bv, hnb_bv]
              have htQ := l2e_muldiv_trim_facts sQ' na (by omega)
              have htR := l2e_muldiv_trim_facts sR' nb (by omega)
              have htakeQ : sQ'.take na = sQ' := List.take_of_length_le (by omega)
              have htakeR : sR'.take nb = sR' := List.take_of_length_le (by omega)
              rw [htakeQ, hq_val] at htQ
              rw [htakeR, hr_val] at htR
              exact hk (trimLenLoop sQ' na) (trimLenLoop sR' nb) sQ' sR' m1
                htQ.2.2.1 htR.2.2.1 htQ.1 htR.1 htQ.2.2.2 htQ.2.1 htR.2.2.2 htR.2.1
                (by omega) (by omega) (by framecalc using hm1)

private theorem muldiv_from_limbs_ret {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt buf : BitVec 64} {negArg : Arg Val i64} {n : Nat}
    {st : RtC0State} {xs : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64} {z : Int}
    (hn_lt : n < 2 ^ 60) (hn_le : n ≤ xs.length) (hn_eq : n = limbLenNat z.natAbs)
    (hb : st.Bounded48) (htrim : trimLenLoop xs n = n)
    (hx_val : limbsVal (xs.take n) = z.natAbs)
    (hneg_val : negArg.val = if z < 0 then 1#64 else 0#64)
    (hz_max : limbLenNat z.natAbs ≤ mpzMaxLimbs)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) →
      canAllocBytes st (16 + 8 * limbLenNat z.natAbs))
    (hm : (rtC0Inv rt st ⋆ array64 buf xs ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      (rtC0Inv rt st' ⋆ array64 buf xs ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
      (Arg.var rt, negArg, Arg.var buf, Arg.var (BitVec.ofNat 64 n), ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have hn_max : n ≤ mpzMaxLimbs := by rw [hn_eq]; exact hz_max
  have halloc' : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * n) := by
    rw [hn_eq]; exact halloc
  have hval : (if n = 0 then (0 : Int)
      else if negArg.val = 0#64 then (limbsVal (xs.take n) : Int)
      else -(limbsVal (xs.take n) : Int)) = z := by
    by_cases hn0 : n = 0
    · have hll0 : limbLenNat z.natAbs = 0 := hn_eq.symm.trans hn0
      have hz0 : z.natAbs = 0 := by
        by_cases hnz : z.natAbs = 0
        · exact hnz
        · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hnz); omega
      simp only [hn0, ↓reduceIte]; omega
    · simp only [hn0, ↓reduceIte, hx_val, hneg_val]
      by_cases hz : z < 0 <;> simp [hz] <;> omega
  apply l2e_int_bn_int_from_limbs_call_wp hIntFromLimbs hn_lt hn_le hn_max hb htrim
    hval halloc' hm
  intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
  sym =>
    fsteps_nogrp
    ftactic => exact hk res st' objs' m' hpm hrem hb' hrep' hpres' hm'

private theorem muldiv_tdiv_group_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt bufB bufQ bufR bufOut : BitVec 64}
    {na nb qLen : Nat} {aVal bVal z : Int}
    {st : RtC0State} {sB' sQ' sR' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hb_nz : bVal ≠ 0) (hz_t : z = aVal.tdiv bVal)
    (hna_lt : na < 2 ^ 60) (hq_le : qLen ≤ na)
    (hq_len_eq : qLen = limbLenNat (aVal.natAbs / bVal.natAbs))
    (hq_trim : trimLenLoop sQ' qLen = qLen)
    (hq_val : limbsVal (sQ'.take qLen) = aVal.natAbs / bVal.natAbs)
    (hsQ_len : sQ'.length = na) (hsR_len : sR'.length = nb)
    (hwf_b : st.Bounded48) (hz_max : limbLenNat z.natAbs ≤ mpzMaxLimbs)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) →
      canAllocBytes st (16 + 8 * limbLenNat z.natAbs))
    (hm : (rtC0Inv rt st ⋆ array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆
      array64 bufOut sOut ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sQ'' sR'' sOut'' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      sQ''.length = na → sR''.length = nb → sOut''.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 bufB sB' ⋆ array64 bufQ sQ'' ⋆ array64 bufR sR'' ⋆
        array64 bufOut sOut'' ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _Js => Blocks.cons (fun p_32 =>
          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
            (Arg.var rt, Arg.var p_32.fst, Arg.var bufQ, Arg.var (BitVec.ofNat 64 qLen), ())
            fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 qLen), Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
          (.let_ ⟨OpCode.xor i64,
              (Arg.var (if aVal < 0 then 1#64 else 0#64),
               Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
          .jump Js.fst (Arg.var p.fst, ()))) m := by
  have htd := l2e_muldiv_tdiv_facts aVal bVal hb_nz
  have hz_nat : z.natAbs = aVal.natAbs / bVal.natAbs := by rw [hz_t]; exact htd.1
  apply wp_join_group (fun xs m' => xs = (if z < 0 then 1#64 else 0#64, ()) ∧ m' = m)
  · intro _ xs m_j ⟨hxs, hm_eq⟩
    subst m_j; rw [hxs]
    have hmQ : (rtC0Inv rt st ⋆ array64 bufQ sQ' ⋆ lcnfHeap objs ⋆
        (array64 bufB sB' ⋆ array64 bufR sR' ⋆ array64 bufOut sOut ⋆ F)) m := by framecalc
    apply muldiv_from_limbs_ret hIntFromLimbs (by omega) (by omega)
      (by rw [hq_len_eq, hz_nat]) hwf_b hq_trim (by rw [hq_val, hz_nat]) rfl hz_max halloc hmQ
    intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
    exact hk res st' objs' sQ' sR' sOut m' hpm hrem hb' hrep' hpres' hsQ_len hsR_len rfl
      (by framecalc)
  · intro _ _
    sym =>
      fsteps_nogrp
      · tactic =>
          have hq0 : qLen = 0 := l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
          have hz0 : ¬z < 0 := by
            have hdiv0 : aVal.natAbs / bVal.natAbs = 0 := by
              by_cases hd : aVal.natAbs / bVal.natAbs = 0
              · exact hd
              · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hd); omega
            have : z.natAbs = 0 := by omega
            omega
          refine ⟨Prod.ext ?_ rfl, rfl⟩
          simp [hz0]
      · tactic =>
          have hq_ne : qLen ≠ 0 := fun h0 => ‹¬BitVec.ofNat 64 qLen = 0› (by simp [h0])
          have hd_ne : aVal.natAbs / bVal.natAbs ≠ 0 := fun h0 => by
            rw [h0] at hq_len_eq; simp [limbLenNat] at hq_len_eq; exact hq_ne hq_len_eq
          have hneg_iff : z < 0 ↔ ¬(aVal < 0) = (bVal < 0) := by rw [hz_t]; exact htd.2 hd_ne
          refine ⟨Prod.ext ?_ rfl, rfl⟩
          rw [l2e_muldiv_xor_bits]
          by_cases hzs : z < 0
          · simp [hzs, hneg_iff.mp hzs]
          · have heq : (aVal < 0) = (bVal < 0) :=
              Classical.byContradiction fun hne => hzs (hneg_iff.mpr hne)
            simp [hzs, heq]

private theorem muldiv_tmod_group_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {Q : Post [i64]} {X : XPost} {rt bufB bufQ bufR bufOut : BitVec 64}
    {na nb rLen : Nat} {aVal bVal z : Int}
    {st : RtC0State} {sB' sQ' sR' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hz_t : z = aVal.tmod bVal) (hnb_lt : nb < 2 ^ 60) (hr_le : rLen ≤ nb)
    (hr_len_eq : rLen = limbLenNat (aVal.natAbs % bVal.natAbs))
    (hr_trim : trimLenLoop sR' rLen = rLen)
    (hr_val : limbsVal (sR'.take rLen) = aVal.natAbs % bVal.natAbs)
    (hsQ_len : sQ'.length = na) (hsR_len : sR'.length = nb)
    (hwf_b : st.Bounded48) (hz_max : limbLenNat z.natAbs ≤ mpzMaxLimbs)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) →
      canAllocBytes st (16 + 8 * limbLenNat z.natAbs))
    (hm : (rtC0Inv rt st ⋆ array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆
      array64 bufOut sOut ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sQ'' sR'' sOut'' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      sQ''.length = na → sR''.length = nb → sOut''.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 bufB sB' ⋆ array64 bufQ sQ'' ⋆ array64 bufR sR'' ⋆
        array64 bufOut sOut'' ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _Js => Blocks.cons (fun p_33 =>
          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
            (Arg.var rt, Arg.var p_33.fst, Arg.var bufR, Arg.var (BitVec.ofNat 64 rLen), ())
            fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
          (.jump Js.fst (Arg.var (if aVal < 0 then 1#64 else 0#64), ()))) m := by
  have htm := l2e_muldiv_tmod_facts aVal bVal
  have hz_nat : z.natAbs = aVal.natAbs % bVal.natAbs := by rw [hz_t]; exact htm.1
  apply wp_join_group (fun xs m' => xs = (if z < 0 then 1#64 else 0#64, ()) ∧ m' = m)
  · intro _ xs m_j ⟨hxs, hm_eq⟩
    subst m_j; rw [hxs]
    have hmR : (rtC0Inv rt st ⋆ array64 bufR sR' ⋆ lcnfHeap objs ⋆
        (array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufOut sOut ⋆ F)) m := by framecalc
    apply muldiv_from_limbs_ret hIntFromLimbs (by omega) (by omega)
      (by rw [hr_len_eq, hz_nat]) hwf_b hr_trim (by rw [hr_val, hz_nat]) rfl hz_max halloc hmR
    intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
    exact hk res st' objs' sQ' sR' sOut m' hpm hrem hb' hrep' hpres' hsQ_len hsR_len rfl
      (by framecalc)
  · intro _ _
    sym =>
      fsteps_nogrp
      · tactic =>
          have hr0 : rLen = 0 := l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
          have hz0 : ¬z < 0 := by
            have hmod0 : aVal.natAbs % bVal.natAbs = 0 := by
              by_cases hd : aVal.natAbs % bVal.natAbs = 0
              · exact hd
              · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hd); omega
            have : z.natAbs = 0 := by omega
            omega
          refine ⟨Prod.ext ?_ rfl, rfl⟩
          simp [hz0]
      · tactic =>
          have hr_ne : rLen ≠ 0 := fun h0 => ‹¬BitVec.ofNat 64 rLen = 0› (by simp [h0])
          have hm_ne : aVal.natAbs % bVal.natAbs ≠ 0 := fun h0 => by
            rw [h0] at hr_len_eq; simp [limbLenNat] at hr_len_eq; exact hr_ne hr_len_eq
          have hneg_iff : z < 0 ↔ aVal < 0 := by rw [hz_t]; exact htm.2 hm_ne
          refine ⟨Prod.ext ?_ rfl, rfl⟩
          by_cases hzs : z < 0
          · simp [hzs, hneg_iff.mp hzs]
          · have : ¬aVal < 0 := fun ha => hzs (hneg_iff.mpr ha)
            simp [hzs, this]

private theorem muldiv_ediv_group_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
    {Q : Post [i64]} {X : XPost} {rt bufB bufQ bufR bufOut : BitVec 64}
    {na nb qLen rLen : Nat} {aVal bVal z : Int}
    {st : RtC0State} {sB' sQ' sR' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hb_nz : bVal ≠ 0) (hz_eq : z = aVal.ediv bVal)
    (hna_lt : na < 2 ^ 60) (hnb_lt : nb < 2 ^ 60) (hq_le : qLen ≤ na) (hr_le : rLen ≤ nb)
    (hq_len_eq : qLen = limbLenNat (aVal.natAbs / bVal.natAbs))
    (hr_len_eq : rLen = limbLenNat (aVal.natAbs % bVal.natAbs))
    (hq_trim : trimLenLoop sQ' qLen = qLen)
    (hq_val : limbsVal (sQ'.take qLen) = aVal.natAbs / bVal.natAbs)
    (hsQ_len : sQ'.length = na) (hsR_len : sR'.length = nb)
    (hsOut_le : max na nb + 2 ≤ sOut.length)
    (hwf_b : st.Bounded48) (hz_max : limbLenNat z.natAbs ≤ mpzMaxLimbs)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) →
      canAllocBytes st (16 + 8 * limbLenNat z.natAbs))
    (hm : (rtC0Inv rt st ⋆ array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆
      array64 bufOut sOut ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sQ'' sR'' sOut'' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      sQ''.length = na → sR''.length = nb → sOut''.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 bufB sB' ⋆ array64 bufQ sQ'' ⋆ array64 bufR sR'' ⋆
        array64 bufOut sOut'' ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _Js => Blocks.cons (fun _ =>
          .group (sig := [[i64]])
            (fun _Js_1 => Blocks.cons (fun p_35 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                (Arg.var rt, Arg.var p_35.fst, Arg.var bufQ,
                 Arg.var (BitVec.ofNat 64 qLen), ())
                fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 qLen), Arg.imm 0, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
              (.let_ ⟨OpCode.xor i64,
                  (Arg.var (if aVal < 0 then 1#64 else 0#64),
                   Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
              .jump Js.fst (Arg.var p.fst, ()))) Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.ne i64,
            (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.imm 0, ())⟩ fun p_34 =>
        .jnz (Arg.var p_34.fst)
          (.let_ ⟨OpCode.ne i64, (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())⟩ fun p_35 =>
          .jnz (Arg.var p_35.fst)
            (.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
              (Arg.var bufQ, Arg.var (BitVec.ofNat 64 qLen), Arg.var bufOut, ())
              fun p_36 =>
              .let_ ⟨OpCode.xor i64,
                  (Arg.var (if aVal < 0 then 1#64 else 0#64),
                   Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p_37 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                (Arg.var rt, Arg.var p_37.fst, Arg.var bufOut, Arg.var p_36.fst, ())
                fun p => .ret (Arg.var p.fst, ()))
            (.jump Js.fst ()))
          (.jump Js.fst ())) m := by
  have hed := l2e_muldiv_ediv_emod_facts aVal bVal hb_nz
  apply wp_join_group (fun _ m' => (¬aVal < 0 ∨ aVal.natAbs % bVal.natAbs = 0) ∧ m' = m)
  · intro _ _ m_j ⟨hcase, hm_eq⟩
    subst m_j
    have ⟨hed_t, _⟩ := hed.1 hcase
    exact muldiv_tdiv_group_wp hIntFromLimbs hb_nz (hz_eq.trans hed_t) hna_lt hq_le hq_len_eq
      hq_trim hq_val hsQ_len hsR_len hwf_b hz_max halloc hm hk
  · intro _ _
    sym =>
      fsteps_nogrp
      · tactic =>
          have ha0 : aVal < 0 := by
            have hne : (if aVal < 0 then 1#64 else 0#64) ≠ 0#64 := by
              simpa using ‹¬(if aVal < 0 then 1#64 else 0#64) = 0›
            by_cases h : aVal < 0
            · exact h
            · simp [h] at hne
          have hr_ne : rLen ≠ 0 := fun h0 => ‹¬BitVec.ofNat 64 rLen = 0› (by simp [h0])
          have hm_ne : aVal.natAbs % bVal.natAbs ≠ 0 := fun h0 => by
            rw [h0] at hr_len_eq; simp [limbLenNat] at hr_len_eq; exact hr_ne hr_len_eq
          have ⟨hz_abs, hz_sign, _⟩ := hed.2 ⟨ha0, hm_ne⟩
          rw [← hz_eq] at hz_abs hz_sign
          have hq_bv : (BitVec.ofNat 64 qLen).toNat = qLen := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hmA1 : (array64 bufQ sQ' ⋆ array64 bufOut sOut ⋆
              (rtC0Inv rt st ⋆ array64 bufB sB' ⋆ array64 bufR sR' ⋆
               lcnfHeap objs ⋆ F)) m := by framecalc
          apply l2e_bn_add_one_call_wp hAddOne (by omega) (by omega) (by omega) hmA1
          intro sOut' m1 sum tn1 hsOut'_len htn_le hsOut'_val hm1
          dsimp only [sum, tn1] at htn_le hsOut'_val ⊢
          rw [hq_bv, hq_val, ← hz_abs] at htn_le hsOut'_val ⊢
          let tn := limbLenNat z.natAbs
          have htn_max : tn ≤ mpzMaxLimbs := hz_max
          have htn_lt : tn < 2 ^ 60 := by unfold mpzMaxLimbs at htn_max; omega
          have htrim : trimLenLoop sOut' tn = tn :=
            l2e_trimLenLoop_of_le (by rw [hsOut'_len]; exact htn_le) (by rw [hsOut'_val])
          have hneg_val : (Arg.var ((if aVal < 0 then 1#64 else 0#64) ^^^
              (if bVal < 0 then 1#64 else 0#64)) : Arg Val i64).val =
              if z < 0 then 1#64 else 0#64 := by
            dsimp only [Arg.val]; rw [l2e_muldiv_xor_bits]
            by_cases hneg : z < 0
            · simp [hneg, hz_sign.mp hneg]
            · have heq : (aVal < 0) = (bVal < 0) :=
                Classical.byContradiction fun hne => hneg (hz_sign.mpr hne)
              simp [hneg, heq]
          have hmOut : (rtC0Inv rt st ⋆ array64 bufOut sOut' ⋆ lcnfHeap objs ⋆
              (array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆ F)) m1 := by framecalc
          sym =>
            fsteps_nogrp
            · tactic =>
                apply muldiv_from_limbs_ret hIntFromLimbs htn_lt
                  (by rw [hsOut'_len]; exact htn_le) rfl hwf_b htrim hsOut'_val
                  hneg_val hz_max halloc hmOut
                intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
                exact hk res st' objs' sQ' sR' sOut' m' hpm hrem hb' hrep' hpres'
                  hsQ_len hsR_len hsOut'_len (by framecalc)
      · tactic =>
          have hr0 : rLen = 0 := l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
          have hmod0 : aVal.natAbs % bVal.natAbs = 0 := by
            by_cases hd : aVal.natAbs % bVal.natAbs = 0
            · exact hd
            · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hd); omega
          exact ⟨Or.inr hmod0, rfl⟩
      · tactic =>
          have hna0 : ¬aVal < 0 := by
            have heq0 : (if aVal < 0 then 1#64 else 0#64) = 0#64 := by simpa using hc
            intro ha; simp [ha] at heq0
          exact ⟨Or.inl hna0, rfl⟩

private theorem muldiv_emod_group_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    {Q : Post [i64]} {X : XPost} {rt bufB bufQ bufR bufOut : BitVec 64}
    {na nb rLen : Nat} {aVal bVal z : Int}
    {st : RtC0State} {sB' sQ' sR' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hb_nz : bVal ≠ 0) (hz_eq : z = aVal.emod bVal)
    (hnb_lt : nb < 2 ^ 60) (hr_le : rLen ≤ nb)
    (hr_len_eq : rLen = limbLenNat (aVal.natAbs % bVal.natAbs))
    (hr_trim : trimLenLoop sR' rLen = rLen)
    (hr_val : limbsVal (sR'.take rLen) = aVal.natAbs % bVal.natAbs)
    (hsB_len : sB'.length = nb) (hsB_val : limbsVal sB' = bVal.natAbs)
    (hsQ_len : sQ'.length = na) (hsR_len : sR'.length = nb)
    (hsOut_le : max na nb + 2 ≤ sOut.length)
    (hwf_b : st.Bounded48) (hz_max : limbLenNat z.natAbs ≤ mpzMaxLimbs)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) →
      canAllocBytes st (16 + 8 * limbLenNat z.natAbs))
    (hm : (rtC0Inv rt st ⋆ array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆
      array64 bufOut sOut ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sQ'' sR'' sOut'' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      sQ''.length = na → sR''.length = nb → sOut''.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 bufB sB' ⋆ array64 bufQ sQ'' ⋆ array64 bufR sR'' ⋆
        array64 bufOut sOut'' ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (.group (sig := [[]])
        (fun _Js => Blocks.cons (fun _ =>
          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
            (Arg.var rt, Arg.imm 0, Arg.var bufR, Arg.var (BitVec.ofNat 64 rLen), ())
            fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        fun Js =>
        .let_ ⟨OpCode.eq i64,
            (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.imm 0, ())⟩ fun p_34 =>
        .jnz (Arg.var p_34.fst) (.jump Js.fst ())
          (.let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())⟩ fun p_35 =>
          .jnz (Arg.var p_35.fst) (.jump Js.fst ())
            (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
              (Arg.var bufB, Arg.var (BitVec.ofNat 64 nb),
               Arg.var bufR, Arg.var (BitVec.ofNat 64 rLen), Arg.var bufOut, ())
              fun p_36 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                (Arg.var rt, Arg.imm 0, Arg.var bufOut, Arg.var p_36.fst, ())
                fun p => .ret (Arg.var p.fst, ())))) m := by
  have hed := l2e_muldiv_ediv_emod_facts aVal bVal hb_nz
  apply wp_join_group (fun _ m' => (¬aVal < 0 ∨ aVal.natAbs % bVal.natAbs = 0) ∧ m' = m)
  · intro _ _ m_j ⟨hcase, hm_eq⟩
    subst m_j
    have ⟨_, hem_t⟩ := hed.1 hcase
    have hz_t : z = ((aVal.natAbs % bVal.natAbs : Nat) : Int) := hz_eq.trans hem_t
    have hz_nat : z.natAbs = aVal.natAbs % bVal.natAbs := by rw [hz_t]; exact Int.natAbs_natCast _
    have hz_nneg : ¬z < 0 := by rw [hz_t]; omega
    have hmR : (rtC0Inv rt st ⋆ array64 bufR sR' ⋆ lcnfHeap objs ⋆
        (array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufOut sOut ⋆ F)) m := by framecalc
    apply muldiv_from_limbs_ret hIntFromLimbs (by omega) (by omega)
      (by rw [hr_len_eq, hz_nat]) hwf_b hr_trim (by rw [hr_val, hz_nat])
      (by dsimp only [Arg.val]; simp [hz_nneg])
      hz_max halloc hmR
    intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
    exact hk res st' objs' sQ' sR' sOut m' hpm hrem hb' hrep' hpres' hsQ_len hsR_len rfl
      (by framecalc)
  · intro _ _
    sym =>
      fsteps_nogrp
      · tactic =>
          have hna0 : ¬aVal < 0 := by
            have heq0 : (if aVal < 0 then 1#64 else 0#64) = 0#64 := by simpa using hc
            intro ha; simp [ha] at heq0
          exact ⟨Or.inl hna0, rfl⟩
      · tactic =>
          have hr0 : rLen = 0 := l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
          have hmod0 : aVal.natAbs % bVal.natAbs = 0 := by
            by_cases hd : aVal.natAbs % bVal.natAbs = 0
            · exact hd
            · have := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hd); omega
          exact ⟨Or.inr hmod0, rfl⟩
      · tactic =>
          have ha0 : aVal < 0 := by
            have hne : (if aVal < 0 then 1#64 else 0#64) ≠ 0#64 := by
              simpa using ‹¬(if aVal < 0 then 1#64 else 0#64) = 0›
            by_cases h : aVal < 0
            · exact h
            · simp [h] at hne
          have hr_ne : rLen ≠ 0 := fun h0 => ‹¬BitVec.ofNat 64 rLen = 0› (by simp [h0])
          have hm_ne : aVal.natAbs % bVal.natAbs ≠ 0 := fun h0 => by
            rw [h0] at hr_len_eq; simp [limbLenNat] at hr_len_eq; exact hr_ne hr_len_eq
          have ⟨_, _, hem_val⟩ := hed.2 ⟨ha0, hm_ne⟩
          have hz_t : z = ((bVal.natAbs - aVal.natAbs % bVal.natAbs : Nat) : Int) :=
            hz_eq.trans hem_val
          have hz_nat : z.natAbs = bVal.natAbs - aVal.natAbs % bVal.natAbs := by
            rw [hz_t]; exact Int.natAbs_natCast _
          have hz_nneg : ¬z < 0 := by rw [hz_t]; omega
          have hlt_mod : aVal.natAbs % bVal.natAbs < bVal.natAbs :=
            Nat.mod_lt _ (Int.natAbs_pos.mpr hb_nz)
          have hnb_bv : (BitVec.ofNat 64 nb).toNat = nb := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hr_bv : (BitVec.ofNat 64 rLen).toNat = rLen := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have htakeB : sB'.take nb = sB' := List.take_of_length_le (by omega)
          have hle_sub : limbsVal (sR'.take (BitVec.ofNat 64 rLen).toNat) ≤
              limbsVal (sB'.take (BitVec.ofNat 64 nb).toNat) := by
            rw [hnb_bv, hr_bv, htakeB, hsB_val, hr_val]; omega
          have hmS : (array64 bufB sB' ⋆ array64 bufR sR' ⋆ array64 bufOut sOut ⋆
              (rtC0Inv rt st ⋆ array64 bufQ sQ' ⋆ lcnfHeap objs ⋆ F)) m := by framecalc
          apply l2e_bn_sub_call_wp hSub (by omega) (by omega) (by omega) hle_sub hmS
          intro sOut' m1 diff tn1 hsOut'_len htn_le hsOut'_val hm1
          dsimp only [diff, tn1] at htn_le hsOut'_val ⊢
          rw [hnb_bv, hr_bv, htakeB, hsB_val, hr_val, ← hz_nat] at htn_le hsOut'_val ⊢
          let tn := limbLenNat z.natAbs
          have htn_max : tn ≤ mpzMaxLimbs := hz_max
          have htn_lt : tn < 2 ^ 60 := by unfold mpzMaxLimbs at htn_max; omega
          have htrim : trimLenLoop sOut' tn = tn :=
            l2e_trimLenLoop_of_le (by rw [hsOut'_len]; exact htn_le) (by rw [hsOut'_val])
          have hmOut : (rtC0Inv rt st ⋆ array64 bufOut sOut' ⋆ lcnfHeap objs ⋆
              (array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆ F)) m1 := by framecalc
          apply muldiv_from_limbs_ret hIntFromLimbs htn_lt
            (by rw [hsOut'_len]; exact htn_le) rfl hwf_b htrim hsOut'_val
            (by dsimp only [Arg.val]; simp [hz_nneg])
            hz_max halloc hmOut
          intro res st' objs' m' hpm hrem hb' hrep' hpres' hm'
          exact hk res st' objs' sQ' sR' sOut' m' hpm hrem hb' hrep' hpres'
            hsQ_len hsR_len hsOut'_len (by framecalc)

public theorem muldiv_divmod_post_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    {Q : Post [i64]} {X : XPost} {rt op bufB bufQ bufR bufOut : BitVec 64}
    {na nb qLen rLen : Nat} {aVal bVal : Int}
    {st : RtC0State} {sB' sQ' sR' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hb_nz : bVal ≠ 0) (hop_div : op.toNat ∈ [7, 8, 14, 15])
    (hna_lt : na < 2 ^ 60) (hnb_lt : nb < 2 ^ 60)
    (hq_le : qLen ≤ na) (hr_le : rLen ≤ nb)
    (hq_len_eq : qLen = limbLenNat (aVal.natAbs / bVal.natAbs))
    (hr_len_eq : rLen = limbLenNat (aVal.natAbs % bVal.natAbs))
    (hq_trim : trimLenLoop sQ' qLen = qLen)
    (hq_val : limbsVal (sQ'.take qLen) = aVal.natAbs / bVal.natAbs)
    (hr_trim : trimLenLoop sR' rLen = rLen)
    (hr_val : limbsVal (sR'.take rLen) = aVal.natAbs % bVal.natAbs)
    (hsB_len : sB'.length = nb) (hsB_val : limbsVal sB' = bVal.natAbs)
    (hsQ_len : sQ'.length = na) (hsR_len : sR'.length = nb)
    (hsOut_le : max na nb + 2 ≤ sOut.length)
    (hwf_b : st.Bounded48)
    (hz_max : limbLenNat (intMulDivRes op.toNat aVal bVal).natAbs ≤ mpzMaxLimbs)
    (halloc : (intMulDivRes op.toNat aVal bVal < -(2 ^ 62 : Int) ∨
        (2 ^ 62 : Int) ≤ intMulDivRes op.toNat aVal bVal) →
      canAllocBytes st (16 + 8 * limbLenNat (intMulDivRes op.toNat aVal bVal).natAbs))
    (hm : (rtC0Inv rt st ⋆ array64 bufB sB' ⋆ array64 bufQ sQ' ⋆ array64 bufR sR' ⋆
      array64 bufOut sOut ⋆ lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sQ'' sR'' sOut'' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res (intMulDivRes op.toNat aVal bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      sQ''.length = na → sR''.length = nb → sOut''.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 bufB sB' ⋆ array64 bufQ sQ'' ⋆ array64 bufR sR'' ⋆
        array64 bufOut sOut'' ⋆ lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 14, ())⟩ fun p_31 =>
      .jnz (Arg.var p_31.fst)
        (.group (sig := [[i64]])
          (fun _Js => Blocks.cons (fun p_32 =>
            .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
              (Arg.var rt, Arg.var p_32.fst, Arg.var bufQ, Arg.var (BitVec.ofNat 64 qLen), ())
              fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
          fun Js =>
          .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 qLen), Arg.imm 0, ())⟩ fun p =>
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
                (Arg.var rt, Arg.var p_33.fst, Arg.var bufR, Arg.var (BitVec.ofNat 64 rLen), ())
                fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
            fun Js =>
            .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())⟩ fun p =>
            .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
              (.jump Js.fst (Arg.var (if aVal < 0 then 1#64 else 0#64), ())))
          (.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 7, ())⟩ fun p_33 =>
          .jnz (Arg.var p_33.fst)
            (.group (sig := [[]])
              (fun _Js => Blocks.cons (fun _ =>
                .group (sig := [[i64]])
                  (fun _Js_1 => Blocks.cons (fun p_35 =>
                    .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                      (Arg.var rt, Arg.var p_35.fst, Arg.var bufQ,
                       Arg.var (BitVec.ofNat 64 qLen), ())
                      fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
                  fun Js =>
                  .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 qLen), Arg.imm 0, ())⟩ fun p =>
                  .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 0, ()))
                    (.let_ ⟨OpCode.xor i64,
                        (Arg.var (if aVal < 0 then 1#64 else 0#64),
                         Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
                    .jump Js.fst (Arg.var p.fst, ()))) Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.ne i64,
                  (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.imm 0, ())⟩ fun p_34 =>
              .jnz (Arg.var p_34.fst)
                (.let_ ⟨OpCode.ne i64, (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())⟩ fun p_35 =>
                .jnz (Arg.var p_35.fst)
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
                    (Arg.var bufQ, Arg.var (BitVec.ofNat 64 qLen), Arg.var bufOut, ())
                    fun p_36 =>
                    .let_ ⟨OpCode.xor i64,
                        (Arg.var (if aVal < 0 then 1#64 else 0#64),
                         Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p_37 =>
                    .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                      (Arg.var rt, Arg.var p_37.fst, Arg.var bufOut, Arg.var p_36.fst, ())
                      fun p => .ret (Arg.var p.fst, ()))
                  (.jump Js.fst ()))
                (.jump Js.fst ()))
            (.group (sig := [[]])
              (fun _Js => Blocks.cons (fun _ =>
                .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                  (Arg.var rt, Arg.imm 0, Arg.var bufR, Arg.var (BitVec.ofNat 64 rLen), ())
                  fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
              fun Js =>
              .let_ ⟨OpCode.eq i64,
                  (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.imm 0, ())⟩ fun p_34 =>
              .jnz (Arg.var p_34.fst) (.jump Js.fst ())
                (.let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 rLen), Arg.imm 0, ())⟩ fun p_35 =>
                .jnz (Arg.var p_35.fst) (.jump Js.fst ())
                  (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                    (Arg.var bufB, Arg.var (BitVec.ofNat 64 nb),
                     Arg.var bufR, Arg.var (BitVec.ofNat 64 rLen), Arg.var bufOut, ())
                    fun p_36 =>
                    .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                      (Arg.var rt, Arg.imm 0, Arg.var bufOut, Arg.var p_36.fst, ())
                      fun p => .ret (Arg.var p.fst, ()))))))) m := by
  sym =>
    fsteps_nogrp
    · tactic =>
        have hop14 : op.toNat = 14 := by rw [‹op = 14#64›]; decide
        exact muldiv_tdiv_group_wp hIntFromLimbs hb_nz (by simp [intMulDivRes, hop14]) hna_lt hq_le
          hq_len_eq hq_trim hq_val hsQ_len hsR_len hwf_b hz_max halloc hm hk
    · tactic =>
        have hop15 : op.toNat = 15 := by rw [‹op = 15#64›]; decide
        exact muldiv_tmod_group_wp hIntFromLimbs (by simp [intMulDivRes, hop15]) hnb_lt hr_le
          hr_len_eq hr_trim hr_val hsQ_len hsR_len hwf_b hz_max halloc hm hk
    · tactic =>
        have hop7 : op.toNat = 7 := by rw [‹op = 7#64›]; decide
        exact muldiv_ediv_group_wp hIntFromLimbs hAddOne hb_nz (by simp [intMulDivRes, hop7])
          hna_lt hnb_lt hq_le hr_le hq_len_eq hr_len_eq hq_trim hq_val hsQ_len hsR_len hsOut_le
          hwf_b hz_max halloc hm hk
    · tactic =>
        have hne14 : op ≠ 14#64 := ‹_›
        have hne15 : op ≠ 15#64 := ‹_›
        have hne7 : op ≠ 7#64 := ‹_›
        have hop8 : op.toNat = 8 := by
          rcases op with ⟨⟨opn, hoplt⟩⟩
          have hmem : opn = 7 ∨ opn = 8 ∨ opn = 14 ∨ opn = 15 := by
            simpa [BitVec.toNat] using hop_div
          rcases hmem with rfl | rfl | rfl | rfl
          · exact absurd rfl hne7
          · rfl
          · exact absurd rfl hne14
          · exact absurd rfl hne15
        exact muldiv_emod_group_wp hIntFromLimbs hSub hb_nz (by simp [intMulDivRes, hop8])
          hnb_lt hr_le hr_len_eq hr_trim hr_val hsB_len hsB_val hsQ_len hsR_len hsOut_le
          hwf_b hz_max halloc hm hk

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
