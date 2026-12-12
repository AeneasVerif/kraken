/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_enter_dense
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Memory, Sub-AST & Watch Helpers for `kissat_walk_enter_dense`

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
(`Proofs.Walk.EnterDenseHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Separation & Pure Watch/Pair Helpers -/

public abbrev EnterDenseMem (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ ArrSet h walkEnterDenseArrs vs ⋆ R) m

public abbrev EnterDenseUnfMem (hHdr h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (lm : List (BitVec 8)) (wvec wstk scr : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (hHdr.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.level vs.level ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort vs.wsort ⋆
    array (t := i32) h.scratch_buf scr ⋆ array (t := i32) h.flags vs.flags ⋆ R) m

public theorem enterDenseMem_unfold {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : hHdr.values = h.values ∧ hHdr.lit_mark = h.lit_mark ∧ hHdr.level = h.level ∧
      hHdr.watch_vec = h.watch_vec ∧ hHdr.watch_stk = h.watch_stk ∧
      hHdr.wsort = h.wsort ∧ hHdr.scratch_buf = h.scratch_buf ∧ hHdr.flags = h.flags)
    (hm : EnterDenseMem hHdr hp vs R m) :
    EnterDenseUnfMem hHdr h hp vs vs.lit_mark vs.watch_vec vs.watch_stk vs.scratch_buf R m := by
  unfold EnterDenseMem at hm
  simp only [walkEnterDenseArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2] at hm
  unfold EnterDenseUnfMem
  framecalc using hm

public theorem enterDenseMem_fold {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {lm : List (BitVec 8)} {wvec wstk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : hHdr.values = h.values ∧ hHdr.lit_mark = h.lit_mark ∧ hHdr.level = h.level ∧
      hHdr.watch_vec = h.watch_vec ∧ hHdr.watch_stk = h.watch_stk ∧
      hHdr.wsort = h.wsort ∧ hHdr.scratch_buf = h.scratch_buf ∧ hHdr.flags = h.flags)
    (hm : EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m) :
    EnterDenseMem hHdr hp
      (((vs.set .lit_mark lm).set .watch_vec wvec).set .watch_stk wstk |>.set .scratch_buf scr)
      R m := by
  unfold EnterDenseMem
  simp only [walkEnterDenseArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  unfold EnterDenseUnfMem at hm
  rw [← ha.1, ← ha.2.1, ← ha.2.2.1, ← ha.2.2.2.1, ← ha.2.2.2.2.1, ← ha.2.2.2.2.2.1,
    ← ha.2.2.2.2.2.2.1, ← ha.2.2.2.2.2.2.2] at hm
  framecalc using hm

public theorem enterDenseUnfMem_of_right {hHdr h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {lm : List (BitVec 8)} {wvec wstk scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (hHdr.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
      (array (t := i8) h.lit_mark lm ⋆ (array (t := i32) h.level vs.level ⋆
      (array (t := i32) h.watch_vec wvec ⋆ (array (t := i32) h.watch_stk wstk ⋆
      (array (t := i32) h.wsort vs.wsort ⋆ (array (t := i32) h.scratch_buf scr ⋆
      (array (t := i32) h.flags vs.flags ⋆ R))))))))) m) :
    EnterDenseUnfMem hHdr h hp vs lm wvec wstk scr R m := by
  unfold EnterDenseUnfMem; framecalc using hm

@[expose] public def PairsOk (F_cur : List (List Nat)) (cv : Nat) (scr : List (BitVec 32))
    (nb : Nat) : Prop :=
  ∀ k < nb,
    let a := scr[2 * k]?.getD 0#32
    let b := scr[2 * k + 1]?.getD 0#32
    a.toNat < 2 * cv ∧ b.toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])

private theorem pairsOk_push {F_cur : List (List Nat)} {cv : Nat}
    {scr scr1 scr2 : List (BitVec 32)} {nb : Nat} {a b : BitVec 32}
    (hp : PairsOk F_cur cv scr nb)
    (hs1 : scr1 = scr.set (2 * nb) a)
    (hs2 : scr2 = scr1.set (2 * nb + 1) b)
    (hnb1 : 2 * nb + 1 < scr.length)
    (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) :
    PairsOk F_cur cv scr2 (nb + 1) := by
  intro k hk
  subst hs1 hs2
  by_cases hkn : k = nb
  · subst hkn
    have hlen1 : (scr.set (2 * k) a).length = scr.length := List.length_set
    have h0 : ((scr.set (2 * k) a).set (2 * k + 1) b)[2 * k]? = some a := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    have h1 : ((scr.set (2 * k) a).set (2 * k + 1) b)[2 * k + 1]? = some b := by
      rw [List.getElem?_set_self (by rw [hlen1]; omega)]
    simp only [h0, h1, Option.getD_some]
    exact ⟨ha, hb, hent⟩
  · have hk_lt : k < nb := by omega
    have h0 : ((scr.set (2 * nb) a).set (2 * nb + 1) b)[2 * k]? = scr[2 * k]? := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    have h1 : ((scr.set (2 * nb) a).set (2 * nb + 1) b)[2 * k + 1]? = scr[2 * k + 1]? := by
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp only [h0, h1]
    exact hp k hk_lt

public theorem binOnlyWatchSliceOk_of_watchSliceOk
    {F_cur : List (List Nat)} {cv al : Nat} {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hw : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hnil : arenaWatchLargePairs wstk p rem = []) :
    BinOnlyWatchSliceOk F_cur cv wstk lit p rem := by
  induction hw with
  | empty => exact .empty
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    have hnil' : arenaWatchLargePairs wstk (p + 1) rem = [] := by
      have hs : arenaWatchLargePairs wstk p (rem + 1) =
          if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
            match rem with
            | 0 => []
            | r' + 1 => (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) ::
                arenaWatchLargePairs wstk (p + 2) r'
          else arenaWatchLargePairs wstk (p + 1) rem := by
        cases rem <;> rfl
      rw [hs, h1, Option.getD_some, ite_eq_right h2] at hnil
      exact hnil
    exact .bin h1 h2 h3 h4 h5 (ih hnil')
  | @large p rem w0 cref h1 _ h3 _ _ _ _ =>
    have hbad : arenaWatchLargePairs wstk p (rem + 2) ≠ [] := by
      simp [arenaWatchLargePairs, h1, Option.getD_some, h3]
    exact absurd hnil hbad

private theorem binOnlyWatchSliceOk_at {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p rem q : Nat}
    (hbin : BinOnlyWatchSliceOk F_cur cv wstk lit p rem)
    (hpq : p ≤ q) (hqr : q < p + rem) :
    ∃ w0, wstk[q]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) := by
  induction hbin with
  | empty => omega
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    by_cases hqp : q = p
    · subst hqp; exact ⟨w0, h1, h2, h3, h4, h5⟩
    · exact ih (by omega) (by omega)

private theorem binOnlyWatchSliceOk_relocate {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hsame : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    have h0 := (hsame 0 (by omega)).trans h1; simp only [Nat.add_zero] at h0
    refine .bin h0 h2 h3 h4 h5 (ih (p' := p' + 1) fun k hk => ?_)
    have hs := hsame (k + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

private theorem binOnlyWatchSliceOk_append {F_cur : List (List Nat)} {cv : Nat}
    {wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 : BitVec 32}
    (hsame : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : BinOnlyWatchSliceOk F_cur cv wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hhi : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hne : w0 ≠ 0xFFFFFFFF#32) (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchSliceOk F_cur cv wstk' lit p' (rem + 1) := by
  induction h generalizing p' with
  | empty => simp only [Nat.add_zero] at hw0; exact .bin hw0 hhi hne hlt hent .empty
  | @bin p rem w h1 h2 h3 h4 h5 _ ih =>
    have h0 := (hsame 0 (by omega)).trans h1; simp only [Nat.add_zero] at h0
    refine .bin h0 h2 h3 h4 h5 (ih (p' := p' + 1) (fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsame (k + 1) (by omega))
      (by rwa [show p' + 1 + rem = p' + (rem + 1) by omega]))

private theorem binOnlyWatchesInv_of_push {F_cur : List (List Nat)} {cv wl wl' : Nat}
    {wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat} {w0 : BitVec 32}
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hbin : BinOnlyWatchesInv F_cur cv wl wvec wstk)
    (hother : ∀ l < 2 * cv, l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 1)
    (hsame : ∀ k < watchSize wvec lit,
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hhi : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    BinOnlyWatchesInv F_cur cv wl' wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  by_cases hll : l = lit
  · subst hll; rw [hsz]
    exact binOnlyWatchSliceOk_append hsame (hbin.slices l hl) hw0 hhi hne hlt hent
  · obtain ⟨hszl, hpl⟩ := hother l hl hll
    rw [hszl]
    exact binOnlyWatchSliceOk_relocate hpl (hbin.slices l hl)

private theorem binOnlyWatchesInv_of_push_fail {F_cur : List (List Nat)} {cv wl wl' : Nat}
    {wvec wstk wvec' wstk' : List (BitVec 32)} {lit : Nat}
    (hlay : WatchStackLayout cv wl' wvec' wstk')
    (hbin : BinOnlyWatchesInv F_cur cv wl wvec wstk)
    (hother : ∀ l < 2 * cv, l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsame_lit : lit < 2 * cv →
      watchSize wvec' lit = watchSize wvec lit ∧
      ∀ k < watchSize wvec lit, wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?) :
    BinOnlyWatchesInv F_cur cv wl' wvec' wstk' := by
  refine ⟨hlay, fun l hl => ?_⟩
  by_cases hll : l = lit
  · subst hll; obtain ⟨hszl, hpl⟩ := hsame_lit hl
    rw [hszl]; exact binOnlyWatchSliceOk_relocate hpl (hbin.slices l hl)
  · obtain ⟨hszl, hpl⟩ := hother l hl hll
    rw [hszl]; exact binOnlyWatchSliceOk_relocate hpl (hbin.slices l hl)

public theorem binOnlyWatchesInv_of_zero {F_cur : List (List Nat)} {cv wl : Nat}
    {wvec wstk : List (BitVec 32)} (hwl : 1 ≤ wl)
    (hzero : ∀ j < 4 * cv, wvec[j]?.getD 0#32 = 0#32) :
    BinOnlyWatchesInv F_cur cv wl wvec wstk := by
  have hz : ∀ l < 2 * cv, watchOff wvec l = 0 ∧ watchSize wvec l = 0 := fun l hl => by
    have h0 := hzero (2 * l) (by omega)
    have h1 := hzero (2 * l + 1) (by omega)
    simp only [watchOff, watchSize]
    rw [h0, h1]; exact ⟨rfl, rfl⟩
  refine ⟨⟨fun l hl => ?_, fun l hl hpos => ?_, fun l1 _ hl1 _ _ hpos1 _ => ?_,
    fun l hl idx hidx => ?_⟩, fun l hl => ?_⟩
  · obtain ⟨ho, hs⟩ := hz l hl; rw [ho, hs]; omega
  · obtain ⟨_, hs⟩ := hz l hl; omega
  · obtain ⟨_, hs⟩ := hz l1 hl1; omega
  · obtain ⟨_, hs⟩ := hz l hl; omega
  · obtain ⟨_, hs⟩ := hz l hl; rw [hs]; exact .empty

private theorem bv32_bin_watch_word (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 31) :
    let w0 := (x &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
      (w0 &&& 0x7FFFFFFF#32) = x := by
  have hx_lt : x.toNat < 2 ^ 31 := by omega
  have hband : x &&& 0x7FFFFFFF#32 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx_lt]
  have h31_x : x.toNat.testBit 31 = false := Nat.testBit_lt_two_pow hx_lt
  have h2pow31 : (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 := rfl
  have hor32 : x ||| 0x80000000#32 = BitVec.ofNat 32 (x.toNat + 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    have hrhs : (BitVec.ofNat 32 (x.toNat + 2 ^ 31)).toNat = x.toNat + 2 ^ 31 := by
      have h31 : (2 ^ 31 : Nat) = 2147483648 := rfl
      have h32 : (2 ^ 32 : Nat) = 4294967296 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2p : (BitVec.ofNat 32 (2 ^ 31)).toNat = 2 ^ 31 := rfl
    rw [BitVec.toNat_or, hrhs, show (2147483648#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31) from rfl,
      h2p]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi : i = 31
    · subst hi
      rw [h31_x, Bool.false_or, Nat.testBit_two_pow_self]
      have hdiv : (x.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · have hbit_pow : (2 ^ 31 : Nat).testBit i = false := by
        rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hi)
      rw [hbit_pow, Bool.or_false]
      by_cases hilt : i < 31
      · have hmod : (x.toNat + 2 ^ 31) / 2 ^ i % 2 = x.toNat / 2 ^ i % 2 := by
          have hpow : (2 : Nat) ^ 31 = 2 ^ i * (2 ^ (30 - i) * 2) :=
            (congrArg (2 ^ ·) (by omega : 31 = i + (30 - i + 1))).trans
              ((Nat.pow_add 2 i (30 - i + 1)).trans
                (congrArg (2 ^ i * ·) (Nat.pow_succ 2 (30 - i))))
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
            Nat.add_mul_mod_self_right]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hmod]
      · have hi32 : 32 ≤ i := by omega
        have hx0 : x.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hxp0 : (x.toNat + 2 ^ 31).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega)
            (Nat.pow_le_pow_right (by decide) hi32))
        rw [hx0, hxp0]
  dsimp only
  rw [hband, hor32]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h0n := congrArg BitVec.toNat h0
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      h2pow31, BitVec.toNat_zero] at h0n
    have ht := congrArg (·.testBit 31) h0n
    have hd : (x.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at ht
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd] at ht
  · intro h1
    have h1n := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1n
    have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]

private theorem enterDense_oom_state {h : FullHdr} {F_cur : List (List Nat)}
    {hp wlenK wuK wlenP wuP nbP : BitVec 64} {vs vsP : ArrVals} {R : Mem 64 → Prop} {mP : Mem 64}
    {lmE : List (BitVec 8)}
    (hbdP : WalkHdrBounds (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP))
    (hlenP : ArrLensOk (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP)
      walkEnterDenseArrs vsP)
    (hunP : ∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a)
    (hvaP : vsP.values = vs.values) (hlvP : vsP.level = vs.level)
    (hlmP_eq : vsP.lit_mark = lmE) (hlm_E : LitMarksClear h.max_vars.toNat lmE)
    (hbinP : BinOnlyWatchesInv F_cur
      (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP).cur_vars.toNat
      (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP).wlen.toNat
      vsP.watch_vec vsP.watch_stk)
    (hmP : EnterDenseMem
      ((pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP).set_oom 1#64)
      hp vsP R mP) :
    let hO := walkEnterDenseHdr h wlenP wuP nbP 1#64
    WalkHdrBounds hO ∧ ArrLensOk hO walkEnterDenseArrs vsP ∧
    (∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a) ∧
    vsP.values = vs.values ∧ vsP.level = vs.level ∧
    LitMarksClear hO.max_vars.toNat vsP.lit_mark ∧
    BinOnlyWatchesInv F_cur hO.cur_vars.toNat hO.wlen.toNat vsP.watch_vec vsP.watch_stk ∧
    EnterDenseMem hO hp vsP R mP := by
  let hP := pushWatchHdr (walkEnterDenseHdr h wlenK wuK nbP h.oom) wlenP wuP
  have hO_eq : hP.set_oom 1#64 = walkEnterDenseHdr h wlenP wuP nbP 1#64 := by cases h; rfl
  have hcfgO : hP.CfgEq (hP.set_oom 1#64) := by cases hP; rfl
  refine ⟨?_, ?_, hunP, hvaP, hlvP, ?_, ?_, ?_⟩
  · rw [← hO_eq]
    exact walkHdrBounds_of_cfgEq hcfgO hbdP (by cases hP; rfl) (by cases hP; rfl)
      (by cases hP; rfl) (by cases hP; rfl) (by cases hP; rfl)
  · rw [← hO_eq]; exact arrLensOk_congr_hdr hcfgO hlenP
  · rw [show (walkEnterDenseHdr h wlenP wuP nbP 1#64).max_vars = h.max_vars from by cases h; rfl,
      hlmP_eq]
    exact hlm_E
  · rw [← hO_eq, show (hP.set_oom 1#64).cur_vars = hP.cur_vars from by cases hP; rfl,
      show (hP.set_oom 1#64).wlen = hP.wlen from by cases hP; rfl]
    exact hbinP
  · rwa [← hO_eq]

/-! ## 2. Push Binary Watches Loop (`enterDensePushExpr`) -/

public noncomputable abbrev enterDensePushExpr (hp scr_p nb : BitVec 64) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]])
    (fun _ => Blocks.cons (fun (_ : Tup Val [i64]) => .ret ()) .nil) fun Js =>
  Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun (p : Tup Val [i64]) =>
    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p.fst, .var nb, ())⟩ fun p_1 =>
    .jnz (.var p_1.fst)
      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_2 =>
      .let_ ⟨.shl i64, (.var p.fst, .var p_2.fst, ())⟩ fun p_3 =>
      .let_ ⟨.mul i64, (.var p_3.fst, .imm 4, ())⟩ fun p_4 =>
      .let_ ⟨.add i64, (.var scr_p, .var p_4.fst, ())⟩ fun p_5 =>
      .load i32 (.var p_5.fst) fun ld_1 =>
      .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_6 =>
      .let_ ⟨.shl i64, (.var p.fst, .var p_6.fst, ())⟩ fun p_7 =>
      .let_ ⟨.add i64, (.var p_7.fst, .imm 1, ())⟩ fun p_8 =>
      .let_ ⟨.mul i64, (.var p_8.fst, .imm 4, ())⟩ fun p_9 =>
      .let_ ⟨.add i64, (.var scr_p, .var p_9.fst, ())⟩ fun p_10 =>
      .load i32 (.var p_10.fst) fun ld =>
      .let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p_11 =>
      .let_ ⟨.or i32, (.var p_11.fst, .imm 2147483648, ())⟩ fun p_12 =>
      .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (.var hp, .var ld_1, .var p_12.fst, .imm 0, .imm 1, ()) fun p_13 =>
      .jnz (.var p_13.fst)
        (.let_ ⟨.and i32, (.var ld_1, .imm 2147483647, ())⟩ fun p_14 =>
        .let_ ⟨.or i32, (.var p_14.fst, .imm 2147483648, ())⟩ fun p_15 =>
        .call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
          (.var hp, .var ld, .var p_15.fst, .imm 0, .imm 1, ()) fun p_16 =>
        .jnz (.var p_16.fst)
          (.let_ ⟨.add i64, (.var p.fst, .imm 1, ())⟩ fun p =>
            .jump Js_1.fst (.var p.fst, ()))
          (.let_ ⟨.add i64, (.var hp, .imm 760, ())⟩ fun p_17 =>
            .store (.imm (t := i64) 1) (.var p_17.fst) (.jump Js.fst (.var p.fst, ()))))
        (.let_ ⟨.add i64, (.var hp, .imm 760, ())⟩ fun p_14 =>
          .store (.imm (t := i64) 1) (.var p_14.fst) (.jump Js.fst (.var p.fst, ()))))
      (.jump Js.fst (.var p.fst, ()))) .nil)
  fun Js => .jump Js.fst (.imm 0, ())

public theorem walk_enter_dense_push_wp {Γ : Env} {X : XPost} {Q : Post []}
    {h : FullHdr} {F_cur : List (List Nat)} {hp nb : BitVec 64}
    {vs vs2 : ArrVals} {lmE : List (BitVec 8)} {scrE : List (BitVec 32)}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hPush' : Γ.Has "kissat_push_watch" pushWatchEnterDenseSpec)
    (hbd2 : WalkHdrBounds (walkEnterDenseHdr h 1#64 0#64 nb h.oom))
    (hlen2 : ArrLensOk (walkEnterDenseHdr h 1#64 0#64 nb h.oom) walkEnterDenseArrs vs2)
    (hun2 : ∀ a, a ∉ walkEnterDenseArrs → vs2 a = vs a)
    (hva2 : vs2.values = vs.values) (hlv2 : vs2.level = vs.level)
    (hlm2 : vs2.lit_mark = lmE) (hscr2 : vs2.scratch_buf = scrE)
    (hlm_E : LitMarksClear h.max_vars.toNat lmE)
    (hbin2 : BinOnlyWatchesInv F_cur h.cur_vars.toNat 1 vs2.watch_vec vs2.watch_stk)
    (hscrE : scrE.length = h.scratch_cap.toNat)
    (hnb_le : nb.toNat ≤ h.scratch_cap.toNat / 2)
    (hpairsE : PairsOk F_cur h.cur_vars.toNat scrE nb.toNat)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hm2 : EnterDenseMem (walkEnterDenseHdr h 1#64 0#64 nb h.oom) hp vs2 R m2)
    (hQ : ∀ (wlen' wu' nb' oom' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      let h' := walkEnterDenseHdr h wlen' wu' nb' oom'
      WalkHdrBounds h' → ArrLensOk h' walkEnterDenseArrs vs' →
      (∀ a, a ∉ walkEnterDenseArrs → vs' a = vs a) →
      vs'.values = vs.values → vs'.level = vs.level →
      LitMarksClear h'.max_vars.toNat vs'.lit_mark →
      BinOnlyWatchesInv F_cur h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk →
      EnterDenseMem h' hp vs' R m' → Q () m') :
    wp Γ Q X (enterDensePushExpr hp h.scratch_buf nb) m2 := by
  have hsc := hbd2.scratch_cap_lt; unfold dimacsBound at hsc
  rw [show (walkEnterDenseHdr h 1#64 0#64 nb h.oom).scratch_cap = h.scratch_cap from by
    cases h; rfl] at hsc
  refine wp_join_group
    (ts := [i64])
    (fun (_k, ()) mP =>
      ∃ wlenP wuP oomP vsP,
        let hP := walkEnterDenseHdr h wlenP wuP nb oomP
        WalkHdrBounds hP ∧ ArrLensOk hP walkEnterDenseArrs vsP ∧
        (∀ a, a ∉ walkEnterDenseArrs → vsP a = vs a) ∧
        vsP.values = vs.values ∧ vsP.level = vs.level ∧
        LitMarksClear hP.max_vars.toNat vsP.lit_mark ∧
        BinOnlyWatchesInv F_cur hP.cur_vars.toNat hP.wlen.toNat vsP.watch_vec vsP.watch_stk ∧
        EnterDenseMem hP hp vsP R mP)
    (fun _ ⟨_k, ⟨⟩⟩ mP
        ⟨wlenP, wuP, oomP, vsP, hbdP, hlenP, hunP, hvaP, hlvP, hlmP, hbinP, hmP⟩ => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        ftactic => exact hQ wlenP wuP nb oomP vsP mP hbdP hlenP hunP hvaP hlvP hlmP hbinP hmP)
    (fun _ hJpush => by
      refine wp_loop_inv
        (ts := [i64])
        (Inv := fun (k, ()) mK =>
          ∃ wlenK wuK vsK,
            let hK := walkEnterDenseHdr h wlenK wuK nb h.oom
            k.toNat ≤ nb.toNat ∧ WalkHdrBounds hK ∧ ArrLensOk hK walkEnterDenseArrs vsK ∧
            (∀ a, a ∉ walkEnterDenseArrs → vsK a = vs a) ∧
            vsK.values = vs.values ∧ vsK.level = vs.level ∧
            vsK.lit_mark = lmE ∧ vsK.scratch_buf = scrE ∧
            BinOnlyWatchesInv F_cur hK.cur_vars.toNat hK.wlen.toNat vsK.watch_vec vsK.watch_stk ∧
            EnterDenseMem hK hp vsK R mK)
        (μ := fun (k, ()) _ => nb.toNat - k.toNat)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨1#64, 0#64, vs2, Nat.zero_le _, hbd2, hlen2, hun2, hva2, hlv2,
                hlm2, hscr2, ?_, hm2⟩
              rw [show (walkEnterDenseHdr h 1#64 0#64 nb h.oom).cur_vars = h.cur_vars from by
                  cases h; rfl,
                show (walkEnterDenseHdr h 1#64 0#64 nb h.oom).wlen = 1#64 from by cases h; rfl]
              exact hbin2)
        ?_
      intro _ ⟨k, ⟨⟩⟩ mK ⟨wlenK, wuK, vsK, hk_le, hbdK, hlenK, hunK, hvaK, hlvK, hlmK_eq,
          hscrK_eq, hbinK, hmK⟩ ihK
      rw [Blocks.get_here]
      have hk_scr : vsK.scratch_buf.length = h.scratch_cap.toNat := by rw [hscrK_eq, hscrE]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < nb.toNat := by assumption
            have hnb_2 : 2 * nb.toNat ≤ h.scratch_cap.toNat := by omega
            have hk2_0 : 2 * k.toNat < vsK.scratch_buf.length := by rw [hk_scr]; omega
            have hk2_1 : 2 * k.toNat + 1 < vsK.scratch_buf.length := by rw [hk_scr]; omega
            have hsh_k : (k <<< (1 : Nat)).toNat = 2 * k.toNat := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            have hsh_k64 : (k <<< (1#64 : BitVec 64)).toNat = 2 * k.toNat := hsh_k
            have hk2_0e : 2 * k.toNat < scrE.length := by rwa [← hscrK_eq]
            have hk2_1e : 2 * k.toNat + 1 < scrE.length := by rwa [← hscrK_eq]
            have hmKu : EnterDenseUnfMem (walkEnterDenseHdr h wlenK wuK nb h.oom) h hp vsK
                vsK.lit_mark vsK.watch_vec vsK.watch_stk vsK.scratch_buf R mK :=
              enterDenseMem_unfold (by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hmK
            rw [hscrK_eq] at hmKu
            have hpair := hpairsE k.toNat hk_lt
            have hpa_lt : (scrE[2 * k.toNat]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := hpair.1
            have hpb_lt : (scrE[2 * k.toNat + 1]?.getD 0#32).toNat < 2 * h.cur_vars.toNat :=
              hpair.2.1
            have hent_ab := hpair.2.2
            have hent_ba := Clause.entails_swap2 hent_ab
            have ha_lt31 : (scrE[2 * k.toNat]?.getD 0#32).toNat + 1 < 2 ^ 31 := by omega
            have hb_lt31 : (scrE[2 * k.toNat + 1]?.getD 0#32).toNat + 1 < 2 ^ 31 := by omega
            let litA := scrE[2 * k.toNat]?.getD 0#32
            let litB := scrE[2 * k.toNat + 1]?.getD 0#32
            have ⟨hb_hi, hb_ne, hb_mask⟩ := bv32_bin_watch_word litB hb_lt31
            have ⟨ha_hi, ha_ne, ha_mask⟩ := bv32_bin_watch_word litA ha_lt31
            have hb_ne' : ((scrE[2 * k.toNat + 1]'hk2_1e &&& 0x7FFFFFFF#32) |||
                0x80000000#32) ≠ 0xFFFFFFFF#32 := by
              simpa only [litB, List.getElem?_eq_getElem hk2_1e, Option.getD_some] using hb_ne
            have ha_ne' : ((scrE[2 * k.toNat]'hk2_0e &&& 0x7FFFFFFF#32) |||
                0x80000000#32) ≠ 0xFFFFFFFF#32 := by
              simpa only [litA, List.getElem?_eq_getElem hk2_0e, Option.getD_some] using ha_ne
            have hpa_lt_k : ((litB &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat <
                2 * h.cur_vars.toNat := by rw [hb_mask]; exact hpb_lt
            have hent_ab' : (cnfOfClauses F_cur).EntailsClause
                (cnfClause [litA.toNat,
                  ((litB &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat]) := by
              rw [hb_mask]; exact hent_ab
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _ ?_
                refine hPush' _ _ _ _
                  ⟨walkEnterDenseHdr h wlenK wuK nb h.oom, vsK, R, hbdK, hlenK, hbinK.layout,
                    ?_, ?_, hmK, ?_⟩
                · intro _; exact hb_ne'
                · intro h2; exact absurd h2 (by decide)
                · intro ok1 wlenP1 wuP1 vsP1 mP1
                  dsimp only
                  intro hbdP1 hlenP1 hunP1 hlayP1 hothP1 htrP1 hflP1 hmP1
                  let hP1 := pushWatchHdr (walkEnterDenseHdr h wlenK wuK nb h.oom) wlenP1 wuP1
                  have hP1_eq : hP1 = walkEnterDenseHdr h wlenP1 wuP1 nb h.oom := by cases h; rfl
                  have hunP1' : ∀ a, a ∉ walkEnterDenseArrs → vsP1 a = vs a := fun a ha =>
                    (hunP1 a (fun hp' => ha (watchPushArrs_sub_enterDense hp'))).trans (hunK a ha)
                  have hvaP1 : vsP1.values = vs.values := by
                    change vsP1.get .values = vs.get .values
                    rw [hunP1 .values (by decide)]; exact hvaK
                  have hlvP1 : vsP1.level = vs.level := by
                    change vsP1.get .level = vs.get .level
                    rw [hunP1 .level (by decide)]; exact hlvK
                  have hlmP1_eq : vsP1.lit_mark = lmE := by
                    change vsP1.get .lit_mark = lmE
                    rw [hunP1 .lit_mark (by decide)]; exact hlmK_eq
                  have hscrP1_eq : vsP1.scratch_buf = scrE := by
                    change vsP1.get .scratch_buf = scrE
                    rw [hunP1 .scratch_buf (by decide)]; exact hscrK_eq
                  have hP1_cv : hP1.cur_vars =
                      (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars := by
                    cases h; rfl
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        obtain ⟨_, _, hszP1, hsameP1, hw0P1, _⟩ := htrP1 (by grind)
                        have hbinP1 : BinOnlyWatchesInv F_cur hP1.cur_vars.toNat hP1.wlen.toNat
                            vsP1.watch_vec vsP1.watch_stk := by
                          rw [hP1_cv]
                          have hb_hi' : (((scrE[2 * k.toNat + 1]'hk2_1e &&&
                              0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
                            simpa only [litB, List.getElem?_eq_getElem hk2_1e,
                              Option.getD_some] using hb_hi
                          have hpa_lt_k' : (((scrE[2 * k.toNat + 1]'hk2_1e &&&
                              0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat <
                              2 * (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars.toNat := by
                            rw [show (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars =
                                h.cur_vars from by cases h; rfl]
                            simpa only [litB, List.getElem?_eq_getElem hk2_1e,
                              Option.getD_some] using hpa_lt_k
                          have hent_ab'' : (cnfOfClauses F_cur).EntailsClause
                              (cnfClause [(scrE[2 * k.toNat]'hk2_0e).toNat,
                                (((scrE[2 * k.toNat + 1]'hk2_1e &&& 0x7FFFFFFF#32) |||
                                  0x80000000#32) &&& 0x7FFFFFFF#32).toNat]) := by
                            simpa only [litA, litB, List.getElem?_eq_getElem hk2_0e,
                              List.getElem?_eq_getElem hk2_1e, Option.getD_some] using hent_ab'
                          exact binOnlyWatchesInv_of_push hlayP1 hbinK hothP1 hszP1 hsameP1 hw0P1
                            hb_hi' hb_ne' hpa_lt_k' hent_ab''
                        refine wp_call_of_spec _ _ ?_
                        refine hPush' _ _ _ _
                          ⟨hP1, vsP1, R, hbdP1, hlenP1, hlayP1, ?_, ?_, hmP1, ?_⟩
                        · intro _; exact ha_ne'
                        · intro h2; exact absurd h2 (by decide)
                        · intro ok2 wlenP2 wuP2 vsP2 mP2
                          dsimp only
                          intro hbdP2 hlenP2 hunP2 hlayP2 hothP2 htrP2 hflP2 hmP2
                          let hP2 := pushWatchHdr hP1 wlenP2 wuP2
                          have hP2_eq : hP2 = walkEnterDenseHdr h wlenP2 wuP2 nb h.oom := by
                            dsimp only [hP2]; rw [hP1_eq]; cases h; rfl
                          have hunP2' : ∀ a, a ∉ walkEnterDenseArrs → vsP2 a = vs a := fun a ha =>
                            (hunP2 a (fun hp' => ha (watchPushArrs_sub_enterDense hp'))).trans
                              (hunP1' a ha)
                          have hvaP2 : vsP2.values = vs.values := by
                            change vsP2.get .values = vs.get .values
                            rw [hunP2 .values (by decide)]; exact hvaP1
                          have hlvP2 : vsP2.level = vs.level := by
                            change vsP2.get .level = vs.get .level
                            rw [hunP2 .level (by decide)]; exact hlvP1
                          have hlmP2_eq : vsP2.lit_mark = lmE := by
                            change vsP2.get .lit_mark = lmE
                            rw [hunP2 .lit_mark (by decide)]; exact hlmP1_eq
                          have hscrP2_eq : vsP2.scratch_buf = scrE := by
                            change vsP2.get .scratch_buf = scrE
                            rw [hunP2 .scratch_buf (by decide)]; exact hscrP1_eq
                          have hP2_cv : hP2.cur_vars = h.cur_vars := by rw [hP2_eq]; cases h; rfl
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hk1_eq : (k + 1).toNat = k.toNat + 1 :=
                                  bv64_add1_lt hk_lt (by omega)
                                rw [hk1_eq]; omega
                            · ftactic =>
                                obtain ⟨_, _, hszP2, hsameP2, hw0P2, _⟩ := htrP2 (by grind)
                                have hbinP2 :
                                    BinOnlyWatchesInv F_cur hP2.cur_vars.toNat hP2.wlen.toNat
                                      vsP2.watch_vec vsP2.watch_stk := by
                                  have ha_mask' :
                                      ((scrE[2 * k.toNat]'hk2_0e &&& 0x7FFFFFFF#32) |||
                                        0x80000000#32) &&& 0x7FFFFFFF#32 =
                                        scrE[2 * k.toNat]'hk2_0e := by
                                    simpa only [litA, List.getElem?_eq_getElem hk2_0e,
                                      Option.getD_some] using ha_mask
                                  have ha_hi' : (((scrE[2 * k.toNat]'hk2_0e &&& 0x7FFFFFFF#32) |||
                                      0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
                                    simpa only [litA, List.getElem?_eq_getElem hk2_0e,
                                      Option.getD_some] using ha_hi
                                  have hpb_lt_k' : (((scrE[2 * k.toNat]'hk2_0e &&&
                                      0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat <
                                      2 * hP1.cur_vars.toNat := by
                                    rw [hP1_cv,
                                      show (walkEnterDenseHdr h wlenK wuK nb h.oom).cur_vars =
                                        h.cur_vars from by cases h; rfl,
                                      ha_mask']
                                    simpa only [List.getElem?_eq_getElem hk2_0e,
                                      Option.getD_some] using hpa_lt
                                  have hent_ba'' : (cnfOfClauses F_cur).EntailsClause
                                      (cnfClause [(scrE[2 * k.toNat + 1]'hk2_1e).toNat,
                                        (((scrE[2 * k.toNat]'hk2_0e &&& 0x7FFFFFFF#32) |||
                                          0x80000000#32) &&& 0x7FFFFFFF#32).toNat]) := by
                                    rw [ha_mask']
                                    simpa only [List.getElem?_eq_getElem hk2_0e,
                                      List.getElem?_eq_getElem hk2_1e,
                                      Option.getD_some] using hent_ba
                                  have hP2_cv' : hP2.cur_vars = hP1.cur_vars := by
                                    rw [hP2_cv, hP1_cv]; cases h; rfl
                                  rw [hP2_cv']
                                  exact binOnlyWatchesInv_of_push hlayP2 hbinP1 hothP2 hszP2
                                    hsameP2 hw0P2 ha_hi' ha_ne' hpb_lt_k' hent_ba''
                                have hk1_eq : (k + 1).toNat = k.toNat + 1 :=
                                  bv64_add1_lt hk_lt (by omega)
                                have hP2_rw : pushWatchHdr hP1 wlenP2 wuP2 =
                                    walkEnterDenseHdr h wlenP2 wuP2 nb h.oom := hP2_eq
                                rw [hP2_rw] at hbdP2 hlenP2 hmP2
                                rw [hP2_eq] at hbinP2
                                exact ⟨wlenP2, wuP2, vsP2, by rw [hk1_eq]; omega, hbdP2, hlenP2,
                                  hunP2', hvaP2, hlvP2, hlmP2_eq, hscrP2_eq, hbinP2, hmP2⟩
                            · ftactic =>
                                obtain ⟨hsame_lit2, -⟩ := hflP2 (by grind)
                                have hbinP2 :
                                    BinOnlyWatchesInv F_cur hP2.cur_vars.toNat hP2.wlen.toNat
                                      vsP2.watch_vec vsP2.watch_stk := by
                                  have hP2_cv' : hP2.cur_vars = hP1.cur_vars := by
                                    rw [hP2_cv, hP1_cv]; cases h; rfl
                                  rw [hP2_cv']
                                  refine binOnlyWatchesInv_of_push_fail hlayP2 hbinP1 hothP2
                                    fun hl => ?_
                                  simpa only [List.getElem?_eq_getElem hk2_1e,
                                    Option.getD_some] using hsame_lit2 hl
                                dsimp only [FullHdr.At, Arg.val] at hmP2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i mO2 hmO2
                                    let hP2o := walkEnterDenseHdr h wlenP2 wuP2 nb 1#64
                                    have hcfgO : (pushWatchHdr hP1 wlenP2 wuP2).CfgEq hP2o := by
                                      change hP2.CfgEq hP2o; rw [hP2_eq]; cases h; rfl
                                    have hbdO := walkHdrBounds_of_cfgEq hcfgO hbdP2
                                      (by change hP2o.cur_vars = hP2.cur_vars
                                          rw [hP2_eq]; cases h; rfl)
                                      (by change hP2o.arena_len = hP2.arena_len
                                          rw [hP2_eq]; cases h; rfl)
                                      (by change hP2o.wlen = hP2.wlen; rw [hP2_eq]; cases h; rfl)
                                      (by change hP2o.trail_end = hP2.trail_end
                                          rw [hP2_eq]; cases h; rfl)
                                      (by change hP2o.propagated = hP2.propagated
                                          rw [hP2_eq]; cases h; rfl)
                                    have hlenO := arrLensOk_congr_hdr hcfgO hlenP2
                                    have hlmO :
                                        LitMarksClear hP2o.max_vars.toNat vsP2.lit_mark := by
                                      rw [show hP2o.max_vars = h.max_vars from by cases h; rfl,
                                        hlmP2_eq]
                                      exact hlm_E
                                    have hbinO :
                                        BinOnlyWatchesInv F_cur hP2o.cur_vars.toNat hP2o.wlen.toNat
                                          vsP2.watch_vec vsP2.watch_stk := by
                                      rw [show hP2o.cur_vars = hP2.cur_vars from by
                                          rw [hP2_eq]; cases h; rfl,
                                        show hP2o.wlen = hP2.wlen from by rw [hP2_eq]; cases h; rfl]
                                      exact hbinP2
                                    have hmO' : EnterDenseMem hP2o hp vsP2 R mO2 := by
                                      have hset :
                                          (pushWatchHdr hP1 wlenP2 wuP2).set_oom 1#64 = hP2o := by
                                        change hP2.set_oom 1#64 = hP2o; rw [hP2_eq]; cases h; rfl
                                      unfold EnterDenseMem
                                      rw [← ArrSet.congr_hdr hcfgO, ← hset]
                                      simpa only [FullHdr.At, sep_assoc] using hmO2
                                    exact ⟨wlenP2, wuP2, 1#64, vsP2,
                                      hbdO, hlenO, hunP2', hvaP2, hlvP2, hlmO, hbinO, hmO'⟩
                    · ftactic =>
                        obtain ⟨hsame_lit, -⟩ := hflP1 (by grind)
                        have hbinP1 : BinOnlyWatchesInv F_cur hP1.cur_vars.toNat hP1.wlen.toNat
                            vsP1.watch_vec vsP1.watch_stk := by
                          rw [hP1_cv]
                          refine binOnlyWatchesInv_of_push_fail hlayP1 hbinK hothP1 fun hl => ?_
                          simpa only [List.getElem?_eq_getElem hk2_0e,
                            Option.getD_some] using hsame_lit hl
                        dsimp only [FullHdr.At, Arg.val] at hmP1
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i mO1 hmO1
                            let hP1o := walkEnterDenseHdr h wlenP1 wuP1 nb 1#64
                            have hcfgO :
                                (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nb h.oom)
                                  wlenP1 wuP1).CfgEq hP1o := by
                              change hP1.CfgEq hP1o; rw [hP1_eq]; cases h; rfl
                            have hbdO := walkHdrBounds_of_cfgEq hcfgO hbdP1
                              (by change hP1o.cur_vars = hP1.cur_vars; rw [hP1_eq]; cases h; rfl)
                              (by change hP1o.arena_len = hP1.arena_len; rw [hP1_eq]; cases h; rfl)
                              (by change hP1o.wlen = hP1.wlen; rw [hP1_eq]; cases h; rfl)
                              (by change hP1o.trail_end = hP1.trail_end; rw [hP1_eq]; cases h; rfl)
                              (by change hP1o.propagated = hP1.propagated
                                  rw [hP1_eq]; cases h; rfl)
                            have hlenO := arrLensOk_congr_hdr hcfgO hlenP1
                            have hlmO : LitMarksClear hP1o.max_vars.toNat vsP1.lit_mark := by
                              rw [show hP1o.max_vars = h.max_vars from by cases h; rfl, hlmP1_eq]
                              exact hlm_E
                            have hbinO :
                                BinOnlyWatchesInv F_cur hP1o.cur_vars.toNat hP1o.wlen.toNat
                                  vsP1.watch_vec vsP1.watch_stk := by
                              rw [show hP1o.cur_vars = hP1.cur_vars from by
                                  rw [hP1_eq]; cases h; rfl,
                                show hP1o.wlen = hP1.wlen from by rw [hP1_eq]; cases h; rfl]
                              exact hbinP1
                            have hmO' : EnterDenseMem hP1o hp vsP1 R mO1 := by
                              have hset :
                                  (pushWatchHdr (walkEnterDenseHdr h wlenK wuK nb h.oom)
                                    wlenP1 wuP1).set_oom 1#64 = hP1o := by
                                change hP1.set_oom 1#64 = hP1o; rw [hP1_eq]; cases h; rfl
                              unfold EnterDenseMem
                              rw [← ArrSet.congr_hdr hcfgO, ← hset]
                              simpa only [FullHdr.At, sep_assoc] using hmO1
                            exact ⟨wlenP1, wuP1, 1#64, vsP1,
                              hbdO, hlenO, hunP1', hvaP1, hlvP1, hlmO, hbinO, hmO'⟩
        · ftactic =>
            have hlmK : LitMarksClear (walkEnterDenseHdr h wlenK wuK nb h.oom).max_vars.toNat
                vsK.lit_mark := by
              rw [show (walkEnterDenseHdr h wlenK wuK nb h.oom).max_vars = h.max_vars from by
                  cases h; rfl,
                hlmK_eq]
              exact hlm_E
            exact ⟨wlenK, wuK, h.oom, vsK, hbdK, hlenK, hunK, hvaK, hlvK, hlmK, hbinK, hmK⟩)

/-! ## 3. Clear & Scan Slice Loops (`enterDenseClearSliceExpr`, `enterDenseScanSliceExpr`) -/

public noncomputable abbrev enterDenseClearSliceExpr (two_cv wstk_p lm_p end_p off64 nbA
    : BitVec 64)
    (ovfA : Bool) (Js : Tup Cont [[i64, Ty.bool]]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun (p_2 : Tup Val [i64]) =>
    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_2.fst, .var end_p, ())⟩ fun p_3 =>
    .jnz (.var p_3.fst)
      (.let_ ⟨.mul i64, (.var p_2.fst, .imm 4, ())⟩ fun p_4 =>
      .let_ ⟨.add i64, (.var wstk_p, .var p_4.fst, ())⟩ fun p_5 =>
      .load i32 (.var p_5.fst) fun ld =>
      .let_ ⟨.add i64, (.var p_2.fst, .imm 1, ())⟩ fun p_6 =>
      Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => .jump Js_2.fst (.var p.fst, ())) .nil)
      fun Js_next =>
      .let_ ⟨.and i32, (.var ld, .imm 2147483648, ())⟩ fun p_7 =>
      .let_ ⟨.cmp .ne i32 Ty.bool rfl, (.var p_7.fst, .imm 0, ())⟩ fun p_8 =>
      .jnz (.var p_8.fst)
        (.let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun (_ : Tup Val []) => .jump Js_next.fst (.var p_6.fst, ())) .nil)
        fun Js_clear =>
        .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_9 =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_9.fst, .var two_cv, ())⟩ fun p_10 =>
        .jnz (.var p_10.fst)
          (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
          .let_ ⟨.add i64, (.var lm_p, .var p.fst, ())⟩ fun p =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_11 =>
          .store (.var p_11.fst) (.var p.fst) (.jump Js_clear.fst ()))
          (.jump Js_clear.fst ()))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons
            (fun (p : Tup Val [i64]) => .jump Js_next.fst (.var p.fst, ())) .nil)
        fun Js_skip =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_6.fst, .var end_p, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.add i64, (.var p_6.fst, .imm 1, ())⟩ fun p =>
            .jump Js_skip.fst (.var p.fst, ()))
          (.jump Js_skip.fst (.var p_6.fst, ()))))
      (.jump Js.fst (.var nbA, .var ovfA, ()))) .nil)
  fun Js_2 => .jump Js_2.fst (.var off64, ())

private theorem walk_enter_dense_clear_slice_wp {Γ : Env} {X : XPost} {Q : Post []}
    {Js : Tup Cont [[i64, Ty.bool]]}
    {h1 h : FullHdr} {F_cur : List (List Nat)}
    {hp two_cv end_p off64 sz64 nbA : BitVec 64} {ovfA : Bool}
    {l : Nat} {vs1 : ArrVals} {lmA : List (BitVec 8)} {scrA : List (BitVec 32)}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hJif : ∀ mB : Mem 64,
      (∃ lmB, lmB.length = 2 * h1.max_vars.toNat ∧ LitMarksClear h1.max_vars.toNat lmB ∧
        EnterDenseUnfMem h1 h hp vs1 lmB vs1.watch_vec vs1.watch_stk scrA R mB) →
      Js.fst (nbA, ovfA, ()) mB)
    (htwo_cv : two_cv.toNat = 2 * h1.cur_vars.toNat)
    (hcv : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (_hmx : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hwc : h1.wcap.toNat < 2 * 2 ^ 28)
    (hoff64 : off64.toNat + sz64.toNat ≤ vs1.watch_stk.length)
    (hend_le : off64.toNat + sz64.toNat ≤ h1.wcap.toNat)
    (hend_eq : end_p = off64 + sz64)
    (hlmA : lmA.length = 2 * h1.max_vars.toNat)
    (_hl_lt : l < 2 * h1.cur_vars.toNat)
    (hslice : BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat vs1.watch_stk l off64.toNat sz64.toNat)
    (hlmA_inv : ∀ j < 2 * h1.max_vars.toNat,
      (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
        (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
      lmA[j]?.getD 0#8 = 0#8)
    (hmA : EnterDenseUnfMem h1 h hp vs1 lmA vs1.watch_vec vs1.watch_stk scrA R mA) :
    wp Γ Q X
      (enterDenseClearSliceExpr two_cv h.watch_stk h.lit_mark end_p off64 nbA ovfA Js) mA := by
  have hend_nat : end_p.toNat = off64.toNat + sz64.toNat := by
    rw [hend_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine wp_loop_inv
    (ts := [i64])
    (Inv := fun (pB, ()) mB =>
      ∃ lmB, lmB.length = 2 * h1.max_vars.toNat ∧
        off64.toNat ≤ pB.toNat ∧ pB.toNat ≤ off64.toNat + sz64.toNat ∧
        (∀ j < 2 * h1.max_vars.toNat,
          (∃ q, pB.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
            (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
          lmB[j]?.getD 0#8 = 0#8) ∧
        EnterDenseUnfMem h1 h hp vs1 lmB vs1.watch_vec vs1.watch_stk scrA R mB)
    (μ := fun (pB, ()) _ => off64.toNat + sz64.toNat - pB.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨lmA, hlmA, Nat.le_refl _, by omega, hlmA_inv, hmA⟩)
    (fun _ ⟨pB, ⟨⟩⟩ mB ⟨lmB, hlmB, hpB_ge, hpB_le, hlmB_inv, hmB⟩ ihB => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hpB_lt : pB.toNat < off64.toNat + sz64.toNat := by rw [← hend_nat]; assumption
            have hpB_ws : pB.toNat < vs1.watch_stk.length := by omega
            have ⟨w0, hw0_eq, hw0_hi, _hw0_ne, hw0_lt, _hw0_ent⟩ :=
              binOnlyWatchSliceOk_at hslice hpB_ge hpB_lt
            have hw0_at : vs1.watch_stk[pB.toNat]'hpB_ws = w0 := by
              have := hw0_eq; rw [List.getElem?_eq_getElem hpB_ws] at this
              exact Option.some.inj this
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (ts := [i64])
                  (fun (pN, ()) mN =>
                    pN = pB + 1 ∧
                    ∃ lmN, lmN.length = 2 * h1.max_vars.toNat ∧
                      (∀ j < 2 * h1.max_vars.toNat,
                        (∃ q, (pB + 1).toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
                          (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
                        lmN[j]?.getD 0#8 = 0#8) ∧
                      EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec vs1.watch_stk scrA R mN)
                  ?_ ?_
                · intro _ ⟨pN, ⟨⟩⟩ mN ⟨hpN, lmN, hlmN, hlmN_inv, hmN⟩
                  rw [Blocks.get_here]
                  subst hpN
                  have hpB1 : (pB + 1).toNat = pB.toNat + 1 := bv64_add1_lt hpB_lt (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hpB1]; omega
                    · ftactic => exact ⟨lmN, hlmN, by omega, by omega, hlmN_inv, hmN⟩
                · intro _ hJB
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (ts := [])
                        (fun _ mC =>
                          ∃ lmN, lmN.length = 2 * h1.max_vars.toNat ∧
                            (∀ j < 2 * h1.max_vars.toNat,
                              (∃ q, (pB + 1).toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
                                (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
                              lmN[j]?.getD 0#8 = 0#8) ∧
                            EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec vs1.watch_stk scrA R mC)
                        ?_ ?_
                      · intro _ ⟨⟩ mC hC
                        rw [Blocks.get_here]
                        exact hJB (pB + 1, ()) mC ⟨rfl, hC⟩
                      · intro _ hJC
                        have hot_lt :
                            ((vs1.watch_stk[pB.toNat]'hpB_ws &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                              2 * h1.cur_vars.toNat := by
                          rw [hw0_at, BitVec.toNat_setWidth,
                            Nat.mod_eq_of_lt (by have := (w0 &&& 0x7FFFFFFF#32).isLt; omega)]
                          exact hw0_lt
                        have hot_lm :
                            (vs1.watch_stk[pB.toNat]'hpB_ws &&& 0x7FFFFFFF#32).toNat <
                              lmB.length := by
                          rw [hlmB, hw0_at]; omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i mC pkC hpkC hlenC hmC
                            let ot := (vs1.watch_stk[pB.toNat]'hpB_ws &&& 0x7FFFFFFF#32).toNat
                            have hot_mod :
                                ot = (vs1.watch_stk[pB.toNat]'hpB_ws).toNat % 2 ^ 31 := by
                              simp only [ot, BitVec.toNat_and,
                                show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
                                Nat.and_two_pow_sub_one_eq_mod]
                            refine ⟨pkC, by rw [hlenC, hlmB], fun j hj => ?_,
                              enterDenseUnfMem_of_right hmC⟩
                            rw [hpkC, ← hot_mod]
                            by_cases hjot : j = ot
                            · subst hjot; right; rw [List.getElem?_set_self (by omega)]; rfl
                            · rw [List.getElem?_set_ne (by omega)]
                              rcases hlmB_inv j hj with ⟨q, hq1, hq2, hqj⟩ | hz
                              · left
                                have hqne : q ≠ pB.toNat := by
                                  intro hqp; subst hqp
                                  rw [List.getElem?_eq_getElem hpB_ws, Option.getD_some] at hqj
                                  exact hjot hqj.symm
                                have hpB1 : (pB + 1).toNat = pB.toNat + 1 :=
                                  bv64_add1_lt hpB_lt (by omega)
                                exact ⟨q, by omega, hq2, hqj⟩
                              · exact Or.inr hz
        · ftactic =>
            have hpB_ge' : off64.toNat + sz64.toNat ≤ pB.toNat := by rw [← hend_nat]; omega
            have hlm_clr : LitMarksClear h1.max_vars.toNat lmB := fun j hj => by
              rcases hlmB_inv j hj with ⟨q, hq1, hq2, _⟩ | hz
              · omega
              · exact hz
            exact hJif mB ⟨lmB, hlmB, hlm_clr, hmB⟩)

public noncomputable abbrev enterDenseScanSliceExpr
    (two_cv wstk_p vals_p lm_p scr_p scap_pairs nb : BitVec 64)
    (ovf : Bool) (l off64 end_p : BitVec 64) (val_l : BitVec 8)
    (Js : Tup Cont [[i64, Ty.bool]]) : Expr Val Cont [] :=
  Expr.group (sig := [[i64, Ty.bool, i64]])
    (fun _ => Blocks.cons (fun (p_1 : Tup Val [i64, Ty.bool, i64]) =>
      enterDenseClearSliceExpr two_cv wstk_p lm_p end_p off64 p_1.fst p_1.snd.fst Js) .nil)
  fun Js =>
  Expr.group (sig := [[i64, i64]]) (fun Js_1 => Blocks.cons (fun (p_1 : Tup Val [i64, i64]) =>
    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_1.snd.fst, .var end_p, ())⟩ fun p_2 =>
    .jnz (.var p_2.fst)
      (.let_ ⟨.mul i64, (.var p_1.snd.fst, .imm 4, ())⟩ fun p_3 =>
      .let_ ⟨.add i64, (.var wstk_p, .var p_3.fst, ())⟩ fun p_4 =>
      .load i32 (.var p_4.fst) fun ld =>
      .let_ ⟨.add i64, (.var p_1.snd.fst, .imm 1, ())⟩ fun p_5 =>
      Expr.group (sig := [[i64, Ty.bool, i64]])
        (fun _ => Blocks.cons (fun (p : Tup Val [i64, Ty.bool, i64]) =>
          .jump Js_1.fst (.var p.fst, .var p.snd.snd.fst, ())) .nil)
      fun Js_2 =>
      .let_ ⟨.and i32, (.var ld, .imm 2147483648, ())⟩ fun p_6 =>
      .let_ ⟨.cmp .ne i32 Ty.bool rfl, (.var p_6.fst, .imm 0, ())⟩ fun p_7 =>
      .jnz (.var p_7.fst)
        (.let_ ⟨.and i32, (.var ld, .imm 2147483647, ())⟩ fun p =>
        Expr.group (sig := [[i64, Ty.bool]])
          (fun _ => Blocks.cons (fun (p : Tup Val [i64, Ty.bool]) =>
            .jump Js_2.fst (.var p.fst, .var p.snd.fst, .var p_5.fst, ())) .nil)
        fun Js_3 =>
        .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_8 =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_8.fst, .var two_cv, ())⟩ fun p_9 =>
        .jnz (.var p_9.fst)
          (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_10 =>
          .let_ ⟨.add i64, (.var lm_p, .var p_10.fst, ())⟩ fun p_11 =>
          .load i8 (.var p_11.fst) fun ld =>
          .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_12 =>
          .let_ ⟨.zext 8 32, (.var ld, ())⟩ fun p_13 =>
          .let_ ⟨.zext 8 32, (.var p_12.fst, ())⟩ fun p_14 =>
          .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p_13.fst, .var p_14.fst, ())⟩ fun p_15 =>
          .jnz (.var p_15.fst)
            (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_16 =>
            .let_ ⟨.add i64, (.var lm_p, .var p_16.fst, ())⟩ fun p_17 =>
            .let_ ⟨.trunc 32 8, (.imm 1, ())⟩ fun p_18 =>
            .store (.var p_18.fst) (.var p_17.fst)
              (Expr.group (sig := [[i64, Ty.bool]])
                (fun _ => Blocks.cons (fun (p : Tup Val [i64, Ty.bool]) =>
                  .jump Js_3.fst (.var p.fst, .var p.snd.fst, ())) .nil)
              fun Js_4 =>
              .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_19 =>
              .let_ ⟨.sext 8 32, (.var val_l, ())⟩ fun p_20 =>
              .let_ ⟨.sext 8 32, (.var p_19.fst, ())⟩ fun p_21 =>
              .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p_20.fst, .var p_21.fst, ())⟩ fun p_22 =>
              .jnz (.var p_22.fst)
                (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_23 =>
                .let_ ⟨.add i64, (.var vals_p, .var p_23.fst, ())⟩ fun p_24 =>
                .load i8 (.var p_24.fst) fun ld =>
                .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p_25 =>
                .let_ ⟨.sext 8 32, (.var ld, ())⟩ fun p_26 =>
                .let_ ⟨.sext 8 32, (.var p_25.fst, ())⟩ fun p_27 =>
                .let_ ⟨.cmp .eq i32 Ty.bool rfl, (.var p_26.fst, .var p_27.fst, ())⟩ fun p_28 =>
                .jnz (.var p_28.fst)
                  (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p_29 =>
                    .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var l, .var p_29.fst, ())⟩ fun p_30 =>
                    .jnz (.var p_30.fst)
                      (.let_ ⟨.cmp .ult i64 Ty.bool rfl,
                          (.var p_1.fst, .var scap_pairs, ())⟩ fun p_31 =>
                    .jnz (.var p_31.fst)
                      (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_32 =>
                      .let_ ⟨.shl i64, (.var p_1.fst, .var p_32.fst, ())⟩ fun p_33 =>
                      .let_ ⟨.mul i64, (.var p_33.fst, .imm 4, ())⟩ fun p_34 =>
                      .let_ ⟨.add i64, (.var scr_p, .var p_34.fst, ())⟩ fun p_35 =>
                      .let_ ⟨.trunc 64 32, (.var l, ())⟩ fun p_36 =>
                      .store (.var p_36.fst) (.var p_35.fst)
                        (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p_37 =>
                        .let_ ⟨.shl i64, (.var p_1.fst, .var p_37.fst, ())⟩ fun p_38 =>
                        .let_ ⟨.add i64, (.var p_38.fst, .imm 1, ())⟩ fun p_39 =>
                        .let_ ⟨.mul i64, (.var p_39.fst, .imm 4, ())⟩ fun p_40 =>
                        .let_ ⟨.add i64, (.var scr_p, .var p_40.fst, ())⟩ fun p_41 =>
                        .store (.var p.fst) (.var p_41.fst)
                          (.let_ ⟨.add i64, (.var p_1.fst, .imm 1, ())⟩ fun p =>
                            .jump Js_4.fst (.var p.fst, .var ovf, ()))))
                      (.jump Js.fst (.var p_1.fst, .imm true, .var p_5.fst, ())))
                    (.jump Js_4.fst (.var p_1.fst, .var ovf, ())))
                  (.jump Js_4.fst (.var p_1.fst, .var ovf, ())))
                (.jump Js_4.fst (.var p_1.fst, .var ovf, ()))))
            (.jump Js_3.fst (.var p_1.fst, .var ovf, ())))
          (.jump Js_3.fst (.var p_1.fst, .var ovf, ())))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun (p : Tup Val [i64]) =>
            .jump Js_2.fst (.var p_1.fst, .var ovf, .var p.fst, ())) .nil)
        fun Js =>
        .let_ ⟨.cmp .ult i64 Ty.bool rfl, (.var p_5.fst, .var end_p, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.let_ ⟨.add i64, (.var p_5.fst, .imm 1, ())⟩ fun p =>
            .jump Js.fst (.var p.fst, ()))
          (.jump Js.fst (.var p_5.fst, ()))))
      (.jump Js.fst (.var p_1.fst, .var ovf, .var p_1.snd.fst, ()))) .nil)
  fun Js => .jump Js.fst (.var nb, .var off64, ())

public theorem walk_enter_dense_scan_slice_wp {Γ : Env} {X : XPost} {Q : Post []}
    {Js : Tup Cont [[i64, Ty.bool]]}
    {h1 h : FullHdr} {F_cur : List (List Nat)}
    {hp two_cv scap_pairs nb l off64 sz64 end_p : BitVec 64} {ovf : Bool} {val_l : BitVec 8}
    {vs1 : ArrVals} {lmL : List (BitVec 8)} {scrL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hJif : ∀ (r : Tup Val [i64, Ty.bool]) (mB : Mem 64),
      (∃ lmB scrB, lmB.length = 2 * h1.max_vars.toNat ∧
        scrB.length = h1.scratch_cap.toNat ∧ r.1.toNat ≤ h1.scratch_cap.toNat / 2 ∧
        LitMarksClear h1.max_vars.toNat lmB ∧ PairsOk F_cur h1.cur_vars.toNat scrB r.1.toNat ∧
        EnterDenseUnfMem h1 h hp vs1 lmB vs1.watch_vec vs1.watch_stk scrB R mB) →
      Js.fst r mB)
    (htwo_cv : two_cv.toNat = 2 * h1.cur_vars.toNat)
    (hscap : scap_pairs.toNat = h1.scratch_cap.toNat / 2)
    (hcv : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (hmx : h1.max_vars.toNat < 2 * 2 ^ 28)
    (hwc : h1.wcap.toNat < 2 * 2 ^ 28)
    (_hsc : h1.scratch_cap.toNat < 2 * 2 ^ 28)
    (hvals_len : vs1.values.length = 2 * h1.max_vars.toNat)
    (hws_len : vs1.watch_stk.length = h1.wcap.toNat)
    (hoff_le : off64.toNat + sz64.toNat ≤ h1.wcap.toNat)
    (hend_eq : end_p = off64 + sz64)
    (hlmL : lmL.length = 2 * h1.max_vars.toNat)
    (hscrL : scrL.length = h1.scratch_cap.toNat)
    (hl_lt : l.toNat < 2 * h1.cur_vars.toNat)
    (hnb_le : nb.toNat ≤ h1.scratch_cap.toNat / 2)
    (hlm_L : LitMarksClear h1.max_vars.toNat lmL)
    (hpairs : PairsOk F_cur h1.cur_vars.toNat scrL nb.toNat)
    (hslice : BinOnlyWatchSliceOk F_cur h1.cur_vars.toNat vs1.watch_stk l.toNat
      off64.toNat sz64.toNat)
    (hmL : EnterDenseUnfMem h1 h hp vs1 lmL vs1.watch_vec vs1.watch_stk scrL R mL) :
    wp Γ Q X
      (enterDenseScanSliceExpr two_cv h.watch_stk h.values h.lit_mark h.scratch_buf scap_pairs
        nb ovf l off64 end_p val_l Js) mL := by
  have hend_nat : end_p.toNat = off64.toNat + sz64.toNat := by
    rw [hend_eq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine wp_join_group
    (ts := [i64, Ty.bool, i64])
    (fun (nbA, ovfA, _pA, ()) mA =>
      ∃ lmA scrA, lmA.length = 2 * h1.max_vars.toNat ∧
        scrA.length = h1.scratch_cap.toNat ∧
        nbA.toNat ≤ h1.scratch_cap.toNat / 2 ∧
        PairsOk F_cur h1.cur_vars.toNat scrA nbA.toNat ∧
        (∀ j < 2 * h1.max_vars.toNat,
          (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
            (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
          lmA[j]?.getD 0#8 = 0#8) ∧
        EnterDenseUnfMem h1 h hp vs1 lmA vs1.watch_vec vs1.watch_stk scrA R mA)
    ?_ ?_
  · intro _ ⟨nbA, ovfA, _pA, ⟨⟩⟩ mA ⟨lmA, scrA, hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩
    rw [Blocks.get_here]
    exact walk_enter_dense_clear_slice_wp
      (fun mB ⟨lmB, hlmB, hlmB_clr, hmB⟩ =>
        hJif (nbA, ovfA, ()) mB ⟨lmB, scrA, hlmB, hscrA, hnbA, hlmB_clr, hpairsA, hmB⟩)
      htwo_cv hcv hmx hwc (by rw [hws_len]; exact hoff_le) hoff_le hend_eq hlmA hl_lt
      hslice hlmA_inv hmA
  · intro _ hJsA
    refine wp_loop_inv
      (ts := [i64, i64])
      (Inv := fun (nbA, pA, ()) mA =>
        ∃ lmA scrA, lmA.length = 2 * h1.max_vars.toNat ∧
          scrA.length = h1.scratch_cap.toNat ∧
          off64.toNat ≤ pA.toNat ∧ pA.toNat ≤ off64.toNat + sz64.toNat ∧
          nbA.toNat ≤ h1.scratch_cap.toNat / 2 ∧
          PairsOk F_cur h1.cur_vars.toNat scrA nbA.toNat ∧
          (∀ j < 2 * h1.max_vars.toNat,
            (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
              (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
            lmA[j]?.getD 0#8 = 0#8) ∧
          EnterDenseUnfMem h1 h hp vs1 lmA vs1.watch_vec vs1.watch_stk scrA R mA)
      (μ := fun (_nbA, pA, ()) _ => off64.toNat + sz64.toNat - pA.toNat)
      ?_ ?_
    · intro _ _
      sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨lmL, scrL, hlmL, hscrL, Nat.le_refl _, by omega,
            hnb_le, hpairs, fun j hj => Or.inr (hlm_L j hj), hmL⟩
    · intro _ ⟨nbA, pA, ⟨⟩⟩ mA
          ⟨lmA, scrA, hlmA, hscrA, hpA_ge, hpA_le, hnbA, hpairsA, hlmA_inv, hmA⟩ ihA
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hpA_lt : pA.toNat < off64.toNat + sz64.toNat := by rw [← hend_nat]; assumption
            have hpA_ws : pA.toNat < vs1.watch_stk.length := by rw [hws_len]; omega
            have ⟨w0, hw0_eq, hw0_hi, _hw0_ne, hw0_lt, hw0_ent⟩ :=
              binOnlyWatchSliceOk_at hslice hpA_ge hpA_lt
            have hw0_at : vs1.watch_stk[pA.toNat]'hpA_ws = w0 := by
              have := hw0_eq; rw [List.getElem?_eq_getElem hpA_ws] at this
              exact Option.some.inj this
            have hpA1 : (pA + 1).toNat = pA.toNat + 1 := bv64_add1_lt hpA_lt (by omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_group
                  (ts := [i64, Ty.bool, i64])
                  (fun (nbN, _ovfN, pN, ()) mN =>
                    pN = pA + 1 ∧
                    ∃ lmN scrN, lmN.length = 2 * h1.max_vars.toNat ∧
                      scrN.length = h1.scratch_cap.toNat ∧
                      nbN.toNat ≤ h1.scratch_cap.toNat / 2 ∧
                      PairsOk F_cur h1.cur_vars.toNat scrN nbN.toNat ∧
                      (∀ j < 2 * h1.max_vars.toNat,
                        (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
                          (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
                        lmN[j]?.getD 0#8 = 0#8) ∧
                      EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec vs1.watch_stk scrN R mN)
                  ?_ ?_
                · intro _ ⟨nbN, _ovfN, pN, ⟨⟩⟩ mN
                      ⟨hpN, lmN, scrN, hlmN, hscrN, hnbN, hpairsN, hlmN_inv, hmN⟩
                  rw [Blocks.get_here]
                  subst hpN
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hpA1]; omega
                    · ftactic =>
                        exact ⟨lmN, scrN, hlmN, hscrN, by omega, by omega, hnbN, hpairsN,
                          hlmN_inv, hmN⟩
                · intro _ hJA2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (ts := [i64, Ty.bool])
                        (fun (nbN, _ovfN, ()) mN =>
                          ∃ lmN scrN, lmN.length = 2 * h1.max_vars.toNat ∧
                            scrN.length = h1.scratch_cap.toNat ∧
                            nbN.toNat ≤ h1.scratch_cap.toNat / 2 ∧
                            PairsOk F_cur h1.cur_vars.toNat scrN nbN.toNat ∧
                            (∀ j < 2 * h1.max_vars.toNat,
                              (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
                                (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat = j) ∨
                              lmN[j]?.getD 0#8 = 0#8) ∧
                            EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec vs1.watch_stk scrN R mN)
                        ?_ ?_
                      · intro _ ⟨nbN, _ovfN, ⟨⟩⟩ mN hN
                        rw [Blocks.get_here]
                        exact hJA2 (nbN, _ovfN, pA + 1, ()) mN ⟨rfl, hN⟩
                      · intro _ hJA3
                        have hot_lt :
                            ((vs1.watch_stk[pA.toNat]'hpA_ws &&& 0x7FFFFFFF#32).setWidth 64).toNat <
                              2 * h1.cur_vars.toNat := by
                          rw [hw0_at, BitVec.toNat_setWidth,
                            Nat.mod_eq_of_lt (by have := (w0 &&& 0x7FFFFFFF#32).isLt; omega)]
                          exact hw0_lt
                        have hot_lm :
                            (vs1.watch_stk[pA.toNat]'hpA_ws &&& 0x7FFFFFFF#32).toNat <
                              lmA.length := by
                          rw [hlmA, hw0_at]; omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i mLm pkLm hpkLm hlenLm hmLm
                                  refine wp_join_group
                                    (ts := [i64, Ty.bool])
                                    (fun (nbN, _ovfN, ()) mN =>
                                      ∃ lmN scrN, lmN.length = 2 * h1.max_vars.toNat ∧
                                        scrN.length = h1.scratch_cap.toNat ∧
                                        nbN.toNat ≤ h1.scratch_cap.toNat / 2 ∧
                                        PairsOk F_cur h1.cur_vars.toNat scrN nbN.toNat ∧
                                        (∀ j < 2 * h1.max_vars.toNat,
                                          (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
                                            (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
                                              j) ∨
                                          lmN[j]?.getD 0#8 = 0#8) ∧
                                        EnterDenseUnfMem h1 h hp vs1 lmN vs1.watch_vec
                                          vs1.watch_stk scrN R mN)
                                    ?_ ?_
                                  · intro _ ⟨nbN, _ovfN, ⟨⟩⟩ mN hN
                                    rw [Blocks.get_here]
                                    exact hJA3 (nbN, _ovfN, ()) mN hN
                                  · intro _ hJA4
                                    let ot32 := vs1.watch_stk[pA.toNat]'hpA_ws &&& 0x7FFFFFFF#32
                                    have hot_mod : ot32.toNat =
                                        (vs1.watch_stk[pA.toNat]'hpA_ws).toNat % 2 ^ 31 := by
                                      simp only [ot32, BitVec.toNat_and,
                                        show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1
                                          from rfl,
                                        Nat.and_two_pow_sub_one_eq_mod]
                                    have hlm1_len : pkLm.length = 2 * h1.max_vars.toNat := by
                                      rw [hlenLm, hlmA]
                                    have hlm1_inv : ∀ j < 2 * h1.max_vars.toNat,
                                        (∃ q, off64.toNat ≤ q ∧ q < off64.toNat + sz64.toNat ∧
                                          (vs1.watch_stk[q]?.getD 0#32 &&& 0x7FFFFFFF#32).toNat =
                                            j) ∨
                                        pkLm[j]?.getD 0#8 = 0#8 := fun j hj => by
                                      rw [hpkLm, ← hot_mod]
                                      by_cases hjot : j = ot32.toNat
                                      · left; refine ⟨pA.toNat, hpA_ge, hpA_lt, ?_⟩
                                        rw [List.getElem?_eq_getElem hpA_ws, Option.getD_some]
                                        exact hjot.symm
                                      · rcases hlmA_inv j hj with hq | hz
                                        · exact Or.inl hq
                                        · right; rwa [List.getElem?_set_ne (by omega)]
                                    have hot_vals : ot32.toNat < vs1.values.length := by
                                      dsimp only [ot32]; rw [hvals_len, hw0_at]
                                      exact Nat.lt_of_lt_of_le hw0_lt (Nat.mul_le_mul_left 2 hcv)
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i scrP1 hscr1 hlen1 _ mP2 scrP2 hscr2 hlen2 hmP2
                                          have hc_nb : nbA.toNat < scap_pairs.toNat := by
                                            assumption
                                          have hnbA_lt : nbA.toNat < h1.scratch_cap.toNat / 2 := by
                                            rw [← hscap]; exact hc_nb
                                          have h2nb1 : 2 * nbA.toNat + 1 < scrA.length := by
                                            rw [hscrA]; omega
                                          have hnb1_eq : (nbA + 1).toNat = nbA.toNat + 1 :=
                                            bv64_add1_lt hnbA_lt (by omega)
                                          let l32 : BitVec 32 := BitVec.setWidth 32 l
                                          have hl32 : l32.toNat = l.toNat := by
                                            simp only [l32, BitVec.toNat_setWidth]
                                            exact Nat.mod_eq_of_lt (by omega)
                                          have hot_cv : ot32.toNat < 2 * h1.cur_vars.toNat := by
                                            dsimp only [ot32]; rw [hw0_at]; exact hw0_lt
                                          have hent_p : (cnfOfClauses F_cur).EntailsClause
                                              (cnfClause [l32.toNat, ot32.toNat]) := by
                                            dsimp only [ot32]
                                            rw [hl32, hw0_at]; exact hw0_ent
                                          have hpairs2 := pairsOk_push hpairsA
                                            (by rw [hscr1]) hscr2 h2nb1
                                            (by rw [hl32]; exact hl_lt) hot_cv hent_p
                                          rw [← hnb1_eq] at hpairs2
                                          exact ⟨pkLm, scrP2, hlm1_len,
                                            by rw [hlen2, hlen1, hscrA],
                                            by rw [hnb1_eq]; omega, hpairs2, hlm1_inv,
                                            enterDenseUnfMem_of_right hmP2⟩
                                      · ftactic =>
                                          exact ⟨pkLm, scrA, hlm1_len, hscrA, hnbA, hpairsA,
                                            hlm1_inv, enterDenseUnfMem_of_right hmLm⟩
                                      · ftactic =>
                                          exact ⟨pkLm, scrA, hlm1_len, hscrA, hnbA, hpairsA,
                                            hlm1_inv, enterDenseUnfMem_of_right hmLm⟩
                                      · ftactic =>
                                          exact ⟨pkLm, scrA, hlm1_len, hscrA, hnbA, hpairsA,
                                            hlm1_inv, enterDenseUnfMem_of_right hmLm⟩
                                      · ftactic =>
                                          exact ⟨pkLm, scrA, hlm1_len, hscrA, hnbA, hpairsA,
                                            hlm1_inv, enterDenseUnfMem_of_right hmLm⟩
                          · ftactic =>
                              exact ⟨lmA, scrA, hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩
        · ftactic =>
            exact ⟨lmA, scrA, hlmA, hscrA, hnbA, hpairsA, hlmA_inv, hmA⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk
