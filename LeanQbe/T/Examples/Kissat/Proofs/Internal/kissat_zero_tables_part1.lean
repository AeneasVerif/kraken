/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part1
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_zero_tables_part1` (`Proofs.Internal.kissat_zero_tables_part1`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

private def zt1L1A (p1 p2 p3 p4 : BitVec 64)
    (vals wvals lmrk : List (BitVec 8)) (wvec : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) p1 vals ⋆ (array (t := i8) p2 wvals ⋆
    (array (t := i8) p3 lmrk ⋆ array (t := i32) p4 wvec))

private def zt1L1B (p5 p6 p7 : BitVec 64)
    (repr tmk trc : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) p5 repr ⋆ (array (t := i32) p6 tmk ⋆ array (t := i32) p7 trc)

private theorem zt1_focus_hdr {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    (H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R)) m := by framecalc

private theorem zt1_pack_l1 {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m) :
    ((A1 ⋆ (A2 ⋆ (A3 ⋆ A4))) ⋆ ((A5 ⋆ (A6 ⋆ A7)) ⋆ (H ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ R))))))) m := by
  framecalc

private theorem zt1_unpack_all {L1A L1B H A8 A9 A10 A11 R B1 B2 B3 B4 B5 B6 B7 : Mem 64 → Prop}
    {m : Mem 64} (h1 : L1A = (B1 ⋆ (B2 ⋆ (B3 ⋆ B4)))) (h2 : L1B = (B5 ⋆ (B6 ⋆ B7)))
    (hm : (H ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ (L1A ⋆ (L1B ⋆ R))))))) m) :
    (H ⋆ B1 ⋆ B2 ⋆ B3 ⋆ B4 ⋆ B5 ⋆ B6 ⋆ B7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ R) m := by
  subst h1; subst h2; framecalc

private theorem zt1_l1_to_b {A1 A2 A3 A4 B Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : ((A1 ⋆ (A2 ⋆ (A3 ⋆ A4))) ⋆ (B ⋆ Rest)) m) :
    (A4 ⋆ (B ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ Rest))) m := by framecalc

private theorem zt1_l1_from_b {A4 B A1 A2 A3 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A4 ⋆ (B ⋆ ((A1 ⋆ (A2 ⋆ A3)) ⋆ Rest))) m) :
    ((A1 ⋆ (A2 ⋆ (A3 ⋆ A4))) ⋆ (B ⋆ Rest)) m := by framecalc

private theorem zt1_after_l1 {L1A L1B H A8 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (L1A ⋆ (L1B ⋆ (H ⋆ (A8 ⋆ Rest)))) m) : (H ⋆ (A8 ⋆ (Rest ⋆ (L1A ⋆ L1B)))) m := by framecalc

private theorem zt1_focus_2 {H A8 A9 A10 A11 R Tail : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A8 ⋆ ((A9 ⋆ (A10 ⋆ (A11 ⋆ R))) ⋆ Tail))) m) :
    (H ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ (A8 ⋆ (Tail ⋆ R)))))) m := by framecalc

private theorem zt1_perm_21 {A B Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ Rest)) m) : (B ⋆ (A ⋆ Rest)) m := by framecalc

private theorem zt1_perm_312 {A B C Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ Rest))) m) : (C ⋆ (B ⋆ (A ⋆ Rest))) m := by framecalc

private theorem zt1_perm_4123 {A B C D Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ (D ⋆ Rest)))) m) : (D ⋆ (B ⋆ (A ⋆ (C ⋆ Rest)))) m := by framecalc

private theorem zt1_done_order {A11 H A10 A9 A8 L1A L1B R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A11 ⋆ (H ⋆ (A10 ⋆ (A9 ⋆ (A8 ⋆ ((L1A ⋆ L1B) ⋆ R)))))) m) :
    (H ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (A11 ⋆ (L1A ⋆ (L1B ⋆ R))))))) m := by framecalc

private theorem bv64_add1_eq {v : BitVec 64} (hlt : v.toNat + 1 < 2 ^ 64) :
    (v + 1).toNat = v.toNat + 1 := by
  change (v + 1#64).toNat = v.toNat + 1; rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt

private c0_subexpr_slice! zt1Entry from kissat_zero_tables_part1_body at [] cut [kL1 at [to_group]]
private c0_subexpr zt1G1 from kissat_zero_tables_part1_body at [to_group]
private c0_subexpr! zt1L1Body from zt1G1 at [body 0]
private c0_subexpr_slice! zt1Head1 from zt1L1Body at []
  cut [kIn1 at [to_jnz, jnzT], kOut1 at [to_jnz, jnzF]]
private c0_subexpr zt1In1 from zt1L1Body at [to_jnz, jnzT]
private c0_subexpr_slice! zt1In1A from zt1In1 at [] cut [kIn1B at [to_store 4, storeSkip]]
private c0_subexpr zt1In1B from zt1In1 at [to_store 4, storeSkip]
private c0_subexpr zt1After1 from zt1L1Body at [to_jnz, jnzF]
private c0_subexpr zt1AfterWstk from zt1After1 at [to_group, body 0]
private c0_subexpr_slice! zt1Pre2 from zt1AfterWstk at [] cut [kL2 at [to_group]]
private c0_subexpr zt1G2 from zt1AfterWstk at [to_group]
private c0_subexpr zt1After2 from zt1G2 at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! zt1Pre3 from zt1After2 at [] cut [kL3 at [to_group]]
private c0_subexpr zt1G3 from zt1After2 at [to_group]
private c0_subexpr zt1After3 from zt1G3 at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! zt1Pre4 from zt1After3 at [] cut [kL4 at [to_group]]
private c0_subexpr zt1G4 from zt1After3 at [to_group]

private theorem zt1Entry_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kL1 : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kL1 (h.max_vars <<< (1 : Nat)) h.values h.walk_vals h.lit_mark h.watch_vec
      h.repr h.tarjan_mark h.tarjan_reach) m) : wp Γ Q X (zt1Entry hp kL1) m := by
  unfold zt1Entry; sym => fsteps_nogrp; ftactic => exact hk

private theorem zt1Head1_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {nlits i : BitVec 64} {kIn kOut : Expr Val Cont []}
    (hIn : i.toNat < nlits.toNat → wp Γ Q X kIn m)
    (hOut : ¬ i.toNat < nlits.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (zt1Head1 nlits i kIn kOut) m := by
  unfold zt1Head1
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn ‹_›
    · ftactic => exact hOut ‹_›

private theorem zt1In1A_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p1 p2 p3 p4 i : BitVec 64} {nl : Nat}
    {vals wvals lmrk : List (BitVec 8)} {wvec : List (BitVec 32)}
    {R_sub : Mem 64 → Prop} {kIn1B : Expr Val Cont []}
    (hilt : i.toNat < nl) (hnl60 : nl ≤ 2 ^ 60)
    (hv : vals.length = nl) (hwv : wvals.length = nl) (hlm : lmrk.length = nl)
    (hwvc : wvec.length = 2 * nl) (hm : (zt1L1A p1 p2 p3 p4 vals wvals lmrk wvec ⋆ R_sub) m)
    (hk : ∀ m', (zt1L1A p1 p2 p3 p4 (vals.set i.toNat 0#8) (wvals.set i.toNat 0#8)
      (lmrk.set i.toNat 0#8) (wvec.set (2 * i.toNat) 0#32) ⋆ R_sub) m' → wp Γ Q X kIn1B m') :
    wp Γ Q X (zt1In1A p1 p2 p3 p4 i kIn1B) m := by
  have hshl1 : (i <<< (((1#32 : BitVec 32).signExtend 64).toNat % 64)).toNat = 2 * i.toNat := by
    change (i <<< (1 : Nat)).toNat = 2 * i.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [Nat.pow_one, Nat.mul_comm _ 2]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (by decide : 2 * 2 ^ 60 ≤ 2 ^ 64))
  have b1 := lt_of_lt_of_eq hilt hv.symm; have b2 := lt_of_lt_of_eq hilt hwv.symm
  have b3 := lt_of_lt_of_eq hilt hlm.symm
  have b4 : (i <<< (((1#32 : BitVec 32).signExtend 64).toNat % 64)).toNat < wvec.length := by
    rw [hshl1, hwvc]; omega
  have l1 : vals.length ≤ 2 ^ 61 := by omega
  have l2 : wvals.length ≤ 2 ^ 61 := by omega
  have l3 : lmrk.length ≤ 2 ^ 61 := by omega
  have l4 : wvec.length ≤ 2 ^ 61 := by omega
  have _ := b1; have _ := b2; have _ := b3; have _ := b4
  have _ := l1; have _ := l2; have _ := l3; have _ := l4
  dsimp only [zt1L1A] at hm; unfold zt1In1A
  sym =>
    fsteps_nogrp; ftactic => apply hk; subst_vars; rw [hshl1] at *; dsimp only [zt1L1A]; framecalc

private theorem zt1In1B_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p4 p5 p6 p7 i : BitVec 64} {Js : Tup Cont [[i64]]} {nl : Nat}
    {wvec repr tmk trc : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hilt : i.toNat < nl) (hnl60 : nl ≤ 2 ^ 60)
    (hwvc : wvec.length = 2 * nl) (hr : repr.length = nl)
    (htk : tmk.length = nl) (htr : trc.length = nl)
    (hm : (array (t := i32) p4 wvec ⋆ (zt1L1B p5 p6 p7 repr tmk trc ⋆ R_sub)) m)
    (hk : ∀ m', (array (t := i32) p4 (wvec.set (2 * i.toNat + 1) 0#32) ⋆
      (zt1L1B p5 p6 p7 (repr.set i.toNat (i.setWidth 32))
        (tmk.set i.toNat 0#32) (trc.set i.toNat 0#32) ⋆ R_sub)) m' → Js.1 (i + 1#64, ()) m') :
    wp Γ Q X (zt1In1B p4 p5 p6 p7 Js i) m := by
  have hshl1_add :
      (i <<< (((1#32 : BitVec 32).signExtend 64).toNat % 64) + 1#64).toNat = 2 * i.toNat + 1 := by
    change (i <<< (1 : Nat) + 1#64).toNat = 2 * i.toNat + 1
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [Nat.pow_one, Nat.mul_comm _ 2]; have h1 : 2 * i.toNat < 2 ^ 62 := by omega
    change ((2 * i.toNat) % 2 ^ 64 + 1) % 2 ^ 64 = 2 * i.toNat + 1
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]; exact Nat.mod_eq_of_lt (by omega)
  have b4 : (i <<< (((1#32 : BitVec 32).signExtend 64).toNat % 64) + 1#64).toNat < wvec.length := by
    rw [hshl1_add, hwvc]; omega
  have b5 := lt_of_lt_of_eq hilt hr.symm; have b6 := lt_of_lt_of_eq hilt htk.symm
  have b7 := lt_of_lt_of_eq hilt htr.symm
  have l4 : wvec.length ≤ 2 ^ 61 := by omega
  have l5 : repr.length ≤ 2 ^ 61 := by omega
  have l6 : tmk.length ≤ 2 ^ 61 := by omega
  have l7 : trc.length ≤ 2 ^ 61 := by omega
  have _ := b4; have _ := b5; have _ := b6; have _ := b7
  have _ := l4; have _ := l5; have _ := l6; have _ := l7
  dsimp only [zt1L1B] at hm; unfold zt1In1B
  sym =>
    fsteps_nogrp
    ftactic => apply hk; subst_vars; rw [hshl1_add] at *; dsimp only [zt1L1B]; framecalc

private def Zt1L1Inv (p1 p2 p3 p4 p5 p6 p7 : BitVec 64) (R1 : Mem 64 → Prop)
    (mx : Nat) (i : BitVec 64) (m : Mem 64) : Prop :=
  i.toNat ≤ 2 * mx ∧
  ∃ (vals wvals lmrk : List (BitVec 8)) (wvec repr tmk trc : List (BitVec 32)),
    (vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
      wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx) ∧
    (∀ j < i.toNat,
      vals[j]? = some 0#8 ∧ wvals[j]? = some 0#8 ∧ lmrk[j]? = some 0#8 ∧
      wvec[2 * j]? = some 0#32 ∧ wvec[2 * j + 1]? = some 0#32 ∧
      repr[j]? = some (BitVec.ofNat 32 j) ∧ tmk[j]? = some 0#32 ∧ trc[j]? = some 0#32) ∧
    (zt1L1A p1 p2 p3 p4 vals wvals lmrk wvec ⋆ (zt1L1B p5 p6 p7 repr tmk trc ⋆ R1)) m

private theorem zt1_l1_step_all {mx : Nat} {i : BitVec 64}
    {vals wvals lmrk : List (BitVec 8)} {wvec repr tmk trc : List (BitVec 32)}
    (hlen : vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
      wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx)
    (hall : ∀ j < i.toNat,
      vals[j]? = some 0#8 ∧ wvals[j]? = some 0#8 ∧ lmrk[j]? = some 0#8 ∧
      wvec[2 * j]? = some 0#32 ∧ wvec[2 * j + 1]? = some 0#32 ∧
      repr[j]? = some (BitVec.ofNat 32 j) ∧ tmk[j]? = some 0#32 ∧ trc[j]? = some 0#32)
    (hilt : i.toNat < 2 * mx) (hi1 : (i + 1).toNat = i.toNat + 1) :
    let n := i.toNat
    ∀ j < (i + 1).toNat,
      (vals.set n 0#8)[j]? = some 0#8 ∧ (wvals.set n 0#8)[j]? = some 0#8 ∧
      (lmrk.set n 0#8)[j]? = some 0#8 ∧
      ((wvec.set (2 * n) 0#32).set (2 * n + 1) 0#32)[2 * j]? = some 0#32 ∧
      ((wvec.set (2 * n) 0#32).set (2 * n + 1) 0#32)[2 * j + 1]? = some 0#32 ∧
      (repr.set n (i.setWidth 32))[j]? = some (BitVec.ofNat 32 j) ∧
      (tmk.set n 0#32)[j]? = some 0#32 ∧ (trc.set n 0#32)[j]? = some 0#32 := by
  intro n j hj; rcases hlen with ⟨hv, hwv, hlm, hwvc, hr, htk, htr⟩; rw [hi1] at hj
  by_cases hje : j = n
  · subst hje
    have hw0 : 2 * n < wvec.length := by omega
    have hw1 : 2 * n + 1 < (wvec.set (2 * n) 0#32).length := by rw [List.length_set]; omega
    have hisw : i.setWidth 32 = BitVec.ofNat 32 n := by
      apply BitVec.eq_of_toNat_eq; dsimp only [n]; simp [BitVec.toNat_setWidth]
    refine ⟨List.getElem?_set_self (lt_of_lt_of_eq hilt hv.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hilt hwv.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hilt hlm.symm), ?_, List.getElem?_set_self hw1, ?_,
      List.getElem?_set_self (lt_of_lt_of_eq hilt htk.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hilt htr.symm)⟩
    · rw [List.getElem?_set_ne (by omega : 2 * n + 1 ≠ 2 * n)]; exact List.getElem?_set_self hw0
    · rw [hisw]; exact List.getElem?_set_self (lt_of_lt_of_eq hilt hr.symm)
  · have hne : n ≠ j := Ne.symm hje
    have hp := hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje)
    rw [List.getElem?_set_ne hne, List.getElem?_set_ne hne, List.getElem?_set_ne hne,
      List.getElem?_set_ne (by omega : 2 * n + 1 ≠ 2 * j),
      List.getElem?_set_ne (by omega : 2 * n ≠ 2 * j),
      List.getElem?_set_ne (by omega : 2 * n + 1 ≠ 2 * j + 1),
      List.getElem?_set_ne (by omega : 2 * n ≠ 2 * j + 1),
      List.getElem?_set_ne hne, List.getElem?_set_ne hne, List.getElem?_set_ne hne]
    exact hp

private theorem zt1G1_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp nlits p1 p2 p3 p4 p5 p6 p7 : BitVec 64} {mx : Nat} {R1 : Mem 64 → Prop}
    (hmx_lt : mx < 2 * 268435456) (hnl_eq : nlits.toNat = 2 * mx)
    (hInit : Zt1L1Inv p1 p2 p3 p4 p5 p6 p7 R1 mx 0#64 m)
    (hOut : ∀ m', (zt1L1A p1 p2 p3 p4 (List.replicate (2 * mx) 0#8)
      (List.replicate (2 * mx) 0#8) (List.replicate (2 * mx) 0#8) (List.replicate (4 * mx) 0#32) ⋆
      (zt1L1B p5 p6 p7 ((List.range (2 * mx)).map (BitVec.ofNat 32))
        (List.replicate (2 * mx) 0#32) (List.replicate (2 * mx) 0#32) ⋆ R1)) m' →
      wp Γ Q X (zt1After1 hp) m') : wp Γ Q X (zt1G1 hp nlits p1 p2 p3 p4 p5 p6 p7) m := by
  have hnl60 : 2 * mx ≤ 2 ^ 60 := by omega
  unfold zt1G1
  refine wp_while_state (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => 2 * mx - i.toNat)
    (fun i m' => Zt1L1Inv p1 p2 p3 p4 p5 p6 p7 R1 mx i m')
    (fun J hJ => by rw [wp_jump]; exact hJ 0#64 m hInit) ?_
  rintro J i m' ⟨hi, vals, wvals, lmrk, wvec, repr, tmk, trc, hlen, hall, hmem⟩ hL
  rw [Blocks.get_here]; dsimp only
  change wp Γ Q X (zt1L1Body hp nlits p1 p2 p3 p4 p5 p6 p7 (J, ()) i) m'
  rw [zt1Head1_eq]; refine zt1Head1_wp (fun hilt' => ?_) (fun hnlt' => ?_)
  · have hilt : i.toNat < 2 * mx := hnl_eq ▸ hilt'
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_eq (by omega)
    have hstep := zt1_l1_step_all hlen hall hilt hi1
    rcases hlen with ⟨hv, hwv, hlm, hwvc, hr, htk, htr⟩
    change wp Γ Q X (zt1In1 p1 p2 p3 p4 p5 p6 p7 (J, ()) i) m'; rw [zt1In1A_eq]
    refine zt1In1A_wp (nl := 2 * mx) hilt hnl60 hv hwv hlm (by rw [hwvc]; omega) hmem
      fun m1 hm1 => ?_
    change wp Γ Q X (zt1In1B p4 p5 p6 p7 (J, ()) i) m1; dsimp only [zt1L1A] at hm1
    have hwvc1 : (wvec.set (2 * i.toNat) 0#32).length = 2 * (2 * mx) := by
      rw [List.length_set, hwvc]; omega
    refine zt1In1B_wp (nl := 2 * mx) hilt hnl60 hwvc1 hr htk htr (zt1_l1_to_b hm1) fun m2 hm2 => ?_
    refine hL (i + 1) m2 (by rw [hi1]; omega) ⟨by rw [hi1]; omega, _, _, _, _, _, _, _,
      ⟨(List.length_set ..).trans hv, (List.length_set ..).trans hwv,
        (List.length_set ..).trans hlm,
        (List.length_set ..).trans ((List.length_set ..).trans hwvc),
        (List.length_set ..).trans hr, (List.length_set ..).trans htk,
        (List.length_set ..).trans htr⟩, hstep, zt1_l1_from_b hm2⟩
  · have hieq : i.toNat = 2 * mx := by rw [hnl_eq] at hnlt'; omega
    rw [hieq] at hall; rcases hlen with ⟨hv, hwv, hlm, hwvc, hr, htk, htr⟩
    have e4 : wvec = List.replicate (4 * mx) 0#32 := by
      simpa [show 2 * (2 * mx) = 4 * mx by omega] using
        wvec_eq_replicate_of_pairs (n := 2 * mx) (by rw [hwvc]; omega)
          fun j hj => ⟨(hall j hj).2.2.2.1, (hall j hj).2.2.2.2.1⟩
    rw [list_eq_replicate_of_forall hv fun j hj => (hall j hj).1,
      list_eq_replicate_of_forall hwv fun j hj => (hall j hj).2.1,
      list_eq_replicate_of_forall hlm fun j hj => (hall j hj).2.2.1, e4,
      list_eq_map_range_of_forall hr fun j hj => (hall j hj).2.2.2.2.2.1,
      list_eq_replicate_of_forall htk fun j hj => (hall j hj).2.2.2.2.2.2.1,
      list_eq_replicate_of_forall htr fun j hj => (hall j hj).2.2.2.2.2.2.2] at hmem
    exact hOut m' hmem

/-! ## Parametric 1-Array Fill Loop Combinator (Unifies Loops 2, 3, and 4) -/

private noncomputable def zt1FillExpr (ptr : Val i64) (limArg : Arg Val i64) (val : Val i32)
    (kExit : Expr Val Cont []) : Expr Val Cont [] :=
  @Expr.group Val Cont [] [[i64]]
    (fun Js =>
      Blocks.cons
        (fun p : Tup Val [i64] =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                      args := (Arg.var p.fst, limArg, ()) } fun p1 =>
            Expr.jnz (Arg.var p1.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p.fst, Arg.imm 4, ()) } fun p2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var ptr, Arg.var p2.fst, ()) } fun p3 =>
                  Expr.store (t := i32) (Arg.imm val) (Arg.var p3.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var p.fst, Arg.imm 1, ()) } fun p4 =>
                      Expr.jump Js.fst (Arg.var p4.fst, ())))
              kExit)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private def Zt1FillInv (ptr : BitVec 64) (n : Nat) (v : BitVec 32) (R_sub : Mem 64 → Prop)
    (k : BitVec 64) (m : Mem 64) : Prop :=
  k.toNat ≤ n ∧
  ∃ xs : List (BitVec 32), xs.length = n ∧ (∀ j < k.toNat, xs[j]? = some v) ∧
    (array (t := i32) ptr xs ⋆ R_sub) m

private theorem zt1Fill_step_pure {n : Nat} {v : BitVec 32} {k : BitVec 64} {xs : List (BitVec 32)}
    (hxs : xs.length = n) (hall : ∀ j < k.toNat, xs[j]? = some v)
    (hlt : k.toNat < n) (hk1 : (k + 1).toNat = k.toNat + 1) :
    (k + 1).toNat ≤ n ∧ (xs.set k.toNat v).length = n ∧
      ∀ j < (k + 1).toNat, (xs.set k.toNat v)[j]? = some v := by
  refine ⟨by rw [hk1]; omega, (List.length_set ..).trans hxs, fun j hj => ?_⟩
  rw [hk1] at hj
  by_cases hje : j = k.toNat
  · subst hje; exact List.getElem?_set_self (lt_of_lt_of_eq hlt hxs.symm)
  · rw [List.getElem?_set_ne (Ne.symm hje)]
    exact hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje)

private theorem zt1FillExpr_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {ptr : BitVec 64} {limArg : Arg Val i64} {val : BitVec 32} {kExit : Expr Val Cont []}
    {xs0 : List (BitVec 32)} {R_sub : Mem 64 → Prop} {n : Nat}
    (hlim : limArg.val.toNat = n) (hn_le : n ≤ 2 ^ 61) (hxs0 : xs0.length = n)
    (hm : (array (t := i32) ptr xs0 ⋆ R_sub) m)
    (hOut : ∀ m', (array (t := i32) ptr (List.replicate n val) ⋆ R_sub) m' → wp Γ Q X kExit m') :
    wp Γ Q X (zt1FillExpr ptr limArg val kExit) m := by
  unfold zt1FillExpr
  refine wp_while_state (ts := [i64]) (α := BitVec 64) (fun k => (k, ())) (fun k => n - k.toNat)
    (fun k m' => Zt1FillInv ptr n val R_sub k m')
    (fun J hJ => by
      rw [wp_jump]
      exact hJ 0#64 m ⟨Nat.zero_le _, xs0, hxs0, fun _ h0 => absurd h0 (Nat.not_lt_zero _), hm⟩)
    ?_
  rintro J k m' ⟨hk, xs, hxs, hall, hmem⟩ hL
  rw [Blocks.get_here]; dsimp only
  have l1 : xs.length ≤ 2 ^ 61 := le_of_eq_of_le hxs hn_le
  have _ := l1
  cases limArg <;> dsimp only [Arg.val] at hlim
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hkt : k.toNat < n := hlim ▸ ‹_›
          have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_eq (by omega)
          rw [hk1]; omega
      · ftactic =>
          have hkt : k.toNat < n := hlim ▸ ‹_›
          have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_eq (by omega)
          have hst := zt1Fill_step_pure hxs hall hkt hk1
          subst_vars
          exact ⟨hst.1, _, hst.2.1, hst.2.2, by framecalc⟩
      · ftactic =>
          have hkeq : k.toNat = n := by have : ¬ k.toNat < n := hlim ▸ ‹_›; omega
          rw [hkeq] at hall; rw [list_eq_replicate_of_forall hxs hall] at hmem
          exact hOut m' hmem
  · sym =>
      fsteps_nogrp
      · ftactic =>
          have hkt : k.toNat < n := hlim ▸ ‹_›
          have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_eq (by omega)
          rw [hk1]; omega
      · ftactic =>
          have hkt : k.toNat < n := hlim ▸ ‹_›
          have hk1 : (k + 1).toNat = k.toNat + 1 := bv64_add1_eq (by omega)
          have hst := zt1Fill_step_pure hxs hall hkt hk1
          subst_vars
          exact ⟨hst.1, _, hst.2.1, hst.2.2, by framecalc⟩
      · ftactic =>
          have hkeq : k.toNat = n := by have : ¬ k.toNat < n := hlim ▸ ‹_›; omega
          rw [hkeq] at hall; rw [list_eq_replicate_of_forall hxs hall] at hmem
          exact hOut m' hmem

/-! ## Header Load & Conditional `watch_stk` Helpers -/

private theorem zt1After1_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {wstk : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hwcap_lt : h.wcap.toNat < 2 * 268435456) (hwk : wstk.length = h.wcap.toNat)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.watch_stk wstk ⋆ R_sub)) m)
    (hOut : ∀ m', (Eq (h.At hp) ⋆ (array (t := i32) h.watch_stk
      (if 0 < h.wcap.toNat then wstk.set 0 0#32 else wstk) ⋆ R_sub)) m' →
      wp Γ Q X (zt1AfterWstk hp) m') : wp Γ Q X (zt1After1 hp) m := by
  let wstk' := if 0 < h.wcap.toNat then wstk.set 0 0#32 else wstk
  unfold zt1After1
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_join_group (ts := [])
        (fun _ mw => (Eq (h.At hp) ⋆ (array (t := i32) h.watch_stk wstk' ⋆ R_sub)) mw)
        (fun _ ⟨⟩ mw hmw => by rw [Blocks.get_here]; exact hOut mw hmw) fun _ _ => ?_
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hwpos : 0 < h.wcap.toNat := ‹_›
            have b0 : 0 < wstk.length := hwk ▸ hwpos
            have l0 : wstk.length ≤ 2 ^ 61 := by rw [hwk]; omega
            have _ := b0; have _ := l0
            sym => fsteps_nogrp; ftactic =>
              subst_vars; dsimp only [wstk']; rw [ite_eq_left hwpos]; framecalc
        · ftactic =>
            have hwz : ¬ 0 < h.wcap.toNat := ‹_›
            sym => fsteps_nogrp; ftactic => dsimp only [wstk']; rw [ite_eq_right hwz]; exact hm

private theorem zt1Pre2_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kL2 : Val i64 → Val i64 → Expr Val Cont []} (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kL2 h.min_stk (h.min_depth <<< (1 : Nat))) m) :
    wp Γ Q X (zt1Pre2 hp kL2) m := by
  unfold zt1Pre2; sym => fsteps_nogrp; ftactic => exact hk

private theorem zt1Pre3_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kL3 : Val i64 → Expr Val Cont []} (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kL3 h.glue_used) m) : wp Γ Q X (zt1Pre3 hp kL3) m := by
  unfold zt1Pre3; sym => fsteps_nogrp; ftactic => exact hk

private theorem zt1Pre4_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kL4 : Val i64 → Expr Val Cont []} (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kL4 h.last_learned) m) : wp Γ Q X (zt1Pre4 hp kL4) m := by
  unfold zt1Pre4; sym => fsteps_nogrp; ftactic => exact hk

/-- WP soundness proof for `kissat_zero_tables_part1`. -/
public theorem kissat_zero_tables_part1_wp (Γ : Env) :
    ∀ a m Q X, kissatZeroTables1Spec a m Q X →
      Func.wp Γ kissat_zero_tables_part1_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, R,
      hmx, hmd, hwcap, hvl, hwvl, hlml, hwvc, hrp, htmk, htrc, hwk, hms, hgu, hll, hm, hQ⟩
  let mx := h.max_vars.toNat; let md := h.min_depth.toNat
  have hmx_lt : mx < 2 * 268435456 := by simpa [dimacsBound] using hmx
  have hwcap_lt : h.wcap.toNat < 2 * 268435456 := by simpa [dimacsBound] using hwcap
  have hnl_eq : (h.max_vars <<< (1 : Nat)).toNat = 2 * mx := by
    rw [bv64_shl_eq 1 (by omega), BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hmc_eq : (h.min_depth <<< (1 : Nat)).toNat = 2 * md := by
    rw [bv64_shl_eq 1 (by omega), BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold Func.wp; rw [zt1Entry_eq]; refine zt1Entry_wp (zt1_focus_hdr hm) ?_
  refine zt1G1_wp hmx_lt hnl_eq ⟨Nat.zero_le _, vals, wvals, lmrk, wvec, repr, tmk, trc,
    ⟨hvl, hwvl, hlml, hwvc, hrp, htmk, htrc⟩, (fun _ h0 => absurd h0 (Nat.not_lt_zero _)),
    zt1_pack_l1 hm⟩ fun m1 hm1 => ?_
  refine zt1After1_wp hwcap_lt hwk (zt1_after_l1 hm1) fun m2 hm2 => ?_
  rw [zt1Pre2_eq]; have hm2_f := zt1_focus_2 hm2; refine zt1Pre2_wp hm2_f ?_
  refine zt1FillExpr_wp (limArg := Arg.var (h.min_depth <<< (1 : Nat))) (val := 0#32)
    (kExit := zt1After2 hp) (n := 2 * md)
    hmc_eq (by omega) hms (zt1_perm_21 hm2_f) fun m3 hm3 => ?_
  rw [zt1Pre3_eq]; refine zt1Pre3_wp (zt1_perm_21 hm3) ?_
  refine zt1FillExpr_wp (limArg := Arg.imm 64) (val := 0#32)
    (kExit := zt1After3 hp) (n := 64)
    rfl (by decide) hgu (zt1_perm_312 hm3) fun m4 hm4 => ?_
  rw [zt1Pre4_eq]; refine zt1Pre4_wp (zt1_perm_21 hm4) ?_
  refine zt1FillExpr_wp (limArg := Arg.imm 16) (val := 0xFFFFFFFF#32)
    (kExit := Expr.ret ()) (n := 16)
    rfl (by decide) hll (zt1_perm_4123 hm4) fun m5 hm5 => ?_
  rw [wp_ret]; exact hQ m5 (zt1_unpack_all rfl rfl (zt1_done_order hm5))

end LeanQbe.T.Examples.Kissat.Proofs.Internal
