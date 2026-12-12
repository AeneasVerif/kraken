/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part2
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `kissat_zero_tables_part2` (`Proofs.Internal.kissat_zero_tables_part2`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC ProofUtil

private def zt2C1P (p1 p2 p3 p4 p5 p6 : BitVec 64)
    (mrk ph ptgt pbst wbst : List (BitVec 8)) (lvl : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i8) p1 mrk ⋆ array (t := i8) p2 ph ⋆
    array (t := i8) p3 ptgt ⋆ array (t := i8) p4 pbst ⋆
    array (t := i8) p5 wbst ⋆ array (t := i32) p6 lvl

private def zt2C2P (p1 p2 p3 p4 p5 : BitVec 64)
    (rsns ftrl fdec : List (BitVec 32)) (sc sig : List (BitVec 64)) : Mem 64 → Prop :=
  array (t := i32) p1 rsns ⋆ array (t := i32) p2 ftrl ⋆
    array (t := i32) p3 fdec ⋆ array64 p4 sc ⋆ array64 p5 sig

private def zt2C3P (p1 p2 p3 p4 p5 p6 : BitVec 64)
    (fl hpa pos qp qn qs : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) p1 fl ⋆ array (t := i32) p2 hpa ⋆
    array (t := i32) p3 pos ⋆ array (t := i32) p4 qp ⋆
    array (t := i32) p5 qn ⋆ array (t := i32) p6 qs

private theorem zt2_focus_hdr
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆
      A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ R) m) :
    (H ⋆ (A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆
      A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ R)) m := by
  framecalc

private theorem zt2_pack_abs
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆
      A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ R) m) :
    ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7) ⋆
      ((A8 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17) ⋆
        ((A6 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13) ⋆ (H ⋆ R)))) m := by
  framecalc

private theorem zt2_unpack_abs
    {H A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A7) ⋆
      ((A8 ⋆ A14 ⋆ A15 ⋆ A16 ⋆ A17) ⋆
        ((A6 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13) ⋆ (H ⋆ R)))) m) :
    (H ⋆ A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5 ⋆ A6 ⋆ A7 ⋆ A8 ⋆ A9 ⋆ A10 ⋆ A11 ⋆ A12 ⋆ A13 ⋆
      A14 ⋆ A15 ⋆ A16 ⋆ A17 ⋆ R) m := by
  framecalc

private theorem zt2_perm_21 {A B Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ Rest)) m) : (B ⋆ (A ⋆ Rest)) m := by
  framecalc

private theorem zt2_perm_312 {B A C Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (B ⋆ (A ⋆ (C ⋆ Rest))) m) : (C ⋆ (A ⋆ (B ⋆ Rest))) m := by
  framecalc

private theorem zt2_perm_231 {C A B Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (A ⋆ (B ⋆ Rest))) m) : (A ⋆ (B ⋆ (C ⋆ Rest))) m := by
  framecalc

private theorem zt2_c2_focus_ft {A1 A2 A3 A4 A5 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ Rest) m) :
    (A2 ⋆ (A3 ⋆ (A1 ⋆ A4 ⋆ A5 ⋆ Rest))) m := by
  framecalc

private theorem zt2_c2_unfocus_ft {A1 A2 A3 A4 A5 Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (A2 ⋆ (A3 ⋆ (A1 ⋆ A4 ⋆ A5 ⋆ Rest))) m) :
    ((A1 ⋆ A2 ⋆ A3 ⋆ A4 ⋆ A5) ⋆ Rest) m := by
  framecalc

private theorem bv64_add1_eq {v : BitVec 64} (hlt : v.toNat + 1 < 2 ^ 64) :
    (v + 1#64).toNat = v.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt

private c0_subexpr_slice! zt2Entry from kissat_zero_tables_part2_body at []
  cut [kLoop at [to_group]]
private c0_subexpr zt2Group from kissat_zero_tables_part2_body at [to_group]
private c0_subexpr! zt2Loop from zt2Group at [body 0]
private c0_subexpr_slice! zt2Head from zt2Loop at []
  cut [kIn at [to_jnz, jnzT], kOut at [to_jnz, jnzF]]
private c0_subexpr zt2InLoop from zt2Loop at [to_jnz, jnzT]
private c0_subexpr zt2Exit from zt2Loop at [to_jnz, jnzF]
private c0_subexpr_slice! zt2St1 from zt2InLoop at []
  cut [kSt2 at [to_store 6, storeSkip]]
private c0_subexpr zt2After1 from zt2InLoop at [to_store 6, storeSkip]
private c0_subexpr_slice! zt2St2 from zt2After1 at []
  cut [kSt3 at [to_store 5, storeSkip]]
private c0_subexpr zt2St3 from zt2After1 at [to_store 5, storeSkip]

/-! ## Pure `FullHdr`-Free Subexpression Slice Lemmas -/

private theorem zt2Head_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {mx_bv v : BitVec 64} {kIn kOut : Expr Val Cont []}
    (hIn : v.toNat < mx_bv.toNat → wp Γ Q X kIn m)
    (hOut : ¬ v.toNat < mx_bv.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (zt2Head mx_bv v kIn kOut) m := by
  unfold zt2Head
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn ‹_›
    · ftactic => exact hOut ‹_›

private theorem zt2St1_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p1 p2 p3 p4 p5 p6 v : BitVec 64} {mx : Nat}
    {mrk ph ptgt pbst wbst : List (BitVec 8)} {lvl : List (BitVec 32)}
    {R_sub : Mem 64 → Prop} {kSt2 : Expr Val Cont []}
    (hvlt : v.toNat < mx) (hmx61 : mx ≤ 2 ^ 61)
    (hm1 : mrk.length = mx) (hm2 : ph.length = mx) (hm3 : ptgt.length = mx)
    (hm4 : pbst.length = mx) (hm5 : wbst.length = mx) (hm7 : lvl.length = mx)
    (hm : (zt2C1P p1 p2 p3 p4 p5 p6 mrk ph ptgt pbst wbst lvl ⋆ R_sub) m)
    (hk : ∀ m',
      (zt2C1P p1 p2 p3 p4 p5 p6
        (mrk.set v.toNat 0#8) (ph.set v.toNat 0#8) (ptgt.set v.toNat 0#8)
        (pbst.set v.toNat 0#8) (wbst.set v.toNat 1#8) (lvl.set v.toNat 0#32) ⋆ R_sub) m' →
      wp Γ Q X kSt2 m') :
    wp Γ Q X (zt2St1 p1 p2 p3 p4 p5 p6 v kSt2) m := by
  have b1 := lt_of_lt_of_eq hvlt hm1.symm; have b2 := lt_of_lt_of_eq hvlt hm2.symm
  have b3 := lt_of_lt_of_eq hvlt hm3.symm; have b4 := lt_of_lt_of_eq hvlt hm4.symm
  have b5 := lt_of_lt_of_eq hvlt hm5.symm; have b7 := lt_of_lt_of_eq hvlt hm7.symm
  have l1 := le_of_eq_of_le hm1 hmx61; have l2 := le_of_eq_of_le hm2 hmx61
  have l3 := le_of_eq_of_le hm3 hmx61; have l4 := le_of_eq_of_le hm4 hmx61
  have l5 := le_of_eq_of_le hm5 hmx61; have l7 := le_of_eq_of_le hm7 hmx61
  have _ := b1; have _ := b2; have _ := b3; have _ := b4; have _ := b5; have _ := b7
  have _ := l1; have _ := l2; have _ := l3; have _ := l4; have _ := l5; have _ := l7
  dsimp only [zt2C1P] at hm
  unfold zt2St1
  sym =>
    fsteps_nogrp
    ftactic =>
      apply hk
      dsimp only [zt2C1P]
      framecalc

private theorem zt2St2_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p1 p2 p3 p4 p5 v : BitVec 64} {mx : Nat}
    {rsns ftrl fdec : List (BitVec 32)} {sc sig : List (BitVec 64)}
    {R_sub : Mem 64 → Prop} {kSt3 : Expr Val Cont []}
    (hvlt : v.toNat < mx) (hmx61 : mx ≤ 2 ^ 61) (hmx1_61 : mx + 1 ≤ 2 ^ 61)
    (hmx60 : mx ≤ 2 ^ 60)
    (hm8 : rsns.length = mx) (hm14 : ftrl.length = mx + 1) (hm15 : fdec.length = mx + 1)
    (hm16 : sc.length = mx) (hm17 : sig.length = mx)
    (hm : (zt2C2P p1 p2 p3 p4 p5 rsns ftrl fdec sc sig ⋆ R_sub) m)
    (hk : ∀ m',
      (zt2C2P p1 p2 p3 p4 p5
        (rsns.set v.toNat 0xFFFFFFFF#32) (ftrl.set v.toNat 0#32)
        (fdec.set v.toNat 0xFFFFFFFF#32) (sc.set v.toNat 0#64)
        (sig.set v.toNat 0#64) ⋆ R_sub) m' →
      wp Γ Q X kSt3 m') :
    wp Γ Q X (zt2St2 p1 p2 p3 p4 p5 v kSt3) m := by
  have b8 := lt_of_lt_of_eq hvlt hm8.symm
  have b14 := lt_of_lt_of_eq (Nat.lt_succ_of_lt hvlt) hm14.symm
  have b15 := lt_of_lt_of_eq (Nat.lt_succ_of_lt hvlt) hm15.symm
  have b16 := lt_of_lt_of_eq hvlt hm16.symm
  have b17 := lt_of_lt_of_eq hvlt hm17.symm
  have l8 := le_of_eq_of_le hm8 hmx61; have l14 := le_of_eq_of_le hm14 hmx1_61
  have l15 := le_of_eq_of_le hm15 hmx1_61; have l16 := le_of_eq_of_le hm16 hmx60
  have l17 := le_of_eq_of_le hm17 hmx60
  have _ := b8; have _ := b14; have _ := b15; have _ := b16; have _ := b17
  have _ := l8; have _ := l14; have _ := l15; have _ := l16; have _ := l17
  dsimp only [zt2C2P] at hm
  unfold zt2St2
  sym =>
    fsteps_nogrp
    ftactic =>
      apply hk
      dsimp only [zt2C2P]
      framecalc

private theorem zt2St3_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {p1 p2 p3 p4 p5 p6 v : BitVec 64} {Js : Tup Cont [[i64]]} {mx : Nat}
    {fl hpa pos qp qn qs : List (BitVec 32)}
    {R_sub : Mem 64 → Prop}
    (hvlt : v.toNat < mx) (hmx61 : mx ≤ 2 ^ 61)
    (hm6 : fl.length = mx) (hm9 : hpa.length = mx) (hm10 : pos.length = mx)
    (hm11 : qp.length = mx) (hm12 : qn.length = mx) (hm13 : qs.length = mx)
    (hm : (zt2C3P p1 p2 p3 p4 p5 p6 fl hpa pos qp qn qs ⋆ R_sub) m)
    (hk : ∀ m',
      (zt2C3P p1 p2 p3 p4 p5 p6
        (fl.set v.toNat 0#32) (hpa.set v.toNat 0#32) (pos.set v.toNat 0xFFFFFFFF#32)
        (qp.set v.toNat 0xFFFFFFFF#32) (qn.set v.toNat 0xFFFFFFFF#32)
        (qs.set v.toNat 0#32) ⋆ R_sub) m' →
      Js.1 (v + 1#64, ()) m') :
    wp Γ Q X (zt2St3 p1 p2 p3 p4 p5 p6 Js v) m := by
  have b6 := lt_of_lt_of_eq hvlt hm6.symm; have b9 := lt_of_lt_of_eq hvlt hm9.symm
  have b10 := lt_of_lt_of_eq hvlt hm10.symm; have b11 := lt_of_lt_of_eq hvlt hm11.symm
  have b12 := lt_of_lt_of_eq hvlt hm12.symm; have b13 := lt_of_lt_of_eq hvlt hm13.symm
  have l6 := le_of_eq_of_le hm6 hmx61; have l9 := le_of_eq_of_le hm9 hmx61
  have l10 := le_of_eq_of_le hm10 hmx61; have l11 := le_of_eq_of_le hm11 hmx61
  have l12 := le_of_eq_of_le hm12 hmx61; have l13 := le_of_eq_of_le hm13 hmx61
  have _ := b6; have _ := b9; have _ := b10; have _ := b11; have _ := b12; have _ := b13
  have _ := l6; have _ := l9; have _ := l10; have _ := l11; have _ := l12; have _ := l13
  dsimp only [zt2C3P] at hm
  unfold zt2St3
  sym =>
    fsteps_nogrp
    ftactic =>
      apply hk
      dsimp only [zt2C3P]
      framecalc

private theorem zt2Exit_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {mx_bv p_ftrl p_fdec : BitVec 64} {ftrl fdec : List (BitVec 32)}
    {R_sub : Mem 64 → Prop}
    (hmx1_61 : mx_bv.toNat + 1 ≤ 2 ^ 61)
    (hm14 : ftrl.length = mx_bv.toNat + 1) (hm15 : fdec.length = mx_bv.toNat + 1)
    (hm : (array (t := i32) p_ftrl ftrl ⋆ (array (t := i32) p_fdec fdec ⋆ R_sub)) m)
    (hk : ∀ m',
      (array (t := i32) p_ftrl (ftrl.set mx_bv.toNat 0#32) ⋆
        (array (t := i32) p_fdec (fdec.set mx_bv.toNat 0xFFFFFFFF#32) ⋆ R_sub)) m' →
      Q () m') :
    wp Γ Q X (zt2Exit mx_bv p_ftrl p_fdec) m := by
  have b14 := lt_of_lt_of_eq (Nat.lt_succ_self mx_bv.toNat) hm14.symm
  have b15 := lt_of_lt_of_eq (Nat.lt_succ_self mx_bv.toNat) hm15.symm
  have l14 := le_of_eq_of_le hm14 hmx1_61; have l15 := le_of_eq_of_le hm15 hmx1_61
  have _ := b14; have _ := b15; have _ := l14; have _ := l15; have _ := hk
  unfold zt2Exit
  sym =>
    fsteps_nogrp
    ftactic =>
      exact hk _ (by subst_vars; framecalc)

private theorem zt2Entry_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kLoop : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont []}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X
      (kLoop h.max_vars h.mark h.phases h.phases_target h.phases_best h.walk_best
        h.flags h.level h.reason h.heap h.pos h.q_prev h.q_next h.q_stamp
        h.frame_trail h.frame_dec h.score h.sim_sig) m) :
    wp Γ Q X (zt2Entry hp kLoop) m := by
  unfold zt2Entry
  sym =>
    fsteps_nogrp
    ftactic => exact hk

/-! ## Loop Invariant & Pure Step Lemma -/

private def Zt2Inv (c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 : BitVec 64)
    (c2_1 c2_2 c2_3 c2_4 c2_5 : BitVec 64)
    (c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 : BitVec 64)
    (R0 : Mem 64 → Prop) (mx : Nat) (v : BitVec 64) (m : Mem 64) : Prop :=
  v.toNat ≤ mx ∧
  ∃ (mrk ph ptgt pbst wbst : List (BitVec 8))
    (fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32))
    (sc sig : List (BitVec 64)),
    (mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
      wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
      hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
      qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
      sc.length = mx ∧ sig.length = mx) ∧
    (∀ j < v.toNat,
      mrk[j]? = some 0#8 ∧ ph[j]? = some 0#8 ∧ ptgt[j]? = some 0#8 ∧ pbst[j]? = some 0#8 ∧
      wbst[j]? = some 1#8 ∧ fl[j]? = some 0#32 ∧ lvl[j]? = some 0#32 ∧
      rsns[j]? = some 0xFFFFFFFF#32 ∧ hpa[j]? = some 0#32 ∧ pos[j]? = some 0xFFFFFFFF#32 ∧
      qp[j]? = some 0xFFFFFFFF#32 ∧ qn[j]? = some 0xFFFFFFFF#32 ∧ qs[j]? = some 0#32 ∧
      ftrl[j]? = some 0#32 ∧ fdec[j]? = some 0xFFFFFFFF#32 ∧ sc[j]? = some 0#64 ∧
      sig[j]? = some 0#64) ∧
    (zt2C1P c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 mrk ph ptgt pbst wbst lvl ⋆
      (zt2C2P c2_1 c2_2 c2_3 c2_4 c2_5 rsns ftrl fdec sc sig ⋆
        (zt2C3P c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 fl hpa pos qp qn qs ⋆ R0))) m

private theorem zt2_step_all {mx : Nat} {v : BitVec 64}
    {mrk ph ptgt pbst wbst : List (BitVec 8)}
    {fl lvl rsns hpa pos qp qn qs ftrl fdec : List (BitVec 32)}
    {sc sig : List (BitVec 64)}
    (hlen : mrk.length = mx ∧ ph.length = mx ∧ ptgt.length = mx ∧ pbst.length = mx ∧
      wbst.length = mx ∧ fl.length = mx ∧ lvl.length = mx ∧ rsns.length = mx ∧
      hpa.length = mx ∧ pos.length = mx ∧ qp.length = mx ∧ qn.length = mx ∧
      qs.length = mx ∧ ftrl.length = mx + 1 ∧ fdec.length = mx + 1 ∧
      sc.length = mx ∧ sig.length = mx)
    (hall : ∀ j < v.toNat,
      mrk[j]? = some 0#8 ∧ ph[j]? = some 0#8 ∧ ptgt[j]? = some 0#8 ∧ pbst[j]? = some 0#8 ∧
      wbst[j]? = some 1#8 ∧ fl[j]? = some 0#32 ∧ lvl[j]? = some 0#32 ∧
      rsns[j]? = some 0xFFFFFFFF#32 ∧ hpa[j]? = some 0#32 ∧ pos[j]? = some 0xFFFFFFFF#32 ∧
      qp[j]? = some 0xFFFFFFFF#32 ∧ qn[j]? = some 0xFFFFFFFF#32 ∧ qs[j]? = some 0#32 ∧
      ftrl[j]? = some 0#32 ∧ fdec[j]? = some 0xFFFFFFFF#32 ∧ sc[j]? = some 0#64 ∧
      sig[j]? = some 0#64)
    (hvlt : v.toNat < mx) (hv1 : (v + 1#64).toNat = v.toNat + 1) :
    let vn := v.toNat
    ∀ j < (v + 1#64).toNat,
      (mrk.set vn 0#8)[j]? = some 0#8 ∧ (ph.set vn 0#8)[j]? = some 0#8 ∧
      (ptgt.set vn 0#8)[j]? = some 0#8 ∧ (pbst.set vn 0#8)[j]? = some 0#8 ∧
      (wbst.set vn 1#8)[j]? = some 1#8 ∧ (fl.set vn 0#32)[j]? = some 0#32 ∧
      (lvl.set vn 0#32)[j]? = some 0#32 ∧
      (rsns.set vn 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (hpa.set vn 0#32)[j]? = some 0#32 ∧
      (pos.set vn 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (qp.set vn 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (qn.set vn 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧ (qs.set vn 0#32)[j]? = some 0#32 ∧
      (ftrl.set vn 0#32)[j]? = some 0#32 ∧
      (fdec.set vn 0xFFFFFFFF#32)[j]? = some 0xFFFFFFFF#32 ∧
      (sc.set vn 0#64)[j]? = some 0#64 ∧ (sig.set vn 0#64)[j]? = some 0#64 := by
  intro vn j hj
  rcases hlen with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13,
    hm14, hm15, hm16, hm17⟩
  have hvlt1 : vn < mx + 1 := Nat.lt_succ_of_lt hvlt; rw [hv1] at hj
  by_cases hje : j = vn
  · subst hje
    exact ⟨List.getElem?_set_self (lt_of_lt_of_eq hvlt hm1.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm2.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm3.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm4.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm5.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm6.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm7.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm8.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm9.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm10.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm11.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm12.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm13.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt1 hm14.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt1 hm15.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm16.symm),
      List.getElem?_set_self (lt_of_lt_of_eq hvlt hm17.symm)⟩
  · have hne : vn ≠ j := Ne.symm hje
    have hp := hall j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hje)
    simp only [List.getElem?_set_ne hne]; exact hp

private theorem zt2Group_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {mx_bv c1_1 c1_2 c1_3 c1_4 c1_5 c3_1 c1_6 c2_1 c3_2 c3_3 c3_4 c3_5 c3_6
      c2_2 c2_3 c2_4 c2_5 : BitVec 64}
    {R0 : Mem 64 → Prop}
    (hmx_lt : mx_bv.toNat < 2 * 268435456)
    (hInit : Zt2Inv c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 c2_1 c2_2 c2_3 c2_4 c2_5
      c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 R0 mx_bv.toNat 0#64 m)
    (hExit : ∀ m',
      (zt2C1P c1_1 c1_2 c1_3 c1_4 c1_5 c1_6
        (List.replicate mx_bv.toNat 0#8) (List.replicate mx_bv.toNat 0#8)
        (List.replicate mx_bv.toNat 0#8) (List.replicate mx_bv.toNat 0#8)
        (List.replicate mx_bv.toNat 1#8) (List.replicate mx_bv.toNat 0#32) ⋆
      (zt2C2P c2_1 c2_2 c2_3 c2_4 c2_5
        (List.replicate mx_bv.toNat 0xFFFFFFFF#32)
        (List.replicate (mx_bv.toNat + 1) 0#32)
        (List.replicate (mx_bv.toNat + 1) 0xFFFFFFFF#32)
        (List.replicate mx_bv.toNat 0#64) (List.replicate mx_bv.toNat 0#64) ⋆
      (zt2C3P c3_1 c3_2 c3_3 c3_4 c3_5 c3_6
        (List.replicate mx_bv.toNat 0#32) (List.replicate mx_bv.toNat 0#32)
        (List.replicate mx_bv.toNat 0xFFFFFFFF#32)
        (List.replicate mx_bv.toNat 0xFFFFFFFF#32)
        (List.replicate mx_bv.toNat 0xFFFFFFFF#32)
        (List.replicate mx_bv.toNat 0#32) ⋆ R0))) m' → Q () m') :
    wp Γ Q X
      (zt2Group mx_bv c1_1 c1_2 c1_3 c1_4 c1_5 c3_1 c1_6 c2_1 c3_2 c3_3 c3_4 c3_5 c3_6
        c2_2 c2_3 c2_4 c2_5) m := by
  let mx := mx_bv.toNat
  have hmx61 : mx ≤ 2 ^ 61 := Nat.le_trans (Nat.le_of_lt hmx_lt) (by decide)
  have hmx1_61 : mx + 1 ≤ 2 ^ 61 := Nat.le_trans (Nat.succ_le_of_lt hmx_lt) (by decide)
  have hmx60 : mx ≤ 2 ^ 60 := Nat.le_trans (Nat.le_of_lt hmx_lt) (by decide)
  unfold zt2Group
  refine wp_while_state (ts := [i64]) (α := BitVec 64)
    (fun v => (v, ())) (fun v => mx - v.toNat)
    (fun v m' => Zt2Inv c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 c2_1 c2_2 c2_3 c2_4 c2_5
      c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 R0 mx v m') ?_ ?_
  · intro J hJ; rw [wp_jump]; exact hJ 0#64 m hInit
  · rintro J v m' ⟨hv, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos,
      qp, qn, qs, ftrl, fdec, sc, sig, hlen, hall, hmem⟩ hL
    rw [Blocks.get_here]; dsimp only
    change wp Γ Q X (zt2Loop mx_bv c1_1 c1_2 c1_3 c1_4 c1_5 c3_1 c1_6 c2_1 c3_2 c3_3 c3_4
      c3_5 c3_6 c2_2 c2_3 c2_4 c2_5 (J, ()) v) m'
    rw [zt2Head_eq]
    refine zt2Head_wp (fun hvlt => ?_) (fun hnlt => ?_)
    · change wp Γ Q X (zt2InLoop c1_1 c1_2 c1_3 c1_4 c1_5 c3_1 c1_6 c2_1 c3_2 c3_3 c3_4
        c3_5 c3_6 c2_2 c2_3 c2_4 c2_5 (J, ()) v) m'
      rw [zt2St1_eq]
      have hv1 : (v + 1#64).toNat = v.toNat + 1 :=
        bv64_add1_eq (Nat.lt_trans (Nat.add_lt_add_right hvlt 1)
          (Nat.lt_trans (Nat.add_lt_add_right hmx_lt 1) (by decide)))
      have hstep := zt2_step_all hlen hall hvlt hv1
      rcases hlen with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12,
        hm13, hm14, hm15, hm16, hm17⟩
      refine zt2St1_wp hvlt hmx61 hm1 hm2 hm3 hm4 hm5 hm7 hmem (fun m1 hm_c1 => ?_)
      change wp Γ Q X
        (zt2After1 c3_1 c2_1 c3_2 c3_3 c3_4 c3_5 c3_6 c2_2 c2_3 c2_4 c2_5 (J, ()) v) m1
      rw [zt2St2_eq]
      refine zt2St2_wp hvlt hmx61 hmx1_61 hmx60 hm8 hm14 hm15 hm16 hm17
        (zt2_perm_21 hm_c1) (fun m2 hm_c2 => ?_)
      change wp Γ Q X (zt2St3 c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 (J, ()) v) m2
      refine zt2St3_wp hvlt hmx61 hm6 hm9 hm10 hm11 hm12 hm13
        (zt2_perm_312 hm_c2) (fun m3 hm_c3 => ?_)
      refine hL (v + 1#64) m3
        (by rw [hv1]; exact Nat.sub_lt_sub_left hvlt (Nat.lt_succ_self _)) ?_
      exact ⟨le_of_eq_of_le hv1 (Nat.succ_le_of_lt hvlt),
        mrk.set v.toNat 0#8, ph.set v.toNat 0#8, ptgt.set v.toNat 0#8,
        pbst.set v.toNat 0#8, wbst.set v.toNat 1#8, fl.set v.toNat 0#32,
        lvl.set v.toNat 0#32, rsns.set v.toNat 0xFFFFFFFF#32,
        hpa.set v.toNat 0#32, pos.set v.toNat 0xFFFFFFFF#32,
        qp.set v.toNat 0xFFFFFFFF#32, qn.set v.toNat 0xFFFFFFFF#32,
        qs.set v.toNat 0#32, ftrl.set v.toNat 0#32,
        fdec.set v.toNat 0xFFFFFFFF#32, sc.set v.toNat 0#64,
        sig.set v.toNat 0#64,
        ⟨(List.length_set ..).trans hm1, (List.length_set ..).trans hm2,
          (List.length_set ..).trans hm3, (List.length_set ..).trans hm4,
          (List.length_set ..).trans hm5, (List.length_set ..).trans hm6,
          (List.length_set ..).trans hm7, (List.length_set ..).trans hm8,
          (List.length_set ..).trans hm9, (List.length_set ..).trans hm10,
          (List.length_set ..).trans hm11, (List.length_set ..).trans hm12,
          (List.length_set ..).trans hm13, (List.length_set ..).trans hm14,
          (List.length_set ..).trans hm15, (List.length_set ..).trans hm16,
          (List.length_set ..).trans hm17⟩,
        hstep, zt2_perm_231 hm_c3⟩
    · change wp Γ Q X (zt2Exit mx_bv c2_2 c2_3) m'
      have hveq : v.toNat = mx := Nat.le_antisymm hv (Nat.not_lt.mp hnlt)
      rw [hveq] at hall
      rcases hlen with ⟨hm1', hm2', hm3', hm4', hm5', hm6', hm7', hm8', hm9', hm10',
        hm11', hm12', hm13', hm14', hm15', hm16', hm17'⟩
      have e1 := list_eq_replicate_of_forall hm1' fun j hj => (hall j hj).1
      have e2 := list_eq_replicate_of_forall hm2' fun j hj => (hall j hj).2.1
      have e3 := list_eq_replicate_of_forall hm3' fun j hj => (hall j hj).2.2.1
      have e4 := list_eq_replicate_of_forall hm4' fun j hj => (hall j hj).2.2.2.1
      have e5 := list_eq_replicate_of_forall hm5' fun j hj => (hall j hj).2.2.2.2.1
      have e6 := list_eq_replicate_of_forall hm6' fun j hj => (hall j hj).2.2.2.2.2.1
      have e7 := list_eq_replicate_of_forall hm7' fun j hj => (hall j hj).2.2.2.2.2.2.1
      have e8 := list_eq_replicate_of_forall hm8' fun j hj => (hall j hj).2.2.2.2.2.2.2.1
      have e9 := list_eq_replicate_of_forall hm9' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.1
      have e10 := list_eq_replicate_of_forall hm10' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.2.1
      have e11 := list_eq_replicate_of_forall hm11' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.2.2.1
      have e12 := list_eq_replicate_of_forall hm12' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.2.2.2.1
      have e13 :=
        list_eq_replicate_of_forall hm13' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.2.2.2.2.1
      have e16 :=
        list_eq_replicate_of_forall hm16' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have e17 :=
        list_eq_replicate_of_forall hm17' fun j hj => (hall j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have b14 := lt_of_lt_of_eq (Nat.lt_succ_self mx) hm14'.symm
      have b15 := lt_of_lt_of_eq (Nat.lt_succ_self mx) hm15'.symm
      have eftrl : ftrl.set mx 0#32 = List.replicate (mx + 1) 0#32 := by
        refine list_eq_replicate_of_forall ((List.length_set ..).trans hm14') fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)]
          exact (hall j hlt).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact List.getElem?_set_self b14
      have efdec : fdec.set mx 0xFFFFFFFF#32 = List.replicate (mx + 1) 0xFFFFFFFF#32 := by
        refine list_eq_replicate_of_forall ((List.length_set ..).trans hm15') fun j hj => ?_
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt)]
          exact (hall j hlt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact List.getElem?_set_self b15
      have hm_c2 := zt2_perm_21 hmem
      dsimp only [zt2C2P] at hm_c2
      refine zt2Exit_wp hmx1_61 hm14' hm15' (zt2_c2_focus_ft hm_c2) (fun m_out hm_ft => ?_)
      rw [eftrl, efdec, e8, e16, e17] at hm_ft
      have hm_c2' : (zt2C2P c2_1 c2_2 c2_3 c2_4 c2_5
          (List.replicate mx 0xFFFFFFFF#32) (List.replicate (mx + 1) 0#32)
          (List.replicate (mx + 1) 0xFFFFFFFF#32)
          (List.replicate mx 0#64) (List.replicate mx 0#64) ⋆ _) m_out :=
        zt2_c2_unfocus_ft hm_ft
      have hm_all := zt2_perm_21 hm_c2'
      rw [e1, e2, e3, e4, e5, e7, e6, e9, e10, e11, e12, e13] at hm_all
      exact hExit m_out hm_all

/-- WP soundness proof for `kissat_zero_tables_part2`. -/
public theorem kissat_zero_tables_part2_wp (Γ : Env) :
    ∀ a m Q X, kissatZeroTables2Spec a m Q X → Func.wp Γ kissat_zero_tables_part2_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec, sc, sig,
      R, hmx, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15,
      hm16, hm17, hm, hQ⟩
  have hmx_lt : h.max_vars.toNat < 2 * 268435456 := by simpa [dimacsBound] using hmx
  unfold Func.wp
  rw [zt2Entry_eq]
  refine zt2Entry_wp (zt2_focus_hdr hm) ?_
  refine zt2Group_wp hmx_lt
    ⟨Nat.zero_le _, mrk, ph, ptgt, pbst, wbst, fl, lvl, rsns, hpa, pos, qp, qn, qs, ftrl, fdec,
      sc, sig, ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15,
      hm16, hm17⟩, (fun _ h0 => absurd h0 (Nat.not_lt_zero _)), zt2_pack_abs hm⟩
    (fun m' hm' => hQ m' (zt2_unpack_abs hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Internal
