/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate_dir
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Soundness Proof for `kissat_find_equivalence_gate_dir`
(`Proofs.Gates.kissat_find_equivalence_gate_dir`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Src.Gates

private theorem bv32_zext64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

private theorem bv32_off_add_toNat (off idx : BitVec 32)
    (hsum : off.toNat + idx.toNat ≤ 4002) :
    (off + idx).toNat = off.toNat + idx.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsum (by decide))]

private theorem bv32_xor1_lt_even (x : BitVec 32) {nv : Nat} (hx : x.toNat < 2 * nv) :
    (x ^^^ 1#32).toNat < 2 * nv := by
  have hsh : (x ^^^ 1#32) >>> (1 : Nat) = x >>> (1 : Nat) := by
    ext i hi
    simp [Nat.add_comm]
  have hdiv : ((x ^^^ 1#32) >>> (1 : Nat)).toNat = (x >>> (1 : Nat)).toNat :=
    congrArg BitVec.toNat hsh
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hdiv
  omega

private theorem eq_perm2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m := by framecalc

private theorem eq_perm3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ (B ⋆ D))) m := by framecalc

private theorem eq_perm3_un {A B C D : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (A ⋆ (B ⋆ D))) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := by framecalc

private theorem eq_perm_in {Hd Vl Lm Sc R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ Vl ⋆ Lm ⋆ Sc ⋆ R) m) :
    (Hd ⋆ (Sc ⋆ (Vl ⋆ (Lm ⋆ R)))) m := by framecalc

private theorem eq_perm_main {Hd Sc Vl Lm R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hd ⋆ (Sc ⋆ (Vl ⋆ (Lm ⋆ R)))) m) :
    (Sc ⋆ (Vl ⋆ (Lm ⋆ (Hd ⋆ R)))) m := by framecalc

private theorem eq_perm_out {Sc Vl Lm Hd R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Sc ⋆ (Vl ⋆ (Lm ⋆ (Hd ⋆ R)))) m) :
    (Hd ⋆ Vl ⋆ Lm ⋆ Sc ⋆ R) m := by framecalc

/-! ## Subexpression Slices -/

private c0_subexpr_slice! eqSwap6 from kissat_find_equivalence_gate_dir_body at []
  cut [kHdr at [body 0, body 0, body 0, body 0, body 0, body 0]]
private c0_subexpr eqFromHdr from kissat_find_equivalence_gate_dir_body
  at [body 0, body 0, body 0, body 0, body 0, body 0]
private c0_subexpr_slice! eqLoadHdr from eqFromHdr at []
  cut [kMain at [to_group]]
private c0_subexpr eqMain from eqFromHdr at [to_group]
private c0_subexpr! eqL1Loop from eqMain at [body 0]
private c0_subexpr_slice! eqL1Head from eqL1Loop at []
  cut [kL1In at [to_jnz, jnzT], kL1Out at [to_jnz, jnzF]]
private c0_subexpr eqL1In from eqL1Loop at [to_jnz, jnzT]
private c0_subexpr_slice! eqLoadScr from eqL1In at []
  cut [kW at [to_group]]
private c0_subexpr eqL1Disp from eqL1In at [to_group]
private c0_subexpr_slice! eqL1Val from eqL1Disp at [entry, to_jnz, jnzT, to_group, entry]
  cut [kSt at [to_jnz, jnzT]]
private c0_subexpr eqL1St from eqL1Disp at [entry, to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr eqL1Out from eqL1Loop at [to_jnz, jnzF]
private c0_subexpr eqL2Main from eqL1Out at [to_jnz, jnzF]
private c0_subexpr eqClearMain from eqL2Main at [body 0]
private c0_subexpr eqL2While from eqL2Main at [entry]
private c0_subexpr! eqL2Loop from eqL2While at [body 0]
private c0_subexpr_slice! eqL2Head from eqL2Loop at []
  cut [kL2In at [to_jnz, jnzT], kL2Out at [to_jnz, jnzF]]
private c0_subexpr eqL2In from eqL2Loop at [to_jnz, jnzT]
private c0_subexpr eqL2Disp from eqL2In at [to_group]
private c0_subexpr_slice! eqL2Val from eqL2Disp at [entry, to_jnz, jnzT]
  cut [kLm at [to_jnz, jnzT]]
private c0_subexpr eqL2Lm from eqL2Disp at [entry, to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr! eqL3Loop from eqClearMain at [body 0]
private c0_subexpr_slice! eqL3Head from eqL3Loop at []
  cut [kL3In at [to_jnz, jnzT], kL3Out at [to_jnz, jnzF]]
private c0_subexpr eqL3In from eqL3Loop at [to_jnz, jnzT]
private c0_subexpr eqL3Disp from eqL3In at [to_group]
private c0_subexpr eqL3St from eqL3Disp at [entry, to_jnz, jnzT]

private c0_subexpr eqL4Pre from eqL3Loop at [to_jnz, jnzF]
private c0_subexpr eqL4While from eqL4Pre at [to_jnz, jnzF]
private c0_subexpr! eqL4Loop from eqL4While at [body 0]
private c0_subexpr_slice! eqL4Head from eqL4Loop at []
  cut [kL4In at [to_jnz, jnzT], kL4Out at [to_jnz, jnzF]]
private c0_subexpr eqL4In from eqL4Loop at [to_jnz, jnzT]
private c0_subexpr eqL4Disp from eqL4In at [to_group]
private c0_subexpr eqL4Hit from eqL4Disp at [entry, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr_slice! eqSetMaskBit from eqL4Hit at []
  cut [kNextBit at [to_store, storeSkip]]
private c0_subexpr eqHitTail from eqL4Hit at [to_store 2, storeSkip]

/-! ## Pure 0/2-Atom Building-Block Lemmas (Zero `FullHdr`!) -/

private theorem eqSwap6_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {np nn : BitVec 32} {swap : Bool}
    {kHdr : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [.bool]}
    (hk : wp Γ Q X (kHdr
      (if swap then 2001#32 else 0#32) (if swap then nn else np)
      (if swap then 4066#32 else 4002#32) (if swap then 0#32 else 2001#32)
      (if swap then np else nn) (if swap then 4002#32 else 4066#32)) m) :
    wp Γ Q X (eqSwap6 np nn swap kHdr) m := by
  unfold eqSwap6
  have hstep : ∀ {vt vf : BitVec 32} {k : Tup Val [i32] → Expr Val Cont [.bool]},
      wp Γ Q X (k (if swap then vt else vf, ())) m →
      wp Γ Q X (Expr.group (fun Js => Blocks.cons k Blocks.nil)
        (fun Js => Expr.jnz (Arg.var swap)
          (Expr.jump Js.1 (Arg.var vt, ()))
          (Expr.jump Js.1 (Arg.var vf, ())))) m := by
    intro vt vf k hk
    refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
      (fun x => x = if swap then vt else vf)
      (fun _ _ hx => by subst hx; rw [Blocks.get_here]; exact hk)
      (fun _ _ => by cases swap <;> (sym => fsteps_nogrp; ftactic => rfl))
  refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
    (fun x => x = if swap then 2001#32 else 0#32)
    (fun _ _ hx => by
      subst hx; rw [Blocks.get_here]
      refine hstep ?_
      refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
        (fun x => x = if swap then 4066#32 else 4002#32)
        (fun _ _ hx => by
          subst hx; rw [Blocks.get_here]
          refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
            (fun x => x = if swap then 0#32 else 2001#32)
            (fun _ _ hx => by
              subst hx; rw [Blocks.get_here]
              refine hstep ?_
              refine wp_join_state_pure (ts := [i32]) (fun x => (x, ()))
                (fun x => x = if swap then 4002#32 else 4066#32)
                (fun _ _ hx => by subst hx; rw [Blocks.get_here]; exact hk)
                (fun _ _ => by cases swap <;> (sym => fsteps_nogrp; ftactic => rfl)))
            (fun _ _ => by cases swap <;> (sym => fsteps_nogrp; ftactic => rfl)))
        (fun _ _ => by cases swap <;> (sym => fsteps_nogrp; ftactic => rfl)))
    (fun _ _ => by cases swap <;> (sym => fsteps_nogrp; ftactic => rfl))

private theorem eqLoadHdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {R_hdr : Mem 64 → Prop}
    {kMain : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [.bool]}
    (hm : (Eq (h.At hp) ⋆ R_hdr) m)
    (hk : wp Γ Q X (kMain h.scratch_buf h.lit_mark h.values) m) :
    wp Γ Q X (eqLoadHdr hp kMain) m := by
  unfold eqLoadHdr
  sym =>
    fsteps_nogrp
    · ftactic => exact hk

private theorem eqLoadScr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {off idx : BitVec 32} {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kW : BitVec 32 → Expr Val Cont [.bool]}
    (hsum : off.toNat + idx.toNat ≤ 4002) (hbd : off.toNat + idx.toNat < scr.length)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : wp Γ Q X (kW (scr[off.toNat + idx.toNat]'hbd)) m) :
    wp Γ Q X (eqLoadScr off pScr idx kW) m := by
  have hadd := bv32_off_add_toNat off idx hsum
  have hz : (BitVec.setWidth 64 (off + idx)).toNat = off.toNat + idx.toNat := by
    rw [bv32_zext64_toNat, hadd]
  have hz_bd : (BitVec.setWidth 64 (off + idx)).toNat < scr.length := hz.symm ▸ hbd
  have _ := hz_bd
  unfold eqLoadScr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hget : scr[(off + idx).toNat]'(hadd.symm ▸ hbd) = scr[off.toNat + idx.toNat]'hbd :=
          getElem_congr hadd _ hbd
        try rw [hget]
        try rw [getElem_congr (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hsum (by decide))) _ hbd]
        exact hk

private theorem eqUltHead_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {n idx : BitVec 32} {kIn kOut : Expr Val Cont [.bool]}
    (hIn : idx.toNat < n.toNat → wp Γ Q X kIn m)
    (hOut : n.toNat ≤ idx.toNat → wp Γ Q X kOut m) :
    wp Γ Q X (eqL1Head n idx kIn kOut) m := by
  unfold eqL1Head
  sym =>
    fsteps_nogrp
    · ftactic => exact hIn (by assumption)
    · ftactic => exact hOut (Nat.le_of_not_lt (by assumption))

private theorem eqL1Val_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pVals : BitVec 64} {bin_p ot : BitVec 32} {vals : List (BitVec 8)} {R_v : Mem 64 → Prop}
    {kFail : Cont [i32]} {kSt : Expr Val Cont [.bool]}
    (hot_bd : ot.toNat < vals.length)
    (hm : (array (t := i8) pVals vals ⋆ R_v) m)
    (hOk : wp Γ Q X kSt m)
    (hFail : kFail (bin_p, ()) m) :
    wp Γ Q X (eqL1Val pVals bin_p ot (kFail, ()) kSt) m := by
  have hz : (BitVec.setWidth 64 ot).toNat < vals.length := by
    rw [bv32_zext64_toNat]; exact hot_bd
  have _ := hz
  unfold eqL1Val
  sym =>
    fsteps_nogrp
    · ftactic => exact hOk

private theorem eqL1St_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pLm : BitVec 64} {bin_p ot : BitVec 32} {lm1 : List (BitVec 8)} {R_lm : Mem 64 → Prop}
    {kOk : Cont [i32]}
    (hot_bd : ot.toNat < lm1.length)
    (hm : (array (t := i8) pLm lm1 ⋆ R_lm) m)
    (hOk : ∀ m' : Mem 64, (array (t := i8) pLm (lm1.set ot.toNat 1#8) ⋆ R_lm) m' →
      kOk (bin_p + 1#32, ()) m') :
    wp Γ Q X (eqL1St pLm bin_p ot (kOk, ())) m := by
  have hz : (BitVec.setWidth 64 ot).toNat < lm1.length := by
    rw [bv32_zext64_toNat]; exact hot_bd
  have _ := hz
  unfold eqL1St
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk hpk _ _
        try rw [bv32_zext64_toNat] at hpk
        rw [hpk] at *
        assumption

private theorem eqL2Val_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pVals : BitVec 64} {wn : BitVec 32} {vals : List (BitVec 8)} {R_v : Mem 64 → Prop}
    {kFail : Cont [i32, i32]} {kLm : BitVec 32 → Expr Val Cont [.bool]}
    (hot_bd : (wn &&& 0x7FFFFFFF#32).toNat < vals.length)
    (hm : (array (t := i8) pVals vals ⋆ R_v) m)
    (hOk : wp Γ Q X (kLm (wn &&& 0x7FFFFFFF#32)) m)
    (hFail : kFail (0xFFFFFFFF#32, 0#32, ()) m) :
    wp Γ Q X (eqL2Val pVals wn (kFail, ()) kLm) m := by
  have hz : (BitVec.setWidth 64 (wn &&& 0x7FFFFFFF#32)).toNat < vals.length := by
    rw [bv32_zext64_toNat]; exact hot_bd
  have _ := hz
  unfold eqL2Val
  sym =>
    fsteps_nogrp
    · ftactic => exact hOk

private theorem eqL2Lm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pLm : BitVec 64} {j ot : BitVec 32} {lm1 : List (BitVec 8)} {R_lm : Mem 64 → Prop}
    {kBrk : Cont [i32, i32, i32]} {kCont : Cont [i32, i32]}
    (hotx_bd : (ot ^^^ 1#32).toNat < lm1.length)
    (hm : (array (t := i8) pLm lm1 ⋆ R_lm) m)
    (hBrk : kBrk (ot ^^^ 1#32, j, j, ()) m)
    (hCont : kCont (0xFFFFFFFF#32, 0#32, ()) m) :
    wp Γ Q X (eqL2Lm pLm (kBrk, ()) j (kCont, ()) ot) m := by
  have hz : (BitVec.setWidth 64 (ot ^^^ 1#32)).toNat < lm1.length := by
    rw [bv32_zext64_toNat]; exact hotx_bd
  have _ := hz
  unfold eqL2Lm
  sym =>
    fsteps_nogrp

private theorem eqL3St_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pLm : BitVec 64} {wc : BitVec 32} {lm3 : List (BitVec 8)} {R_lm : Mem 64 → Prop}
    {kOk : Cont []}
    (hot_bd : (wc &&& 0x7FFFFFFF#32).toNat < lm3.length)
    (hm : (array (t := i8) pLm lm3 ⋆ R_lm) m)
    (hOk : ∀ m' : Mem 64,
      (array (t := i8) pLm (lm3.set (wc &&& 0x7FFFFFFF#32).toNat 0#8) ⋆ R_lm) m' →
      kOk () m') :
    wp Γ Q X (eqL3St pLm wc (kOk, ())) m := by
  have hz : (BitVec.setWidth 64 (wc &&& 0x7FFFFFFF#32)).toNat < lm3.length := by
    rw [bv32_zext64_toNat]; exact hot_bd
  have _ := hz
  unfold eqL3St
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk hpk _ hm'
        have hmod : wc.toNat % 2 ^ 31 = (wc &&& 0x7FFFFFFF#32).toNat := by
          rw [BitVec.toNat_and]
          exact (Nat.and_two_pow_sub_one_eq_mod wc.toNat 31).symm
        rw [← hmod]
        try rw [bv32_zext64_toNat] at hpk
        rw [hpk] at hm'
        exact hm'

private theorem eqSetMaskBit_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {base idx : BitVec 32}
    {scr0 scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    {kNextBit : Expr Val Cont [.bool]}
    (hsc16 : 16384 ≤ scr0.length)
    (hfr0 : ScrFrame scr0 scr 4002 4132)
    (hbase : base = 4002#32 ∨ base = 4066#32) (hidx_lt : idx.toNat < 2001)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      wp Γ Q X kNextBit m') :
    wp Γ Q X (eqSetMaskBit base pScr idx kNextBit) m := by
  have hm_idx := m8_mask_idx_lo base idx hbase hidx_lt
  have hoff_lt : (base + (idx >>> (5 : Nat))).toNat < scr.length :=
    hfr0.1.symm ▸ Nat.lt_trans hm_idx.2.2 (Nat.lt_of_lt_of_le (by decide) hsc16)
  have hz_bd : (BitVec.setWidth 64 (base + (idx >>> (5 : Nat)))).toNat < scr.length := by
    rw [bv32_zext64_toNat]; exact hoff_lt
  have _ := hz_bd
  unfold eqSetMaskBit
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i m' scr' hscr' _ hm'
        try rw [bv32_zext64_toNat] at hscr'
        have hlo : 4002 ≤ base.toNat + idx.toNat / 32 := hm_idx.1 ▸ hm_idx.2.1
        have hhi : base.toNat + idx.toNat / 32 < 4132 :=
          Nat.lt_trans (hm_idx.1 ▸ hm_idx.2.2) (by decide : 4130 < 4132)
        try rw [hm_idx.1] at hscr'
        exact hk scr' m' (scrFrame_trans hfr0 (hscr' ▸ scrFrame_set hlo hhi)) hm'

private theorem eqHitTail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {pScr : BitVec 64} {scr0 scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    (hsc16 : 16384 ≤ scr0.length)
    (hfr0 : ScrFrame scr0 scr 4002 4132)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      Q (true, ()) m') :
    wp Γ Q X (eqHitTail pScr) m := by
  have h4131_lt : 4131 < scr.length :=
    hfr0.1.symm ▸ Nat.lt_of_lt_of_le (by decide) hsc16
  have h4130_lt : 4130 < scr.length := Nat.lt_trans (Nat.lt_succ_self _) h4131_lt
  have _ := h4130_lt; have _ := h4131_lt
  unfold eqHitTail
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk1 hpk1 _ _ m2 pk2 hpk2 _ hm2
        have hf1 := scrFrame_trans hfr0 (hpk1 ▸ scrFrame_set (by decide) (by decide))
        have hf2 := scrFrame_trans hf1 (hpk2 ▸ scrFrame_set (by decide) (by decide))
        exact hQ pk2 m2 hf2 hm2

/-! ## Loop Theorems (`L4`, `L3`, `L2`, `L1`) — Zero `FullHdr`! -/

private theorem eqL4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m3 : Mem 64}
    {pScr : BitVec 64} {off0 n0 m0b m1b ml_b mj_b n1 : BitVec 32}
    {scr : List (BitVec 32)} {R_scr : Mem 64 → Prop}
    (hscr : 16384 ≤ scr.length)
    (hoo0 : off0.toNat + n0.toNat ≤ 4002)
    (hn0 : n0.toNat ≤ 2001) (hn1 : n1.toNat ≤ 2001)
    (hm0b : m0b = 4002#32 ∨ m0b = 4066#32) (hm1b : m1b = 4002#32 ∨ m1b = 4066#32)
    (hmj_lt : mj_b.toNat < n1.toNat)
    (hm3 : (array (t := i32) pScr scr ⋆ R_scr) m3)
    (hQ : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      Q (ok, ()) m') :
    wp Γ Q X (eqL4While off0 n0 m0b m1b pScr ml_b mj_b) m3 := by
  unfold eqL4While
  refine wp_while_state (ts := [i32]) (α := BitVec 32)
    (fun im => (im, ())) (fun im => n0.toNat - im.toNat)
    (fun im m4 => m4 = m3 ∧ im.toNat ≤ n0.toNat) ?_ ?_
  · intro L4 hL4; exact hL4 0#32 m3 ⟨rfl, Nat.zero_le _⟩
  · intro L4 im m4 ⟨hm4, him_le⟩ hRec4
    subst m4
    fsplit_wp (eqUltHead_wp
      (kIn := eqL4In off0 m0b m1b pScr ml_b mj_b (L4, ()) im)
      (kOut := Expr.ret (Arg.imm false, ())) ?_ ?_)
    · intro him_lt
      have him_sum : off0.toNat + im.toNat ≤ 4002 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt him_lt) _) hoo0
      have him_sc : off0.toNat + im.toNat < scr.length :=
        Nat.lt_of_le_of_lt him_sum (Nat.lt_of_lt_of_le (by decide) hscr)
      have him1 : (im + 1#32).toNat = im.toNat + 1 :=
        bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt him_lt)
          (Nat.lt_of_le_of_lt hn0 (by decide)))
      refine eqLoadScr_wp (kW := eqL4Disp m0b m1b pScr ml_b mj_b (L4, ()) im)
        him_sum him_sc hm3 ?_
      unfold eqL4Disp
      refine wp_join0 (fun m4' => m4' = m3)
        (fun _ m4' hm4' => by
          subst m4'; rw [Blocks.get_here]
          exact hRec4 (im + 1#32) m3
            (by rw [him1]; exact Nat.sub_lt_sub_left him_lt (Nat.lt_succ_self _))
            ⟨rfl, by rw [him1]; exact Nat.succ_le_of_lt him_lt⟩) ?_
      intro J4 hJ4
      have him_2001 : im.toNat < 2001 := Nat.lt_of_lt_of_le him_lt hn0
      have hmj_2001 : mj_b.toNat < 2001 := Nat.lt_of_lt_of_le hmj_lt hn1
      sym =>
        fstep; fstep; fstep
        · ftactic =>
            sym =>
              fstep; fstep; fstep
              · ftactic =>
                  exact eqSetMaskBit_wp
                    (kNextBit := eqSetMaskBit m1b pScr mj_b (eqHitTail pScr))
                    hscr (scrFrame_refl scr 4002 4132) hm0b him_2001 hm3
                    fun scr1 ms1 hfr1 hms1 =>
                      eqSetMaskBit_wp (kNextBit := eqHitTail pScr)
                        hscr hfr1 hm1b hmj_2001 hms1
                        fun scr2 ms2 hfr2 hms2 =>
                          eqHitTail_wp hscr hfr2 hms2 (hQ true)
              · ftactic => exact hJ4 m3 rfl
        · ftactic => exact hJ4 m3 rfl
    · intro _; exact hQ false scr m3 (scrFrame_refl scr 4002 4132) hm3

private theorem eqClear_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    {pScr pLm : BitVec 64} {off0 n0 m0b m1b ml_b mj_b n1 : BitVec 32} {nv : Nat}
    {lm lm1 : List (BitVec 8)} {scr : List (BitVec 32)} {R_cl : Mem 64 → Prop}
    (hhlm : 2 * nv ≤ lm.length) (hscr : 16384 ≤ scr.length)
    (hoo0 : off0.toNat + n0.toNat ≤ 4002)
    (hn0 : n0.toNat ≤ 2001) (hn1 : n1.toNat ≤ 2001)
    (hm0b : m0b = 4002#32 ∨ m0b = 4066#32) (hm1b : m1b = 4002#32 ∨ m1b = 4066#32)
    (hp_ok : ∀ i < n0.toNat, GateBinEntryOk nv (scr[off0.toNat + i]?.getD 0#32))
    (hlm1 : lm1.length = lm.length)
    (hmark1 : ∀ x < lm.length, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ u < n0.toNat, let wu := scr[off0.toNat + u]?.getD 0#32
        (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat)
    (hm1 : (array (t := i32) pScr scr ⋆ (array (t := i8) pLm lm1 ⋆ R_cl)) m0)
    (hmb_ok : ml_b = 0xFFFFFFFF#32 ∨ mj_b.toNat < n1.toNat)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆ (array (t := i8) pLm lm' ⋆ R_cl)) m' →
      Q (ok, ()) m') :
    wp Γ Q X (eqClearMain off0 n0 m0b m1b pScr pLm ml_b mj_b) m0 := by
  unfold eqClearMain
  refine wp_while_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
    (fun st => (st.1, ())) (fun st => n0.toNat - st.1.toNat)
    (fun st m3 =>
      st.2.length = lm.length ∧ st.1.toNat ≤ n0.toNat ∧
      (∀ x < lm.length, st.2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u, st.1.toNat ≤ u ∧ u < n0.toNat ∧
          let wu := scr[off0.toNat + u]?.getD 0#32
          (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
      (array (t := i32) pScr scr ⋆ (array (t := i8) pLm st.2 ⋆ R_cl)) m3)
    ?_ ?_
  · intro L3 hL3
    refine hL3 (0#32, lm1) m0 ⟨hlm1, Nat.zero_le _, ?_, hm1⟩
    intro x hx hnz; obtain ⟨u, hu, hwu⟩ := hmark1 x hx hnz; exact ⟨u, Nat.zero_le _, hu, hwu⟩
  · intro L3 st m3 ⟨hlm3, hic_le, hrem3, hm3⟩ hRec3
    let ic := st.1; let lm3 := st.2
    fsplit_wp (eqUltHead_wp
      (kIn := eqL3In off0 pScr pLm (L3, ()) ic)
      (kOut := eqL4Pre off0 n0 m0b m1b pScr ml_b mj_b) ?_ ?_)
    · intro hic_lt
      have hic_sum : off0.toNat + ic.toNat ≤ 4002 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hic_lt) _) hoo0
      have hic_sc : off0.toNat + ic.toNat < scr.length :=
        Nat.lt_of_le_of_lt hic_sum (Nat.lt_of_lt_of_le (by decide) hscr)
      have hic1 : (ic + 1#32).toNat = ic.toNat + 1 :=
        bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hic_lt)
          (Nat.lt_of_le_of_lt hn0 (by decide)))
      refine eqLoadScr_wp (kW := eqL3Disp pLm (L3, ()) ic) hic_sum hic_sc hm3 ?_
      let wc := scr[off0.toNat + ic.toNat]'hic_sc
      have hwc_get : scr[off0.toNat + ic.toNat]?.getD 0#32 = wc :=
        getElem?_getD_eq scr hic_sc 0#32
      unfold eqL3Disp
      refine wp_join0 (fun m3' => ∃ lm3' : List (BitVec 8),
        lm3'.length = lm.length ∧
        (∀ x < lm.length, lm3'[x]?.getD 0#8 ≠ 0#8 →
          ∃ u, ic.toNat + 1 ≤ u ∧ u < n0.toNat ∧
            let wu := scr[off0.toNat + u]?.getD 0#32
            (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
        (array (t := i32) pScr scr ⋆ (array (t := i8) pLm lm3' ⋆ R_cl)) m3')
        (fun _ m3' ⟨lm3', hlm3', hrem3', hm3'⟩ => by
          rw [Blocks.get_here]
          exact hRec3 (ic + 1#32, lm3') m3'
            (by dsimp only; rw [hic1]; exact Nat.sub_lt_sub_left hic_lt (Nat.lt_succ_self _))
            ⟨hlm3', by rw [hic1]; exact Nat.succ_le_of_lt hic_lt,
              fun x hx hnz => by rw [hic1]; exact hrem3' x hx hnz, hm3'⟩) ?_
      intro J3 hJ3
      sym =>
        fstep; fstep; fstep
        · ftactic =>
            have hwc_bin : (wc &&& 0x80000000#32) ≠ 0#32 := by assumption
            have hot_lt : (wc &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
              have h1 := hp_ok ic.toNat hic_lt; rw [hwc_get] at h1; exact h1 hwc_bin
            have hhot : (wc &&& 0x7FFFFFFF#32).toNat < lm3.length :=
              hlm3.symm ▸ Nat.lt_of_lt_of_le hot_lt hhlm
            exact eqL3St_wp hhot (eq_perm2 hm3) fun m3' hm3' =>
              hJ3 m3' ⟨lm3.set (wc &&& 0x7FFFFFFF#32).toNat 0#8,
                List.length_set.trans hlm3,
                fun x hx hnz =>
                  lm_clear_step hhot
                    (P := fun x => ∃ u, ic.toNat + 1 ≤ u ∧ u < n0.toNat ∧
                      let wu := scr[off0.toNat + u]?.getD 0#32
                      (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat)
                    (fun y hy hnzy => by
                      obtain ⟨u, hu1, hu2, hwu, hye⟩ := hrem3 y (hlm3 ▸ hy) hnzy
                      rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
                      · exact Or.inl (hye.trans (congrArg (fun z => (z &&& 0x7FFFFFFF#32).toNat)
                          hwc_get))
                      · exact Or.inr ⟨u, hgt, hu2, hwu, hye⟩)
                    x ((List.length_set.trans hlm3).symm ▸ hx) hnz,
                eq_perm2 hm3'⟩
        · ftactic =>
            have hwc_c0 : (wc &&& 0x80000000#32) = 0#32 := by assumption
            refine hJ3 m3 ⟨lm3, hlm3, fun y hy hnz => ?_, hm3⟩
            obtain ⟨u, hu1, hu2, hwu, hyeq⟩ := hrem3 y hy hnz
            rcases Nat.eq_or_lt_of_le hu1 with rfl | hgt
            · rw [hwc_get] at hwu; exact absurd hwc_c0 hwu
            · exact ⟨u, hgt, hu2, hwu, hyeq⟩
    · intro hic_ge
      have hclr3 : LitMarkClear lm3 := fun x hx => Classical.byContradiction fun hnz => by
        obtain ⟨u, hu1, hu2, _⟩ := hrem3 x (hlm3 ▸ hx) hnz
        exact Nat.not_lt_of_ge (Nat.le_trans hic_ge hu1) hu2
      unfold eqL4Pre
      sym =>
        fstep; fstep
        · ftactic => exact hQ false lm3 scr m3 hlm3 hclr3 (scrFrame_refl scr 4002 4132) hm3
        · ftactic =>
            have hmj_lt : mj_b.toNat < n1.toNat := hmb_ok.resolve_left (by assumption)
            exact eqL4_wp hscr hoo0 hn0 hn1 hm0b hm1b hmj_lt hm3
              fun ok scr' m' hfr' hm' => hQ ok lm3 scr' m' hlm3 hclr3 hfr' hm'

private theorem eqL2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m1 : Mem 64}
    {pScr pVals pLm : BitVec 64} {off1 n1 : BitVec 32} {nv : Nat}
    {vals lm1 : List (BitVec 8)} {scr : List (BitVec 32)} {R_l2 : Mem 64 → Prop}
    {kB2 : Cont [i32, i32, i32]}
    (hvals : 2 * nv ≤ vals.length) (hlm1_nv : 2 * nv ≤ lm1.length)
    (hscr : 16384 ≤ scr.length)
    (hoo1 : off1.toNat + n1.toNat ≤ 4002) (hn1 : n1.toNat ≤ 2001)
    (hn1_ok : ∀ j < n1.toNat, GateBinEntryOk nv (scr[off1.toNat + j]?.getD 0#32))
    (hm1 : (array (t := i32) pScr scr ⋆
      (array (t := i8) pVals vals ⋆ (array (t := i8) pLm lm1 ⋆ R_l2))) m1)
    (hB2 : ∀ (ml_b mj_b jb : BitVec 32),
      ml_b = 0xFFFFFFFF#32 ∨ mj_b.toNat < n1.toNat →
      kB2 (ml_b, mj_b, jb, ()) m1) :
    wp Γ Q X (eqL2While off1 n1 pScr pLm pVals (kB2, ())) m1 := by
  unfold eqL2While
  refine wp_while_state (ts := [i32]) (α := BitVec 32)
    (fun j => (j, ())) (fun j => n1.toNat - j.toNat)
    (fun j m2 => m2 = m1 ∧ j.toNat ≤ n1.toNat) ?_ ?_
  · intro L2 hL2; exact hL2 0#32 m1 ⟨rfl, Nat.zero_le _⟩
  · intro L2 j m2 ⟨hm2, hj_le⟩ hRec2
    subst m2
    fsplit_wp (eqUltHead_wp
      (kIn := eqL2In off1 pScr pLm pVals (kB2, ()) (L2, ()) j)
      (kOut := Expr.jump kB2 (Arg.imm 4294967295, Arg.imm 0, Arg.var j, ())) ?_ ?_)
    · intro hj_lt
      have hj_sum : off1.toNat + j.toNat ≤ 4002 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj_lt) _) hoo1
      have hj_sc : off1.toNat + j.toNat < scr.length :=
        Nat.lt_of_le_of_lt hj_sum (Nat.lt_of_lt_of_le (by decide) hscr)
      have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
        bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj_lt)
          (Nat.lt_of_le_of_lt hn1 (by decide)))
      refine eqLoadScr_wp (kW := eqL2Disp pLm pVals (kB2, ()) (L2, ()) j)
        hj_sum hj_sc hm1 ?_
      let wn := scr[off1.toNat + j.toNat]'hj_sc
      have hwn_get : scr[off1.toNat + j.toNat]?.getD 0#32 = wn :=
        getElem?_getD_eq scr hj_sc 0#32
      unfold eqL2Disp
      refine wp_join_group (ts := [i32, i32]) (fun _ m2' => m2' = m1)
        (fun _ _ m2' hm2' => by
          subst m2'; rw [Blocks.get_here]
          exact hRec2 (j + 1#32) m1
            (by rw [hj1]; exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self _))
            ⟨rfl, by rw [hj1]; exact Nat.succ_le_of_lt hj_lt⟩) ?_
      intro J2 hJ2
      sym =>
        fstep; fstep; fstep
        · ftactic =>
            have hwn_bin : (wn &&& 0x80000000#32) ≠ 0#32 := by assumption
            have hot_lt : (wn &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
              have h1 := hn1_ok j.toNat hj_lt; rw [hwn_get] at h1; exact h1 hwn_bin
            have hot_vals : (wn &&& 0x7FFFFFFF#32).toNat < vals.length :=
              Nat.lt_of_lt_of_le hot_lt hvals
            have hotx_lm : ((wn &&& 0x7FFFFFFF#32) ^^^ 1#32).toNat < lm1.length :=
              Nat.lt_of_lt_of_le (bv32_xor1_lt_even (wn &&& 0x7FFFFFFF#32) hot_lt) hlm1_nv
            exact eqL2Val_wp (kLm := eqL2Lm pLm (kB2, ()) j (J2, ()))
              hot_vals (eq_perm2 hm1)
              (eqL2Lm_wp hotx_lm (eq_perm3 hm1)
                (hB2 _ j j (Or.inr hj_lt)) (hJ2 (0xFFFFFFFF#32, 0#32, ()) m1 rfl))
              (hJ2 (0xFFFFFFFF#32, 0#32, ()) m1 rfl)
        · ftactic => exact hJ2 (0xFFFFFFFF#32, 0#32, ()) m1 rfl
    · intro _; exact hB2 0xFFFFFFFF#32 0#32 j (Or.inl rfl)

private abbrev EqL1St : Type := BitVec 32 × BitVec 32 × List (BitVec 8)

private theorem eqMain_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {m0 : Mem 64}
    {pScr pLm pVals : BitVec 64} {off0 n0 m0b off1 n1 m1b : BitVec 32} {nv : Nat}
    {vals lm : List (BitVec 8)} {scr : List (BitVec 32)} {R_sub : Mem 64 → Prop}
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm.length) (hlm_clr : LitMarkClear lm)
    (hscr : 16384 ≤ scr.length)
    (hoff0 : off0 = 0#32 ∨ off0 = 2001#32) (hoff1 : off1 = 0#32 ∨ off1 = 2001#32)
    (hm0b : m0b = 4002#32 ∨ m0b = 4066#32) (hm1b : m1b = 4002#32 ∨ m1b = 4066#32)
    (hn0 : n0.toNat ≤ 2001) (hn1 : n1.toNat ≤ 2001)
    (hp0 : ∀ i < n0.toNat, GateBinEntryOk nv (scr[off0.toNat + i]?.getD 0#32))
    (hn1_ok : ∀ j < n1.toNat, GateBinEntryOk nv (scr[off1.toNat + j]?.getD 0#32))
    (hm0 : (array (t := i32) pScr scr ⋆
      (array (t := i8) pVals vals ⋆ (array (t := i8) pLm lm ⋆ R_sub))) m0)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 4002 4132 →
      (array (t := i32) pScr scr' ⋆
        (array (t := i8) pVals vals ⋆ (array (t := i8) pLm lm' ⋆ R_sub))) m' →
      Q (ok, ()) m') :
    wp Γ Q X (eqMain off0 n0 m0b off1 n1 m1b pScr pLm pVals) m0 := by
  have hoo0 : off0.toNat + n0.toNat ≤ 4002 := by
    rcases hoff0 with rfl | rfl
    · show 0 + n0.toNat ≤ 4002; rw [Nat.zero_add]; exact Nat.le_trans hn0 (by decide : 2001 ≤ 4002)
    · exact Nat.add_le_add_left hn0 2001
  have hoo1 : off1.toNat + n1.toNat ≤ 4002 := by
    rcases hoff1 with rfl | rfl
    · show 0 + n1.toNat ≤ 4002; rw [Nat.zero_add]; exact Nat.le_trans hn1 (by decide : 2001 ≤ 4002)
    · exact Nat.add_le_add_left hn1 2001
  unfold eqMain
  refine wp_while_state (ts := [i32, i32]) (α := EqL1St)
    (fun st => (st.1, st.2.1, ())) (fun st => n0.toNat - st.2.1.toNat)
    (fun st m1 =>
      st.2.2.length = lm.length ∧ st.2.1.toNat ≤ n0.toNat ∧
      st.1.toNat ≤ st.2.1.toNat ∧ (st.1 = 0#32 → LitMarkClear st.2.2) ∧
      (∀ x < lm.length, st.2.2[x]?.getD 0#8 ≠ 0#8 →
        ∃ u < st.2.1.toNat, let wu := scr[off0.toNat + u]?.getD 0#32
          (wu &&& 0x80000000#32) ≠ 0#32 ∧ x = (wu &&& 0x7FFFFFFF#32).toNat) ∧
      (array (t := i32) pScr scr ⋆
        (array (t := i8) pVals vals ⋆ (array (t := i8) pLm st.2.2 ⋆ R_sub))) m1)
    ?_ ?_
  · intro L1 hL1
    exact hL1 (0#32, 0#32, lm) m0
      ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => hlm_clr,
        fun x hx hnz => absurd (hlm_clr x hx) hnz, hm0⟩
  · intro L1 st m1 ⟨hlm1, hi_le, hbp_le, hbp0, hmark1, hm1⟩ hRec1
    let bin_p := st.1; let i := st.2.1; let lm1 := st.2.2
    fsplit_wp (eqUltHead_wp
      (kIn := eqL1In off0 pScr pLm pVals (L1, ()) bin_p i)
      (kOut := eqL1Out off0 n0 m0b off1 n1 m1b pScr pLm pVals bin_p) ?_ ?_)
    · intro hi_lt
      have hi_sum : off0.toNat + i.toNat ≤ 4002 :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hi_lt) _) hoo0
      have hi_sc : off0.toNat + i.toNat < scr.length :=
        Nat.lt_of_le_of_lt hi_sum (Nat.lt_of_lt_of_le (by decide) hscr)
      have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
        bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt)
          (Nat.lt_of_le_of_lt hn0 (by decide)))
      refine eqLoadScr_wp (kW := eqL1Disp pLm pVals (L1, ()) bin_p i)
        hi_sum hi_sc hm1 ?_
      let wp0 := scr[off0.toNat + i.toNat]'hi_sc
      have hwp_get : scr[off0.toNat + i.toNat]?.getD 0#32 = wp0 :=
        getElem?_getD_eq scr hi_sc 0#32
      let J1Inv : (BitVec 32 × List (BitVec 8)) → Mem 64 → Prop := fun p mj =>
        p.2.length = lm.length ∧ p.1.toNat ≤ i.toNat + 1 ∧
        (p.1 = 0#32 → LitMarkClear p.2) ∧
        (∀ y < lm.length, p.2[y]?.getD 0#8 ≠ 0#8 →
          ∃ u < i.toNat + 1, let wu := scr[off0.toNat + u]?.getD 0#32
            (wu &&& 0x80000000#32) ≠ 0#32 ∧ y = (wu &&& 0x7FFFFFFF#32).toNat) ∧
        (array (t := i32) pScr scr ⋆
          (array (t := i8) pVals vals ⋆ (array (t := i8) pLm p.2 ⋆ R_sub))) mj
      have hskip : J1Inv (bin_p, lm1) m1 :=
        ⟨hlm1, Nat.le_trans hbp_le (Nat.le_succ _), hbp0,
          fun y hy hnz =>
            let ⟨u, hu, hw⟩ := hmark1 y hy hnz
            ⟨u, Nat.lt_trans hu (Nat.lt_succ_self _), hw⟩,
          hm1⟩
      unfold eqL1Disp
      refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
        (fun p => (p.1, ())) J1Inv
        (fun _ p mj ⟨hlm1', hbp_le', hbp0', hmk1', hmj⟩ => by
          rw [Blocks.get_here]
          exact hRec1 (p.1, i + 1#32, p.2) mj
            (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
            ⟨hlm1', by rw [hi1]; exact Nat.succ_le_of_lt hi_lt,
              by dsimp only; rw [hi1]; exact hbp_le', hbp0',
              fun y hy hnz => by dsimp only; rw [hi1]; exact hmk1' y hy hnz, hmj⟩) ?_
      intro J1 hJ1
      sym =>
        fstep; fstep; fstep
        · ftactic =>
            have hwp_bin : (wp0 &&& 0x80000000#32) ≠ 0#32 := by assumption
            have hot_lt : (wp0 &&& 0x7FFFFFFF#32).toNat < 2 * nv := by
              have h1 := hp0 i.toNat hi_lt; rw [hwp_get] at h1; exact h1 hwp_bin
            let ot := wp0 &&& 0x7FFFFFFF#32
            have hot_vals : ot.toNat < vals.length := Nat.lt_of_lt_of_le hot_lt hvals
            have hot_lm1 : ot.toNat < lm1.length :=
              hlm1.symm ▸ Nat.lt_of_lt_of_le hot_lt hlm
            have hbp1 : (bin_p + 1#32).toNat = bin_p.toNat + 1 :=
              bv32_add1_toNat (Nat.lt_of_le_of_lt
                (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hbp_le hi_lt))
                (Nat.lt_of_le_of_lt hn0 (by decide)))
            refine wp_join_state (ts := [i32]) (α := BitVec 32 × List (BitVec 8))
              (fun p => (p.1, ())) J1Inv
              (fun _ p mj hp => by rw [Blocks.get_here]; exact hJ1 p mj hp) ?_
            intro J_in hJ_in
            exact eqL1Val_wp (kSt := eqL1St pLm bin_p ot (J_in, ()))
              hot_vals (eq_perm2 hm1)
              (eqL1St_wp hot_lm1 (eq_perm3 hm1) fun mj hmj =>
                hJ_in (bin_p + 1#32, lm1.set ot.toNat 1#8) mj
                  ⟨List.length_set.trans hlm1,
                    by dsimp only; rw [hbp1]; exact Nat.succ_le_succ hbp_le,
                    fun h0 => absurd (congrArg BitVec.toNat h0)
                      (by rw [hbp1]; exact Nat.succ_ne_zero _),
                    fun y hy hnz =>
                      lm_set_at (lm := lm1) (v := 1#8) (l := ot.toNat)
                        (P := fun y => ∃ u < i.toNat + 1,
                          let wu := scr[off0.toNat + u]?.getD 0#32
                          (wu &&& 0x80000000#32) ≠ 0#32 ∧ y = (wu &&& 0x7FFFFFFF#32).toNat)
                        (fun z hz hnzz =>
                          let ⟨u, hu, hw⟩ := hmark1 z (hlm1 ▸ hz) hnzz
                          ⟨u, Nat.lt_trans hu (Nat.lt_succ_self _), hw⟩)
                        ⟨i.toNat, Nat.lt_succ_self _, hwp_get ▸ hwp_bin,
                          by dsimp only [ot]; rw [hwp_get]⟩
                        y ((List.length_set.trans hlm1).symm ▸ hy) hnz,
                    eq_perm3_un hmj⟩)
              (hJ_in (bin_p, lm1) m1 hskip)
        · ftactic => exact hJ1 (bin_p, lm1) m1 hskip
    · intro hi_ge
      have hi_eq : i.toNat = n0.toNat := Nat.le_antisymm hi_le hi_ge
      unfold eqL1Out
      sym =>
        fstep; fstep
        · ftactic =>
            exact hQ false lm1 scr m1 hlm1 (hbp0 (by assumption))
              (scrFrame_refl scr 4002 4132) hm1
        · ftactic =>
            refine wp_join_state (ts := [i32, i32, i32])
              (α := BitVec 32 × BitVec 32 × BitVec 32)
              (fun b => (b.1, b.2.1, b.2.2, ()))
              (fun b mb => mb = m1 ∧ (b.1 = 0xFFFFFFFF#32 ∨ b.2.1.toNat < n1.toNat)) ?_ ?_
            · intro _ b mb ⟨hmb, hmb_ok⟩
              subst hmb; rw [Blocks.get_here]
              exact eqClear_wp hlm hscr hoo0 hn0 hn1 hm0b hm1b hp0 hlm1
                (fun x hx hnz => hi_eq ▸ hmark1 x hx hnz)
                (eq_perm2 (eq_perm3 hm1)) hmb_ok
                fun ok lm' scr' m' h1 h2 h3 hm' =>
                  hQ ok lm' scr' m' h1 h2 h3 (eq_perm3_un (eq_perm2 hm'))
            · intro B2 hB2
              exact eqL2_wp hvals (hlm1.symm ▸ hlm) hscr hoo1 hn1 hn1_ok hm1
                fun ml_b mj_b jb hok => hB2 (ml_b, mj_b, jb) m1 ⟨rfl, hok⟩

/-- Canonical FrameCalc WP proof for `kissat_find_equivalence_gate_dir`. -/
public theorem kissat_find_equivalence_gate_dir_wp (Γ : Env) :
    ∀ a m Q X, findEquivalenceGateDirSpec a m Q X →
      Func.wp Γ kissat_find_equivalence_gate_dir_body a m Q X := by
  rintro ⟨hp, np, nn, swap, ⟨⟩⟩ m0 Q X
    ⟨h, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp, hnn, hp_ok, hn_ok, hm0, hQ⟩
  dsimp only [gatesM8] at hp_ok hn_ok
  have hm_in := eq_perm_in hm0
  let off0 : BitVec 32 := if swap then 2001#32 else 0#32
  let n0 : BitVec 32 := if swap then nn else np
  let m0b : BitVec 32 := if swap then 4066#32 else 4002#32
  let off1 : BitVec 32 := if swap then 0#32 else 2001#32
  let n1 : BitVec 32 := if swap then np else nn
  let m1b : BitVec 32 := if swap then 4002#32 else 4066#32
  have hoff0 : off0 = 0#32 ∨ off0 = 2001#32 := by
    cases swap; exact Or.inl rfl; exact Or.inr rfl
  have hoff1 : off1 = 0#32 ∨ off1 = 2001#32 := by
    cases swap; exact Or.inr rfl; exact Or.inl rfl
  have hm0b : m0b = 4002#32 ∨ m0b = 4066#32 := by
    cases swap; exact Or.inl rfl; exact Or.inr rfl
  have hm1b : m1b = 4002#32 ∨ m1b = 4066#32 := by
    cases swap; exact Or.inr rfl; exact Or.inl rfl
  have hn0 : n0.toNat ≤ 2001 := by cases swap; exact hnp; exact hnn
  have hn1 : n1.toNat ≤ 2001 := by cases swap; exact hnn; exact hnp
  have hp0 : ∀ i < n0.toNat, GateBinEntryOk nv (scr[off0.toNat + i]?.getD 0#32) := by
    intro k hk; cases swap
    · change GateBinEntryOk nv (scr[0 + k]?.getD 0#32); rw [Nat.zero_add]; exact hp_ok k hk
    · exact hn_ok k hk
  have hn1_ok : ∀ j < n1.toNat, GateBinEntryOk nv (scr[off1.toNat + j]?.getD 0#32) := by
    intro k hk; cases swap
    · exact hn_ok k hk
    · change GateBinEntryOk nv (scr[0 + k]?.getD 0#32); rw [Nat.zero_add]; exact hp_ok k hk
  refine wp_congr_expr (eqSwap6_eq hp np nn swap) ?_
  refine eqSwap6_wp (kHdr := eqFromHdr hp) ?_
  exact eqLoadHdr_wp (kMain := eqMain off0 n0 m0b off1 n1 m1b) hm_in
    (eqMain_wp hvals hlm hlm_clr hscr hoff0 hoff1 hm0b hm1b hn0 hn1 hp0 hn1_ok
      (eq_perm_main hm_in)
      fun ok lm' scr' m' h1 h2 h3 hm' => hQ ok lm' scr' m' h1 h2 h3 (eq_perm_out hm'))

end LeanQbe.T.Examples.Kissat.Proofs.Gates
