/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_shrink_and_shuffle
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkCompact
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcShrinkShuffle
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_shrink_and_shuffle`
(`Proofs.Definition.kissat_def_kitten_shrink_and_shuffle`)

Composes the reset loops (`shrink_vi_loop_wp`, `shrink_pi_loop_wp`) and the four shrink/shuffle
phase lemmas (`shrink_compact_wp`, `shrink_qshuffle_wp`, `shrink_wshuffle_wp`, `shrink_tail_wp`)
over `FidK6BufOk`, `ShrinkInv`, and `DefK6Inv`/`DefK6OrigSubset` to certify
`Spec.Definition.defKittenShrinkAndShuffleSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private theorem shrink_bufOk_set_hdr {scr : List (BitVec 32)} {mv v : BitVec 32} {idx : Nat}
    (hok : FidK6BufOk scr) (hmv : scr[fkhMaxV]? = some mv)
    (hidx : 4195 ≤ idx ∧ idx ≤ 4203) :
    let scr' := scr.set idx v
    FidK6BufOk scr' ∧ scr'[fkhMaxV]? = some mv ∧ scr'[fkhAcap]? = scr[fkhAcap]? ∧
      scr'[fkhNc]? = scr[fkhNc]? ∧ scr'[fkhOrigNc]? = scr[fkhOrigNc]? := by
  intro scr'
  have hfit := fidK6BufOk_fit hok
  have hnc_le := fidK6BufOk_nc_le hok
  rw [hmv, Option.getD_some] at hfit hnc_le
  have hmv' : fkhMaxV = 4214 := rfl
  have hnc' : fkhNc = 4193 := rfl
  have honc' : fkhOrigNc = 4194 := rfl
  have hal' : fkhAlen = 4206 := rfl
  have hac' : fkhAcap = 4207 := rfl
  refine ⟨fidK6BufOk_of_pres hok List.length_set
    (List.getElem?_set_ne (by omega)) (List.getElem?_set_ne (by omega))
    (List.getElem?_set_ne (by omega)) (List.getElem?_set_ne (by omega)) fun cid hcid => ?_,
    by rw [List.getElem?_set_ne (by omega)]; exact hmv,
    List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)⟩
  have hcid4 : cid < 4 * mv.toNat := by omega
  rw [hmv, Option.getD_some]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_set_ne (by omega)]

private theorem mem_arr_eq {h : FullHdr} {hp buf : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {scr₁ scr₂ : List (BitVec 32)}
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) buf scr₁ ⋆ R)) m)
    (hs : scr₁ = scr₂) :
    (Eq (h.At hp) ⋆ array (t := i32) buf scr₂ ⋆ R) m := by
  subst hs; simpa only [sep_assoc] using hm

private theorem shrink_getElem_eq {scr : List (BitVec 32)} {i j : Nat}
    (hij : i = j) (hj : j < scr.length) :
    scr[i]'(hij ▸ hj) = scr[j]?.getD 0#32 := by
  subst hij
  rw [List.getElem?_eq_getElem hj, Option.getD_some]

private theorem shrink_off_const (mv : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) :
    (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
  have h0 := shrink_off_add mv 0#32 hmv hk (by decide)
  simpa only [BitVec.add_zero, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] using h0

private noncomputable abbrev shrinkViLoopExpr (buf : BitVec 64) (mv nv : BitVec 32)
    (K_after : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (fun Js =>
    Blocks.cons (fun p : Tup Val [i32] =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var nv, ()))
        fun p_1 =>
      Expr.jnz (Arg.var p_1.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var p.fst, ())) fun p_2 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_2.fst, ())) fun p_3 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_4 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.var p_4.fst, ())) fun p_5 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p_5.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.imm 4224, Arg.var mv, ())) fun p_6 =>
          Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p_6.fst, Arg.var p.fst, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_7.fst, ())) fun p_8 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.var p_9.fst, ())) fun p_10 =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_10.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ()))))
        K_after) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem shrink_vi_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr_h : List (BitVec 32)} {mv nv acap : BitVec 32}
    {K_after : Expr Val Cont [.bool]} {m_h : Mem 64}
    (_hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hok0 : FidK6BufOk scr_h) (hmv0 : scr_h[fkhMaxV]? = some mv)
    (hac0 : scr_h[fkhAcap]? = some acap) (hnc0 : scr_h[fkhNc]? = scr0[fkhNc]?)
    (hs0 : ShrinkInv scr0 scr_h mv acap)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_h ⋆ R) m_h)
    (hK : ∀ scr1 m1, FidK6BufOk scr1 → scr1[fkhMaxV]? = some mv →
      scr1[fkhAcap]? = some acap → scr1[fkhNc]? = scr0[fkhNc]? →
      ShrinkInv scr0 scr1 mv acap →
      (∀ idx, (idx < 4224 ∨ 4224 + 2 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) →
      (∀ v < nv.toNat, scr1[4224 + v]?.getD 0#32 = 0#32 ∧
        scr1[4224 + mv.toNat + v]?.getD 0#32 = 0xFFFFFFFF#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1 →
      wp Γ Q X K_after m1) :
    wp Γ Q X (shrinkViLoopExpr h.scratch_buf mv nv K_after) m_h := by
  refine wp_while_state (fun vi : BitVec 32 => (vi, ())) (fun vi => nv.toNat - vi.toNat)
    (fun vi m1 => ∃ scr1 : List (BitVec 32), vi.toNat ≤ nv.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhNc]? = scr0[fkhNc]? ∧ ShrinkInv scr0 scr1 mv acap ∧
      (∀ idx, (idx < 4224 ∨ 4224 + 2 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) ∧
      (∀ v < vi.toNat, scr1[4224 + v]?.getD 0#32 = 0#32 ∧
        scr1[4224 + mv.toNat + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_h ⟨scr_h, Nat.zero_le _, hok0, hmv0, hac0, hnc0,
      hs0, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)) ?_
  rintro _ vi m1 ⟨scr1, hvi_le, hok1, hmv1, hac1, hnc1, hs1, hpres1, hlr1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine scr_jnz_ult (fun hvi_lt => ?_)
    (fun hvi_ge => hK scr1 m1 hok1 hmv1 hac1 hnc1 hs1 hpres1
      (fun v hv => hlr1 v (by omega)) hm1)
  have hvi1 : (vi + 1#32).toNat = vi.toNat + 1 := scr_bv32_add1 (by omega)
  have hi_lv : 4224 + vi.toNat < scr1.length := by omega
  have hi_rs : 4224 + mv.toNat + vi.toNat < scr1.length := by omega
  refine scr_imm_off_store_imm_wp (scr_off0_add (by omega)) hi_lv hm1 fun _ hm2 => ?_
  refine head_wp_add (va := 4224#32) (vb := mv) rfl rfl ?_; dsimp only
  refine scr_off_store_imm_wp (scr_off1_add hmv_hi (by omega)) (scr_len_set_lt hi_rs) hm2
    fun m3 hm3 => ?_
  refine head_wp_add (va := vi) (vb := 1#32) rfl rfl ?_; dsimp only
  have hba := shrink_bufOk_set_outside (idx := 4224 + vi.toNat) (v := (0 : BitVec 32))
    hok1 hmv1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hbb := shrink_bufOk_set_outside (idx := 4224 + mv.toNat + vi.toNat)
    (v := (4294967295 : BitVec 32)) hba.1 hba.2.1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hsa := shrinkInv_k_ge (idx := 4224 + vi.toNat) (v := (0 : BitVec 32)) hs1 hi_lv (by omega)
  have hsb := shrinkInv_k_ge (idx := 4224 + mv.toNat + vi.toNat)
    (v := (4294967295 : BitVec 32)) hsa (scr_len_set_lt hi_rs) (by omega)
  exact head_wp_jump rfl rfl (ih (vi + 1#32) m3 (by rw [hvi1]; omega)
    ⟨_, by rw [hvi1]; omega, hbb.1, hbb.2.1, by rw [hbb.2.2.1, hba.2.2.1, hac1],
      by rw [hbb.2.2.2.1, hba.2.2.2.1, hnc1], hsb,
      fun idx hor => by
        rw [List.getElem?_set_ne (by rcases hor with h | h <;> omega),
          List.getElem?_set_ne (by rcases hor with h | h <;> omega), hpres1 idx hor],
      fun v hv => by
        rw [hvi1] at hv
        by_cases hve : v = vi.toNat
        · subst hve
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hi_lv,
            List.getElem?_set_self (scr_len_set_lt hi_rs), Option.getD_some]
          exact ⟨rfl, rfl⟩
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hlr1 v (by omega), hm3⟩)

private noncomputable abbrev shrinkPiLoopExpr (buf : BitVec 64) (nv o_vl o_wh o_wt : BitVec 32)
    (K_after : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.group (fun Js =>
    Blocks.cons (fun p : Tup Val [i32] =>
      Expr.let_ (Op.mk (OpCode.shl i32) (Arg.var nv, Arg.imm 1, ())) fun p_1 =>
      Expr.let_ (Op.mk (OpCode.cmp .ult i32 .bool rfl) (Arg.var p.fst, Arg.var p_1.fst, ()))
        fun p_2 =>
      Expr.jnz (Arg.var p_2.fst)
        (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_vl, Arg.var p.fst, ())) fun p_3 =>
        Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_3.fst, ())) fun p_4 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 4, ())) fun p_5 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.var p_5.fst, ())) fun p_6 =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var p_6.fst)
          (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_wh, Arg.var p.fst, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_7.fst, ())) fun p_8 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.var p_9.fst, ())) fun p_10 =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_10.fst)
            (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var o_wt, Arg.var p.fst, ())) fun p_11 =>
            Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var p_11.fst, ())) fun p_12 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_12.fst, Arg.imm 4, ())) fun p_13 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var buf, Arg.var p_13.fst, ())) fun p_14 =>
            Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p_14.fst)
              (Expr.let_ (Op.mk (OpCode.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())))))
        K_after) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem shrink_pi_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr_h : List (BitVec 32)} {mv nv acap o_vl o_wh o_wt : BitVec 32}
    {K_after : Expr Val Cont [.bool]} {m_h : Mem 64}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (ho_vl : o_vl.toNat = 4224 + 9 * mv.toNat)
    (ho_wh : o_wh.toNat = 4224 + 11 * mv.toNat)
    (ho_wt : o_wt.toNat = 4224 + 45 * mv.toNat)
    (hok0 : FidK6BufOk scr_h) (hmv0 : scr_h[fkhMaxV]? = some mv)
    (hac0 : scr_h[fkhAcap]? = some acap) (hnc0 : scr_h[fkhNc]? = scr0[fkhNc]?)
    (hs0 : ShrinkInv scr0 scr_h mv acap)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_h ⋆ R) m_h)
    (hK : ∀ scr1 m1, FidK6BufOk scr1 → scr1[fkhMaxV]? = some mv →
      scr1[fkhAcap]? = some acap → scr1[fkhNc]? = scr0[fkhNc]? →
      ShrinkInv scr0 scr1 mv acap →
      (∀ idx, (idx < 4224 + 9 * mv.toNat ∨
        (4224 + 13 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        4224 + 47 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) →
      (∀ l < 2 * nv.toNat,
        scr1[4224 + 9 * mv.toNat + l]?.getD 0#32 = 0#32 ∧
        scr1[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1 →
      wp Γ Q X K_after m1) :
    wp Γ Q X (shrinkPiLoopExpr h.scratch_buf nv o_vl o_wh o_wt K_after) m_h := by
  have hnl : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat := scr_bv32_shl1_nat (by omega)
  refine wp_while_state (fun pi : BitVec 32 => (pi, ())) (fun pi => 2 * nv.toNat - pi.toNat)
    (fun pi m1 => ∃ scr1 : List (BitVec 32), pi.toNat ≤ 2 * nv.toNat ∧
      FidK6BufOk scr1 ∧ scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
      scr1[fkhNc]? = scr0[fkhNc]? ∧ ShrinkInv scr0 scr1 mv acap ∧
      (∀ idx, (idx < 4224 + 9 * mv.toNat ∨
        (4224 + 13 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        4224 + 47 * mv.toNat ≤ idx) → scr1[idx]? = scr_h[idx]?) ∧
      (∀ l < pi.toNat,
        scr1[4224 + 9 * mv.toNat + l]?.getD 0#32 = 0#32 ∧
        scr1[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
        scr1[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
    (fun _ hL => head_wp_jump rfl rfl (hL 0#32 m_h ⟨scr_h, Nat.zero_le _, hok0, hmv0, hac0, hnc0,
      hs0, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm0⟩)) ?_
  rintro _ pi m1 ⟨scr1, hpi_le, hok1, hmv1, hac1, hnc1, hs1, hpres1, hvw1, hm1⟩ ih
  rw [Blocks.get_here]; dsimp only
  have hfit1 := fidK6BufOk_fit hok1
  have hlt1 := fidK6BufOk_len_lt hok1
  rw [hmv1, hac1, Option.getD_some, Option.getD_some] at hfit1
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hpi_sh => ?_)
    (fun hpi_ge => hK scr1 m1 hok1 hmv1 hac1 hnc1 hs1 hpres1
      (fun l hl => hvw1 l (by rw [hnl] at hpi_ge; omega)) hm1)
  have hpi_lt : pi.toNat < 2 * nv.toNat := by rw [hnl] at hpi_sh; exact hpi_sh
  have hpi1 : (pi + 1#32).toNat = pi.toNat + 1 := scr_bv32_add1 (by omega)
  have hl_vl : 4224 + 9 * mv.toNat + pi.toNat < scr1.length := by omega
  have hl_wh : 4224 + 11 * mv.toNat + pi.toNat < scr1.length := by omega
  have hl_wt : 4224 + 45 * mv.toNat + pi.toNat < scr1.length := by omega
  refine scr_off_store_imm_wp (scr_base_add_lt ho_vl hl_vl hlt1) hl_vl hm1 fun _ hm2 => ?_
  refine scr_off_store_imm_wp (scr_base_add_lt ho_wh hl_wh hlt1) (scr_len_set_lt hl_wh) hm2
    fun _ hm3 => ?_
  refine scr_off_store_imm_wp (scr_base_add_lt ho_wt hl_wt hlt1)
    (scr_len_set_lt (scr_len_set_lt hl_wt)) hm3 fun m4 hm4 => ?_
  refine head_wp_add (va := pi) (vb := 1#32) rfl rfl ?_; dsimp only
  have hba := shrink_bufOk_set_outside (idx := 4224 + 9 * mv.toNat + pi.toNat)
    (v := (0 : BitVec 32)) hok1 hmv1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hbb := shrink_bufOk_set_outside (idx := 4224 + 11 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32)) hba.1 hba.2.1 rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hbc := shrink_bufOk_set_outside (idx := 4224 + 45 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32)) hbb.1 hbb.2.1 rfl (Or.inr (Or.inr (by omega)))
  have hsa := shrinkInv_k_ge (idx := 4224 + 9 * mv.toNat + pi.toNat) (v := (0 : BitVec 32))
    hs1 hl_vl scr_ge4224
  have hsb := shrinkInv_k_ge (idx := 4224 + 11 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32)) hsa (scr_len_set_lt hl_wh) scr_ge4224
  have hsc := shrinkInv_k_ge (idx := 4224 + 45 * mv.toNat + pi.toNat)
    (v := (4294967295 : BitVec 32)) hsb (scr_len_set_lt (scr_len_set_lt hl_wt)) scr_ge4224
  exact head_wp_jump rfl rfl (ih (pi + 1#32) m4 (by rw [hpi1]; omega)
    ⟨_, by rw [hpi1]; omega, hbc.1, hbc.2.1,
      by rw [hbc.2.2.1, hbb.2.2.1, hba.2.2.1, hac1],
      by rw [hbc.2.2.2.1, hbb.2.2.2.1, hba.2.2.2.1, hnc1], hsc,
      fun idx hor => by
        rw [List.getElem?_set_ne (by rcases hor with h | ⟨h1, h2⟩ | h <;> omega),
          List.getElem?_set_ne (by rcases hor with h | ⟨h1, h2⟩ | h <;> omega),
          List.getElem?_set_ne (by rcases hor with h | ⟨h1, h2⟩ | h <;> omega), hpres1 idx hor],
      fun l hl => by
        rw [hpi1] at hl
        by_cases hle : l = pi.toNat
        · subst hle
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_self hl_vl, List.getElem?_set_ne (by omega),
            List.getElem?_set_self (scr_len_set_lt hl_wh),
            List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt hl_wt)),
            Option.getD_some]
          exact ⟨rfl, rfl, rfl⟩
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
            List.getElem?_set_ne (by omega)]
          exact hvw1 l (by omega), hm4⟩)

private c0_subexpr_slice! shrinkPrologueSub from kissat_def_kitten_shrink_and_shuffle_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem shrink_prologue_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 →
      Expr Val Cont [Ty.bool]}
    (hok : FidK6BufOk scr) (hnv_pos : 0 < (scr[fkhNv]?.getD 0#32).toNat)
    (hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ (scr[fkhMaxV]?.getD 0#32).toNat)
    (honc_le : (scr[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * (scr[fkhMaxV]?.getD 0#32).toNat)
    (hl_mv : fkhMaxV < scr.length) (hl_nv : fkhNv < scr.length)
    (hl_onc : fkhOrigNc < scr.length) (hl_acap : fkhAcap < scr.length)
    (hl_qtail : 4201 < scr.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hCont : ∀ m_h,
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
        ((((((scr.set 4195 0#32).set 4196 0#32).set 4197 0#32).set 4198 (scr[4192]'hl_nv)).set
          4202 (scr[4201]?.getD 0#32)).set 4199 4294967295#32) ⋆ R) m_h →
      wp Γ Q X (cont h.scratch_buf (scr[4214]'hl_mv) (scr[4192]'hl_nv) (scr[4194]'hl_onc)
        (scr[4207]'hl_acap) ((scr[4214]'hl_mv) <<< 2#32)
        (4224#32 + 2#32 * (scr[4214]'hl_mv)) (4224#32 + 3#32 * (scr[4214]'hl_mv))
        (4224#32 + 4#32 * (scr[4214]'hl_mv)) (4224#32 + 9#32 * (scr[4214]'hl_mv))
        (4224#32 + 11#32 * (scr[4214]'hl_mv)) (4224#32 + 13#32 * (scr[4214]'hl_mv))
        (4224#32 + 29#32 * (scr[4214]'hl_mv)) (4224#32 + 33#32 * (scr[4214]'hl_mv))
        (4224#32 + 37#32 * (scr[4214]'hl_mv)) (4224#32 + 41#32 * (scr[4214]'hl_mv))
        (4224#32 + 45#32 * (scr[4214]'hl_mv)) (4224#32 + 47#32 * (scr[4214]'hl_mv))) m_h) :
    wp Γ Q X (shrinkPrologueSub hp cont) m := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hlt := fidK6BufOk_len_lt hok
  have hmv_eq : scr[4214]'hl_mv = scr[fkhMaxV]?.getD 0#32 := shrink_getElem_eq rfl hl_mv
  have hnv_eq : scr[4192]'hl_nv = scr[fkhNv]?.getD 0#32 := shrink_getElem_eq rfl hl_nv
  have honc_eq : scr[4194]'hl_onc = scr[fkhOrigNc]?.getD 0#32 := shrink_getElem_eq rfl hl_onc
  have hacap_eq : scr[4207]'hl_acap = scr[fkhAcap]?.getD 0#32 := shrink_getElem_eq rfl hl_acap
  rw [← hmv_eq] at hmv_lo hmv_hi hnv_le honc_le hfit
  rw [← hnv_eq] at hnv_pos hnv_le
  rw [← honc_eq] at honc_le
  rw [← hacap_eq] at hfit
  unfold shrinkPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso
        have := shrink_shl2_toNat (x := scr[4214]'hl_mv) (by omega)
        change (scr[4214]'hl_mv <<< 2#32).toNat < (scr[4194]'hl_onc).toNat at hc
        omega
    · ftactic =>
        have h4201 : scr[4201]'hl_qtail = scr[4201]?.getD 0#32 := shrink_getElem_eq rfl hl_qtail
        subst_vars
        refine hCont _ (mem_arr_eq (h := h) (hp := hp) (buf := h.scratch_buf) (R := R)
          (by assumption) ?_)
        rw [← h4201]
        simp only [show (16780 : Nat) / 4 = 4195 from rfl,
          show (16784 : Nat) / 4 = 4196 from rfl,
          show (16788 : Nat) / 4 = 4197 from rfl,
          show (16792 : Nat) / 4 = 4198 from rfl,
          show (16808 : Nat) / 4 = 4202 from rfl,
          show (16796 : Nat) / 4 = 4199 from rfl,
          List.getElem_set_ne (by decide : 4198 ≠ 4201),
          List.getElem_set_ne (by decide : 4197 ≠ 4201),
          List.getElem_set_ne (by decide : 4196 ≠ 4201),
          List.getElem_set_ne (by decide : 4195 ≠ 4201)]
        rfl

/-- FrameCalc WP soundness proof for `kissat_def_kitten_shrink_and_shuffle`, certifying
`Spec.Definition.defKittenShrinkAndShuffleSpec`. -/
public theorem kissat_def_kitten_shrink_and_shuffle_wp (Γ : Env)
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec) :
    ∀ a m Q X, defKittenShrinkAndShuffleSpec a m Q X →
      Func.wp Γ kissat_def_kitten_shrink_and_shuffle_body a m Q X := by
  rintro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hnv_pos, hnv_le, honc_le, honc_nc, hm, hSpec⟩
  have hmin := fidK6BufOk_min_len hok
  have hfit := fidK6BufOk_fit hok
  have hlt := fidK6BufOk_len_lt hok
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hl_mv : fkhMaxV < scr.length := by unfold fidK6MinLen fkhMaxV at *; omega
  have hl_nv : fkhNv < scr.length := by unfold fidK6MinLen fkhNv at *; omega
  have hl_onc : fkhOrigNc < scr.length := by unfold fidK6MinLen fkhOrigNc at *; omega
  have hl_acap : fkhAcap < scr.length := by unfold fidK6MinLen fkhAcap at *; omega
  have hl_qtail : 4201 < scr.length := by unfold fidK6MinLen at *; omega
  have hfuel : h.set_fuel h.fuel = h := by cases h; rfl
  unfold Func.wp
  rw [shrinkPrologueSub_eq]
  refine shrink_prologue_wp hok hnv_pos hnv_le honc_le hl_mv hl_nv hl_onc hl_acap hl_qtail hm ?_
  intro m_h hm_h
  let mv := scr[4214]'hl_mv
  let nv := scr[4192]'hl_nv
  let onc := scr[4194]'hl_onc
  let acap := scr[4207]'hl_acap
  have hmv_eq : mv = scr[fkhMaxV]?.getD 0#32 := shrink_getElem_eq rfl hl_mv
  have hnv_eq : nv = scr[fkhNv]?.getD 0#32 := shrink_getElem_eq rfl hl_nv
  have honc_eq : onc = scr[fkhOrigNc]?.getD 0#32 := shrink_getElem_eq rfl hl_onc
  have hacap_eq : acap = scr[fkhAcap]?.getD 0#32 := shrink_getElem_eq rfl hl_acap
  rw [← hmv_eq] at hmv_lo hmv_hi hnv_le honc_le hfit
  rw [← hnv_eq] at hnv_pos hnv_le
  rw [← honc_eq] at honc_le honc_nc
  rw [← hacap_eq] at hfit
  have hmv_some : scr[fkhMaxV]? = some mv := by rw [hmv_eq, List.getElem?_eq_getElem hl_mv]; rfl
  have hnv_some : scr[fkhNv]? = some nv := by rw [hnv_eq, List.getElem?_eq_getElem hl_nv]; rfl
  have hacap_some : scr[fkhAcap]? = some acap := by
    rw [hacap_eq, List.getElem?_eq_getElem hl_acap]; rfl
  have honc_some : scr[fkhOrigNc]? = some onc := by
    rw [honc_eq, List.getElem?_eq_getElem hl_onc]; rfl
  have hs0 : ShrinkInv scr scr mv acap := shrinkInv_init hok hmv_some hacap_some
  have hb1 := shrink_bufOk_set_hdr (idx := 4195) (v := 0#32) hok hmv_some (by decide)
  have hb2 := shrink_bufOk_set_hdr (idx := 4196) (v := 0#32) hb1.1 hb1.2.1 (by decide)
  have hb3 := shrink_bufOk_set_hdr (idx := 4197) (v := 0#32) hb2.1 hb2.2.1 (by decide)
  have hb4 := shrink_bufOk_set_hdr (idx := 4198) (v := nv) hb3.1 hb3.2.1 (by decide)
  have hb5 := shrink_bufOk_set_hdr (idx := 4202) (v := scr[4201]?.getD 0#32)
    hb4.1 hb4.2.1 (by decide)
  have hb6 := shrink_bufOk_set_hdr (idx := 4199) (v := 4294967295#32)
    hb5.1 hb5.2.1 (by decide)
  have hs1 := shrinkInv_set (idx := 4195) (v := 0#32) hs0 (by omega)
    (Or.inr ⟨by unfold fkhGenLo; omega, by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
  have hs2 := shrinkInv_set (idx := 4196) (v := 0#32) hs1 (by simp [List.length_set]; omega)
    (Or.inr ⟨by unfold fkhGenLo; omega, by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
  have hs3 := shrinkInv_set (idx := 4197) (v := 0#32) hs2 (by simp [List.length_set]; omega)
    (Or.inr ⟨by unfold fkhGenLo; omega, by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
  have hs4 := shrinkInv_set (idx := 4198) (v := nv) hs3 (by simp [List.length_set]; omega)
    (Or.inr ⟨by unfold fkhGenLo; omega, by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
  have hs5 := shrinkInv_set (idx := 4202) (v := scr[4201]?.getD 0#32) hs4
    (by simp [List.length_set]; omega)
    (Or.inr ⟨by unfold fkhGenLo; omega, by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
  have hs6 := shrinkInv_set (idx := 4199) (v := 4294967295#32) hs5
    (by simp [List.length_set]; omega)
    (Or.inr ⟨by unfold fkhGenLo; omega, by unfold fkhMaxV; omega, by unfold fkhAcap; omega⟩)
  let scr_h := ((((((scr.set 4195 0#32).set 4196 0#32).set 4197 0#32).set 4198 nv).set
    4202 (scr[4201]?.getD 0#32)).set 4199 4294967295#32)
  have hmc : (mv <<< 2#32).toNat = 4 * mv.toNat := shrink_shl2_toNat (by omega)
  have ho_qp : (4224#32 + 2#32 * mv).toNat = 4224 + 2 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_qn : (4224#32 + 3#32 * mv).toNat = 4224 + 3 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_qs : (4224#32 + 4#32 * mv).toNat = 4224 + 4 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_vl : (4224#32 + 9#32 * mv).toNat = 4224 + 9 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_wh : (4224#32 + 11#32 * mv).toNat = 4224 + 11 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_wn : (4224#32 + 13#32 * mv).toNat = 4224 + 13 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_of : (4224#32 + 29#32 * mv).toNat = 4224 + 29 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_mt : (4224#32 + 33#32 * mv).toNat = 4224 + 33 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_ax : (4224#32 + 37#32 * mv).toNat = 4224 + 37 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_un : (4224#32 + 41#32 * mv).toNat = 4224 + 41 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_wt : (4224#32 + 45#32 * mv).toNat = 4224 + 45 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have ho_ar : (4224#32 + 47#32 * mv).toNat = 4224 + 47 * mv.toNat :=
    shrink_off_const mv hmv_hi (by decide)
  have hnc_h : scr_h[fkhNc]? = scr[fkhNc]? := by
    dsimp only [scr_h]
    rw [hb6.2.2.2.1, hb5.2.2.2.1, hb4.2.2.2.1, hb3.2.2.2.1, hb2.2.2.2.1, hb1.2.2.2.1]
  have hac_h : scr_h[fkhAcap]? = some acap := by
    dsimp only [scr_h]
    rw [hb6.2.2.1, hb5.2.2.1, hb4.2.2.1, hb3.2.2.1, hb2.2.2.1, hb1.2.2.1, hacap_some]
  have hpres_h : ∀ idx, (idx < 4195 ∨ 4203 ≤ idx) → scr_h[idx]? = scr[idx]? := by
    intro idx hor; dsimp only [scr_h]
    rw [List.getElem?_set_ne (by rcases hor with h | h <;> omega),
      List.getElem?_set_ne (by rcases hor with h | h <;> omega),
      List.getElem?_set_ne (by rcases hor with h | h <;> omega),
      List.getElem?_set_ne (by rcases hor with h | h <;> omega),
      List.getElem?_set_ne (by rcases hor with h | h <;> omega),
      List.getElem?_set_ne (by rcases hor with h | h <;> omega)]
  let o_qp := 4224#32 + 2#32 * mv
  let o_qn := 4224#32 + 3#32 * mv
  let o_qs := 4224#32 + 4#32 * mv
  let o_vl := 4224#32 + 9#32 * mv
  let o_wh := 4224#32 + 11#32 * mv
  let o_wn := 4224#32 + 13#32 * mv
  let o_of := 4224#32 + 29#32 * mv
  let o_mt := 4224#32 + 33#32 * mv
  let o_ax := 4224#32 + 37#32 * mv
  let o_un := 4224#32 + 41#32 * mv
  let o_wt := 4224#32 + 45#32 * mv
  let o_ar := 4224#32 + 47#32 * mv
  refine shrink_vi_loop_wp (mv := mv) (nv := nv)
    hmv_lo hmv_hi hnv_le hb6.1 hb6.2.1 hac_h hnc_h hs6 hm_h ?_
  intro scr_v m_v hok_v hmv_v hac_v hnc_v hs_v hpres_v hlr_v hm_v
  refine shrink_pi_loop_wp (mv := mv) (nv := nv) hmv_lo hmv_hi hnv_le ho_vl ho_wh ho_wt
    hok_v hmv_v hac_v hnc_v hs_v hm_v ?_
  intro scr1 m1 hok1 hmv1 hac1 hnc1 hs1 hpres1 hvw1 hm1
  have hscr1_hdr : ∀ idx, (idx < 4195 ∨ (4203 ≤ idx ∧ idx < 4224)) →
      scr1[idx]? = scr[idx]? := fun idx hor => by
    rw [hpres1 idx (Or.inl (by rcases hor with h | ⟨_, h⟩ <;> omega)),
      hpres_v idx (Or.inl (by rcases hor with h | ⟨_, h⟩ <;> omega)),
      hpres_h idx (by rcases hor with h | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)]
  have hscr1_cl : ∀ idx, (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
      4224 + 47 * mv.toNat ≤ idx → scr1[idx]? = scr[idx]? := fun idx hor => by
    rw [hpres1 idx (by rcases hor with ⟨h1, h2⟩ | h
                       · exact Or.inr (Or.inl ⟨by omega, h2⟩)
                       · exact Or.inr (Or.inr h)),
      hpres_v idx (Or.inr (by rcases hor with ⟨h1, _⟩ | h <;> omega)),
      hpres_h idx (Or.inr (by rcases hor with ⟨h1, _⟩ | h <;> omega))]
  refine shrink_compact_wp hWatch (nv := nv) (onc := onc)
    (cont := fun dst_off nunits => shrinkQShuffleExpr hp h.scratch_buf nv o_qp o_qn o_qs
      (shrinkWShuffleExpr hp h.scratch_buf nv (mv <<< 2#32) acap dst_off
        o_wh o_wn o_wt o_ar
        (shrinkTailExpr hp tick_lim h.scratch_buf nunits o_un o_mt o_ax)))
    hmv_lo hmv_hi hnv_le honc_le (by rw [hnc1]; exact honc_nc)
    hmv_some hnv_some honc_some ho_of ho_mt ho_ax ho_un ho_ar
    hok1 hmv1 hac1 hs1 (fun hinv0 => by
      have hmv_10 : scr1[fkhMaxV]? = scr[fkhMaxV]? := hscr1_hdr fkhMaxV (Or.inr (by decide))
      have hnv_10 : scr1[fkhNv]? = scr[fkhNv]? := hscr1_hdr fkhNv (Or.inl (by decide))
      have honc_10 : scr1[fkhOrigNc]? = scr[fkhOrigNc]? :=
        hscr1_hdr fkhOrigNc (Or.inl (by decide))
      have hal_10 : scr1[fkhAlen]? = scr[fkhAlen]? := hscr1_hdr fkhAlen (Or.inr (by decide))
      have hnc_le0 : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
        have := hok.2.2.2.2.1; rwa [← hmv_eq] at this
      have hcl_10 : DefK6ClausesOk scr1 :=
        dk6_clauses_congr hmv_10 hnv_10 hnc1 honc_10 hal_10
          (fun c hc => by
            rw [← hmv_eq]
            exact ⟨hscr1_cl _ (Or.inl ⟨by omega, by omega⟩),
              hscr1_cl _ (Or.inl ⟨by omega, by omega⟩),
              hscr1_cl _ (Or.inl ⟨by omega, by omega⟩)⟩)
          (fun k _ => by rw [← hmv_eq]; exact hscr1_cl _ (Or.inr (by omega))) hinv0.2.1
      have hfl_10 : DefK6FlagsClean scr1 :=
        dk6_flagsClean_congr hmv_10 hnv_10 (fun v hv => by
          rw [← hnv_eq] at hv; rw [← hmv_eq]
          rw [hpres1 _ (Or.inl (by omega)), hpres_v _ (Or.inr (by omega)),
            hpres_h _ (Or.inr (by omega))]) hinv0.2.2.2.2.2
      have hlvl1 : scr1[fkhLvl]?.getD 0#32 = 0#32 := by
        rw [hpres1 fkhLvl (Or.inl (by unfold fkhLvl; omega)),
          hpres_v fkhLvl (Or.inl (by decide))]
        unfold fkhLvl
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by unfold fidK6MinLen at hmin; omega),
          Option.getD_some]
      have hte1 : scr1[fkhTrlEnd]?.getD 0#32 = 0#32 := by
        rw [hpres1 fkhTrlEnd (Or.inl (by unfold fkhTrlEnd; omega)),
          hpres_v fkhTrlEnd (Or.inl (by decide))]
        unfold fkhTrlEnd
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide),
          List.getElem?_set_self (by simp; unfold fidK6MinLen at hmin; omega),
          Option.getD_some]
      have hinc1 : scr1[fkhIncons]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
        rw [hpres1 fkhIncons (Or.inl (by unfold fkhIncons; omega)),
          hpres_v fkhIncons (Or.inl (by decide))]
        unfold fkhIncons
        rw [List.getElem?_set_self (by simp; unfold fidK6MinLen at hmin; omega),
          Option.getD_some]
      refine ⟨hcl_10, ⟨hmv_10, honc_10,
        fun c hc => ⟨hscr1_cl _ (Or.inl ⟨by omega, by omega⟩),
          hscr1_cl _ (Or.inl ⟨by omega, by omega⟩),
          hscr1_cl _ (Or.inl ⟨by omega, by omega⟩)⟩,
        fun k _ => hscr1_cl _ (Or.inr (by omega))⟩, hal_10,
        compactSem_init hinv0 (by rw [← hmv_eq]) (by rw [← hnv_eq]) (by rw [← honc_eq])
          hmv_10 hnv_10 hnc1 honc_10 hal_10 hlvl1 hte1 hinc1
          (fun v hv => by
            rw [hpres1 (4224 + v) (Or.inl (by omega)),
              hpres1 (4224 + mv.toNat + v) (Or.inl (by omega))]
            exact hlr_v v hv) hvw1 hfl_10⟩)
    hm1
    (fun scr' m' hs' hm' =>
      hSpec false h.fuel scr' m' hs'.1 (Nat.le_refl _) hs'.2.1 hs'.2.2.1
        (fun _ h => by cases h) (by rw [hfuel]; exact hm')) ?_
  intro dst_off nunits scr2 m2 hdo_le hnu_le ⟨onc', honc', hnc2, honc2⟩
    hnv2 hal2 hnu2 hok2 hs2 hsem2 hm2
  change dst_off.toNat ≤ acap.toNat at hdo_le
  change ShrinkInv scr scr2 mv acap at hs2
  have hnv2' : scr2[fkhNv]? = some nv := by
    rw [hnv2, hscr1_hdr fkhNv (Or.inl (by decide)), hnv_some]
  refine shrink_qshuffle_wp hRand hmv_lo hmv_hi hnv_pos hnv_le
    ho_qp ho_qn ho_qs hok2 hs2.2.2.2.1
    (by rw [hs2.2.2.2.2, Option.getD_some]; exact hs2) hsem2 hm2 ?_
  intro scr3 m3 hok3 hmv3 hac3 hnc3 honc3 hnv3 hal3 hnu3 hs3 hsem3 hm3
  rw [hs2.2.2.2.2, Option.getD_some] at hs3
  have hac3' : scr3[fkhAcap]? = some acap := by rw [hac3, hs2.2.2.2.2]
  have hnc3' : scr3[fkhNc]? = some onc' := by rw [hnc3, hnc2]
  have honc3' : scr3[fkhOrigNc]? = some onc' := by rw [honc3, honc2]
  have hnv3' : scr3[fkhNv]? = some nv := by rw [hnv3, hnv2']
  have hal3' : scr3[fkhAlen]? = some dst_off := by rw [hal3, hal2]
  have hnu3' : scr3[fkhNunits]? = some nunits := by rw [hnu3, hnu2]
  refine shrink_wshuffle_wp hRand hmv_lo hmv_hi hnv_le hmc hdo_le
    ho_wh ho_wn ho_wt ho_ar hok3 hmv3 hnv3' hal3' hs3 hsem3 hm3 ?_
  intro scr4 m4 hok4 hmv4 hac4 hnc4 honc4 hnu4 hs4 hsem4 hm4
  have hnc4' : scr4[fkhNc]? = some onc' := by rw [hnc4, hnc3']
  have honc4' : scr4[fkhOrigNc]? = some onc' := by rw [honc4, honc3']
  have hnu4' : scr4[fkhNunits]? = some nunits := by rw [hnu4, hnu3']
  exact shrink_tail_wp hRand hSolve hCore hmv_lo hmv_hi honc' hnu_le
    ho_un ho_mt ho_ax hok4 hmv4 honc4' hnc4' hnu4' hs4 hsem4 hm4 hSpec

end LeanQbe.T.Examples.Kissat.Proofs.Definition
