/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_core
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2CorePhases
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_core`
(`Proofs.Definition.kissat_def_kitten_core`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Ref

private def CoreIncInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 scrb : List (BitVec 32)) (mv nc nv off_i k : BitVec 32)
    (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  FidCoreInv scr0 mv.toNat nc.toNat scr ∧
  (∀ c < nc.toNat, dk6IsCore scr c ↔ dk6IsCore scrb c) ∧
  (∀ j < k.toNat,
    let lv := (scr0[4224 + 47 * mv.toNat + off_i.toNat + j]?.getD 0#32).toNat / 2
    lv < nv.toNat → (scr[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m

/-- Inner literal-marking loop for the `inc` clause in Phase 2b. -/
private noncomputable def coreIncMarkExpr (pScr : BitVec 64)
    (mv nv off_i sz_i : BitVec 32) (Jm : Cont []) : Expr Val Cont [] :=
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js_5 =>
    Blocks.cons (fun p_76 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_76.fst, Arg.var sz_i, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off_i, ()) } fun pa =>
         fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
         Expr.load i32 (Arg.var pa2) fun ld_17 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
         Expr.jnz (Arg.var p_77.fst)
           (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
            fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
            Expr.load i32 (Arg.var p_83) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
            Expr.store (Arg.var p.fst) (Arg.var p_82) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.jump Jm ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, ())

private theorem core_inc_mark_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrb : List (BitVec 32)} {mv nc nv acap off_i sz_i : BitVec 32}
    {Jm : Cont []} {mb : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hszi_le : sz_i.toNat ≤ 65535) (hbnd : off_i.toNat + sz_i.toNat ≤ acap.toNat)
    (hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb)
    (hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    (hJm : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (∀ c < nc.toNat, dk6IsCore scr' c ↔ dk6IsCore scrb c) →
      (∀ k < sz_i.toNat,
        let lv := (scr0[4224 + 47 * mv.toNat + off_i.toNat + k]?.getD 0#32).toNat / 2
        lv < nv.toNat → (scr'[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jm () m') :
    wp Γ Q X (coreIncMarkExpr h.scratch_buf mv nv off_i sz_i Jm) mb := by
  dsimp only [coreIncMarkExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => sz_i.toNat - st.1.toNat)
    (fun st mj => st.1.toNat ≤ sz_i.toNat ∧
      CoreIncInv h hp R scr0 scrb mv nc nv off_i st.1 st.2 mj)
    (fun _ hLj => head_wp_jump rfl rfl (hLj (0#32, scrb) mb ⟨Nat.zero_le _, hikb,
      fun _ _ => Iff.rfl, fun _ h => absurd h (Nat.not_lt_zero _), hmb⟩)) ?_
  rintro _ ⟨k, scrk⟩ mk ⟨hk_le, hikk, hcore_k, hmk_k, hmk⟩ hLj
  dsimp only at hk_le hikk hcore_k hmk_k hmk hLj
  rw [Blocks.get_here]; dsimp only
  have hlk : scrk.length = scr0.length := hikk.2.1
  refine scr_jnz_ult (fun hk_lt => ?_) (fun hk_ge =>
    head_wp_jump rfl rfl (hJm scrk mk hikk hcore_k (fun j hj => hmk_k j (by omega)) hmk))
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := scr_bv32_add1 (by omega)
  refine scr_add2_load_wp (scr_off_k_add2 47 (by omega)) (by omega) hmk ?_
  refine head_wp_lshr_imm (va := scrk[4224 + 47 * mv.toNat + off_i.toNat + k.toNat]'(by omega))
    (c := 1) rfl rfl ?_; dsimp only
  generalize hlv_def : scrk[4224 + 47 * mv.toNat + off_i.toNat + k.toNat]'(by omega) >>> 1 = lv_bv
  have hlv_eq : lv_bv.toNat =
      (scr0[4224 + 47 * mv.toNat + off_i.toNat + k.toNat]?.getD 0#32).toNat / 2 := by
    rw [← hlv_def, scr_bv32_lshr1_nat]
    have har := hikk.2.2.1 (4224 + 47 * mv.toNat + off_i.toNat + k.toNat) (by omega)
      (Or.inr (Or.inr (by omega)))
    rw [← har, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine wp_join0 (fun ms => ∃ scrs, CoreIncInv h hp R scr0 scrb mv nc nv off_i (k + 1#32) scrs ms)
    (fun _ ms ⟨scrs, hinv_s⟩ => by
      rw [Blocks.get_here]
      refine head_wp_add rfl rfl ?_
      exact head_wp_jump rfl rfl (hLj (k + 1#32, scrs) ms (by dsimp only; rw [hk1]; omega)
        ⟨by dsimp only; rw [hk1]; omega, hinv_s⟩))
    (fun _ hJs => ?_)
  refine scr_jnz_ult (fun hlv_lt => ?_) (fun hlv_ge => head_wp_jump rfl rfl (hJs mk ⟨scrk,
    hikk, hcore_k, fun j hj h1 => by
      rw [hk1] at hj
      by_cases hjk : j < k.toNat
      · exact hmk_k j hjk h1
      · have hjeq : j = k.toNat := by omega
        subst hjeq; rw [← hlv_eq] at h1; change nv.toNat ≤ lv_bv.toNat at hlv_ge; omega, hmk⟩))
  refine scr_off_or_store_wp (scr_off_k_add 6 (by omega)) (by omega) hmk fun m' hm' =>
    head_wp_jump rfl rfl (hJs m' ⟨_, fidCoreInv_set_flags hmv_n hikk (by omega) _, ?_, ?_, hm'⟩)
  · intro c hc
    have hmv_k : (scrk[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hikk.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
    have hmv_s : ∀ val,
        ((scrk.set (4224 + 6 * mv.toNat + lv_bv.toNat) val)[fkhMaxV]?.getD 0#32).toNat =
        mv.toNat := fun _ => by rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_k]
    dsimp only [dk6IsCore, dk6Meta] at hcore_k ⊢
    rw [hmv_s, List.getElem?_set_ne (by omega), ← hmv_k]; exact hcore_k c hc
  · intro j hj; dsimp only; intro h1
    rw [hk1] at hj
    by_cases hjk : j < k.toNat
    · by_cases hsame :
          (scr0[4224 + 47 * mv.toNat + off_i.toNat + j]?.getD 0#32).toNat / 2 = lv_bv.toNat
      · rw [hsame, List.getElem?_set_self (by omega), Option.getD_some]; exact bv32_or_bit1_ne0 _
      · rw [List.getElem?_set_ne (by omega)]; exact hmk_k j hjk h1
    · have hjeq : j = k.toNat := by omega
      subst hjeq; rw [← hlv_eq, List.getElem?_set_self (by omega), Option.getD_some]
      exact bv32_or_bit1_ne0 _

private theorem core_base_trace_sem {scr0 scrm : List (BitVec 32)} {mv nc nv inc : BitVec 32}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (_hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat)
    (hnv_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat)
    (hinc_eq : scr0[fkhIncons]?.getD 0xFFFFFFFF#32 = inc)
    (hinv0 : DefK6Inv scr0) (hinc_ne : scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hinc_core : dk6IsCore scrm inc.toNat)
    (hmark : ∀ k < dk6Sz scr0 inc.toNat,
      let lv := dk6Lit scr0 inc.toNat k / 2
      lv < nv.toNat → (scrm[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    CoreTraceSem scr0 scrm (scr0[fkhTrlEnd]?.getD 0#32).toNat := by
  intro β hβ
  have ⟨hinc_lt, hall⟩ := hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hinc_ne
  rw [hinc_eq] at hinc_lt hall
  have hsat_inc := hβ inc.toNat hinc_lt hinc_core
  obtain ⟨k, hk, hev⟩ := hsat_inc
  obtain ⟨j, hj_te, htj, hlv0⟩ := hall k hk
  have hlit_lt := (hinv0.2.1.2.2.1 inc.toNat hinc_lt).2.1 k hk
  rw [hnv_n] at hlit_lt
  have hdiv : (dk6Lit scr0 inc.toNat k ^^^ 1) / 2 = dk6Lit scr0 inc.toNat k / 2 := by
    rw [fa1_nat_xor1_eq]; omega
  refine ⟨j, hj_te, ?_, ?_, ?_⟩
  · rw [htj, hdiv]; exact hlv0
  · rw [htj, hdiv, hmv_n]; exact hmark k hk (by omega)
  · rw [htj, fa1_nat_xor1_inv]; exact hev

private def CorePhase2Post (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 : List (BitVec 32)) (mv nc : BitVec 32)
    (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
  FidCoreInv scr0 mv.toNat nc.toNat scr ∧
  (DefK6Inv scr0 → DefK6FlagsClean scr) ∧
  (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    ∀ β : Nat → Bool, (∀ c < nc.toNat, dk6IsCore scr c → dk6Sat β scr0 c) → False) ∧
  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m

private c0_subexpr_slice! corePrologueSub from kissat_def_kitten_core_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem core_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont []}
    (hok0 : FidK6BufOk scr0)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m0)
    (hbad_nv : (scr0[fkhMaxV]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat → Q () m0)
    (hCont : ∀ (mv nc nv acap : BitVec 32),
      (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat →
      (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat →
      (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat →
      (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat → nc.toNat ≤ 4 * mv.toNat →
      4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
      wp Γ Q X (cont h.scratch_buf mv nc nv acap
        (4224 + mv) (4224 + 5 * mv) (4224 + 6 * mv)
        (4224 + 29 * mv) (4224 + 33 * mv) (4224 + 37 * mv)
        (4224 + 47 * mv)) m0) :
    wp Γ Q X (corePrologueSub hp cont) m0 := by
  have hmv_lo := fidK6BufOk_mv_lo hok0
  have hmv_hi := fidK6BufOk_mv_hi hok0
  have hfit := fidK6BufOk_fit hok0
  have hmin := fidK6BufOk_min_len hok0
  have hnc_le0 := fidK6BufOk_nc_le hok0
  have h4214 : 4214 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have h4193 : 4193 < scr0.length := by omega
  have h4192 : 4192 < scr0.length := by omega
  have h4207 : 4207 < scr0.length := by omega
  generalize hmv_def : scr0[4214]'h4214 = mv
  generalize hnc_def : scr0[4193]'h4193 = nc
  generalize hnv_def : scr0[4192]'h4192 = nv
  generalize hac_def : scr0[4207]'h4207 = acap
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := (fa2_list_getElem?_getD_eq h4214).trans hmv_def
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := (fa2_list_getElem?_getD_eq h4193).trans hnc_def
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := (fa2_list_getElem?_getD_eq h4192).trans hnv_def
  have hac_eq : scr0[fkhAcap]?.getD 0#32 = acap := (fa2_list_getElem?_getD_eq h4207).trans hac_def
  have hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by rw [hmv_eq]
  have hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat := by rw [hnc_eq]
  have hnv_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat := by rw [hnv_eq]
  have hac_n : (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat := by rw [hac_eq]
  have hmv_lo' : 256 ≤ mv.toNat := by simpa only [hmv_eq] using hmv_lo
  have hmv_hi' : mv.toNat ≤ 8192 := by simpa only [hmv_eq] using hmv_hi
  have hnc_le : nc.toNat ≤ 4 * mv.toNat := by simpa only [hnc_eq, hmv_eq] using hnc_le0
  have hfit' : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length := by
    simpa only [hmv_eq, hac_eq] using hfit
  unfold corePrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso
        change ((scr0[4214]'h4214) <<< 2#32).toNat < (scr0[4193]'h4193).toNat at hc
        rw [hmv_def, hnc_def, fa2_bv32_shl2_toNat (by omega)] at hc; omega
    · ftactic =>
        change (scr0[4214]'h4214).toNat < (scr0[4192]'h4192).toNat at hc
        rw [hmv_def, hnv_def, ← hmv_n, ← hnv_n] at hc
        exact hc
    · ftactic =>
        change ¬ (scr0[4214]'h4214).toNat < (scr0[4192]'h4192).toNat at hc
        rw [hmv_def, hnv_def] at hc
        have hnv_le : nv.toNat ≤ mv.toNat := by omega
        dsimp only
        have hres := hCont mv nc nv acap hmv_n hnc_n hnv_n hac_n
          hmv_lo' hmv_hi' hnv_le hnc_le hfit'
        rw [← hmv_def, ← hnc_def, ← hnv_def, ← hac_def] at hres
        exact hres

/-- Canonical FrameCalc WP proof for `kissat_def_kitten_core`. -/
public theorem kissat_def_kitten_core_wp (_Γ : Env) :
    ∀ a m Q X, defKittenCoreSpec a m Q X →
      Func.wp _Γ kissat_def_kitten_core_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok0, hm0, hQ⟩
  have hlt_cap := fidK6BufOk_len_lt hok0
  have hbad_nv : (scr0[fkhMaxV]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat → Q () m0 :=
    fun hbad => hQ scr0 m0 rfl (fun _ _ _ => rfl) hok0
      (fun hinv0 => by have := hinv0.2.1.1; omega) hm0
  unfold Func.wp
  rw [corePrologueSub_eq]
  refine core_prologue_wp hok0 hm0 hbad_nv ?_
  intro mv nc nv acap hmv_n hnc_n hnv_n hac_n hmv_lo' hmv_hi' hnv_le hnc_le hfit'
  have hnv_le0 : (scr0[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by rw [hnv_n]; exact hnv_le
  exact (by
        refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
          (fun st => nc.toNat - st.1.toNat)
          (fun st ml => st.1.toNat ≤ nc.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
            (DefK6Inv scr0 → DefK6FlagsClean st.2) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) ml) ?_ ?_
        · intro _ hL1
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hL1 (0#32, scr0) m0 ⟨Nat.zero_le _, fidCoreInv_refl hok0 _ _,
                fun hinv0 => hinv0.2.2.2.2.2, hm0⟩
        · rintro _ ⟨i, scrl⟩ ml ⟨hi_le, hikl, hclean_l, hml⟩ hL1
          dsimp only at hi_le hikl hclean_l hml hL1
          rw [Blocks.get_here]
          have hll : scrl.length = scr0.length := hikl.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hi_lt : i.toNat < nc.toNat := hc
              have hi1 : (i + 1#32).toNat = i.toNat + 1 := fa2_bv32_add1_toNat (by omega)
              have hstep := core_step_meta_clear hmv_n hnc_le hikl hi_lt rfl (by omega)
                (by assumption) (by assumption)
              refine hL1 (i + 1#32, _) _ (by dsimp only; rw [hi1]; omega)
                ⟨by dsimp only; rw [hi1]; omega, hstep.1, fun hinv0 => ?_, hstep.2⟩
              have hpk_eq : ∀ (x : List (BitVec 32)),
                  x = scrl.set (4224 + 33 * mv.toNat + i.toNat)
                    (scrl[4224 + 33 * mv.toNat + i.toNat]'(by omega) &&& ~~~2147483648#32) →
                  DefK6FlagsClean x := by
                rintro x rfl
                have hmv_l : (scrl[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
                  rw [hikl.2.2.1 fkhMaxV (by unfold fkhMaxV; omega)
                    (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
                have hnv_l : (scrl[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
                  rw [hikl.2.2.1 fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega))]
                  exact hnv_le0
                exact dk6_flagsClean_congr (List.getElem?_set_ne (by unfold fkhMaxV; omega))
                  (List.getElem?_set_ne (by unfold fkhNv; omega))
                  (fun v hv => by rw [List.getElem?_set_ne (by rw [hmv_l]; omega)]) (hclean_l hinv0)
              exact hpk_eq _ (by assumption)
            · ftactic =>
              refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
                (fun st m2 => CorePhase2Post h hp R scr0 mv nc st.2 m2) ?_ ?_
              · rintro _ ⟨_, scr2⟩ m2 ⟨hik2, hcl2, hunsat2, hm2⟩
                dsimp only at hik2 hcl2 hunsat2 hm2
                rw [Blocks.get_here]
                -- Phase 3: Fixpoint core closure loop
                refine wp_while_state (ts := [i32, .bool])
                  (α := BitVec 32 × Bool × List (BitVec 32))
                  (fun st => (st.1, st.2.1, ()))
                  (fun st => if st.2.1 then nc.toNat - st.1.toNat else 0)
                  (fun st mp => st.1.toNat ≤ nc.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2.2 ∧
                    (DefK6Inv scr0 → DefK6FlagsClean st.2.2) ∧
                    (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
                      (∀ β : Nat → Bool,
                        (∀ c < nc.toNat, dk6IsCore st.2.2 c → dk6Sat β scr0 c) → False) ∧
                      (0 < st.1.toNat → CorePhase3Sem scr0 st.2.2 0)) ∧
                    (st.1.toNat = 0 → st.2.1 = true) ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mp) ?_ ?_
                · intro _ hLp
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hLp (0#32, true, scr2) m2 ⟨Nat.zero_le _, hik2, hcl2,
                        fun hi hinc => ⟨hunsat2 hi hinc, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
                        fun _ => rfl, hm2⟩
                · rintro _ ⟨pass, chg, scrp⟩ mp ⟨hpass_le, hikp, hclp, hsemp, hp0, hmp⟩ hLp
                  dsimp only at hpass_le hikp hclp hsemp hp0 hmp hLp
                  rw [Blocks.get_here]
                  have hfin : (chg = false ∨ nc.toNat ≤ pass.toNat) → Q () mp := fun hexit =>
                    hQ scrp mp hikp.2.1 (fun idx hi hor => by
                      rw [hmv_n] at hor; exact hikp.2.2.1 idx hi hor) hikp.1 (fun hinv0 => by
                        have ⟨hinvp, horigp⟩ :=
                          dk6_core_inv_of_fidCoreInv hmv_n hnc_n hikp hinv0 (hclp hinv0)
                        refine ⟨hinvp, horigp, fun hinc => ?_⟩
                        have hinc_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hinc).1
                        rw [hnc_n] at hinc_lt
                        have hp_pos : 0 < pass.toNat := by
                          by_cases h0 : pass.toNat = 0
                          · rcases hexit with hc0 | hge
                            · exact absurd (hp0 h0) (by rw [hc0]; decide)
                            · omega
                          · omega
                        exact dk6_core_unsat_of_phase3 hmv_n hnc_n hikp hinv0
                          ((hsemp hinv0 hinc).2 hp_pos)) hmp
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hpass_lt : pass.toNat < nc.toNat := hc
                      have hchg_t : chg = true := by assumption
                      have hp1 : (pass + 1#32).toNat = pass.toNat + 1 :=
                        fa2_bv32_add1_toNat (by omega)
                      refine wp_while_state (ts := [.bool, i32])
                        (α := Bool × BitVec 32 × List (BitVec 32))
                        (fun st => (st.1, st.2.1, ()))
                        (fun st => st.2.1.toNat)
                        (fun st mc => st.2.1.toNat ≤ nc.toNat ∧
                          FidCoreInv scr0 mv.toNat nc.toNat st.2.2 ∧
                          (DefK6Inv scr0 → DefK6FlagsClean st.2.2) ∧
                          (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
                            CorePhase3Sem scr0 st.2.2 st.2.1.toNat) ∧
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mc) ?_ ?_
                      · intro _ hLc
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hLc (false, nc, scrp) mp ⟨Nat.le_refl _, hikp, hclp,
                              fun hi hinc =>
                                ⟨fun β hβ => (hsemp hi hinc).1 β
                                  (fun c hc => hβ c (by rw [hnc_n]; exact hc)),
                                fun c h1 h2 => by
                                  dsimp only at h1
                                  have hc_lt : c < nc.toNat := by rwa [← hnc_n]
                                  omega⟩, hmp⟩
                      · rintro _ ⟨chg_c, cid, scrc⟩ mc ⟨hcid_le, hikc, hclc, hsemc, hmc⟩ hLc
                        dsimp only at hcid_le hikc hclc hsemc hmc hLc
                        rw [Blocks.get_here]
                        have hlc : scrc.length = scr0.length := hikc.2.1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hcid_pos : 0 < cid.toNat := hc
                            have hcid1 : (cid - 1#32).toNat = cid.toNat - 1 :=
                              fa2_bv32_sub1_toNat hcid_pos
                            let cid' := cid - 1#32
                            have hcid'_lt : cid'.toNat < nc.toNat := by dsimp only [cid']; omega
                            have hcid_eq : cid.toNat = cid'.toNat + 1 := by dsimp only [cid']; omega
                            refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
                              (fun st mj => FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
                                (DefK6Inv scr0 → DefK6FlagsClean st.2) ∧
                                (DefK6Inv scr0 →
                                  scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
                                  CorePhase3Sem scr0 st.2 cid'.toNat) ∧
                                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj) ?_ ?_
                            · rintro _ ⟨chg_k, scrk⟩ mk ⟨hikk, hclk, hsemk, hmk⟩
                              dsimp only at hikk hclk hsemk hmk
                              rw [Blocks.get_here]
                              exact hLc (chg_k, cid', scrk) mk (by dsimp only [cid']; omega)
                                ⟨by dsimp only [cid']; omega, hikk, hclk, hsemk, hmk⟩
                            · intro _ hJc
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  let cmeta :=
                                    scrc[4224 + 33 * mv.toNat + (cid.toNat - 1)]'(by omega)
                                  let off := scrc[4224 + 29 * mv.toNat + (cid.toNat - 1)]'(by omega)
                                  let sz := cmeta &&& 0xFFFF#32
                                  have hsz_le : sz.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
                                  have hcl := fidCoreInv_clause_ok hmv_n hnc_n hikc hcid'_lt
                                  rw [hac_n] at hcl
                                  have hco_eq :
                                      scrc[4224 + 29 * mv.toNat + cid'.toNat]?.getD 0#32 = off := by
                                    rw [fa2_list_getElem?_getD_eq (by omega)]
                                    dsimp only [off, cid']; simp only [hcid1]
                                  have hcm_eq :
                                      scrc[4224 + 33 * mv.toNat + cid'.toNat]?.getD 0#32 =
                                      cmeta := by
                                    rw [fa2_list_getElem?_getD_eq (by omega)]
                                    dsimp only [cmeta, cid']; simp only [hcid1]
                                  rw [hco_eq, hcm_eq] at hcl
                                  have hoff_0 : off.toNat = dk6Off scr0 cid'.toNat := by
                                    dsimp only [dk6Off]
                                    rw [hmv_n, ← hikc.2.2.1 (4224 + 29 * mv.toNat + cid'.toNat)
                                      (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)), hco_eq]
                                  have hsz_0 : sz.toNat = dk6Sz scr0 cid'.toNat := by
                                    dsimp only [sz, dk6Sz, dk6Meta]
                                    rw [hmv_n, ← (hikc.2.2.2 cid'.toNat hcid'_lt).1, hcm_eq]
                                  have hlrn_0 :
                                      (cmeta &&& 0x40000000#32) ≠ 0#32 ↔
                                      dk6IsLrn scr0 cid'.toNat := by
                                    dsimp only [dk6IsLrn, dk6Meta]
                                    rw [hmv_n, ← (hikc.2.2.2 cid'.toNat hcid'_lt).2, hcm_eq]
                                  exact core_phase3_clause_wp hmv_n hnc_n hmv_lo' hmv_hi' hnc_le
                                    hnv_le0 hfit' hlt_cap hcid'_lt hsz_le hcl.1 hoff_0 hsz_0 hlrn_0
                                    hcl.2 hikc hclc (fun hi hinc => hcid_eq ▸ hsemc hi hinc) hmc
                                    (fun ch scr' m' h1 h2 h3 h4 =>
                                      hJc (ch, scr') m' ⟨h1, h2, h3, h4⟩)
                                · ftactic =>
                                  refine hJc (chg_c, scrc) mc ⟨hikc, hclc, fun hi hinc => ?_, hmc⟩
                                  have ⟨hunsat, hcls⟩ := hcid_eq ▸ hsemc hi hinc
                                  refine ⟨hunsat, fun c hc1 hc2 hcore => ?_⟩
                                  by_cases hceq : c = cid'.toNat
                                  · subst hceq; exfalso
                                    have hnot_core :
                                      (scrc[4224 + 33 * mv.toNat + (cid.toNat - 1)]'(by omega) &&&
                                        2147483648#32) = 0#32 := by assumption
                                    have hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
                                      rw [hikc.2.2.1 fkhMaxV (by unfold fkhMaxV; omega)
                                        (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
                                    dsimp only [dk6IsCore, dk6Meta] at hcore
                                    rw [hmv_c, List.getElem?_eq_getElem (by omega),
                                      Option.getD_some] at hcore
                                    have heq_m :
                                      scrc[4224 + 33 * mv.toNat + cid'.toNat]'(by omega) =
                                        scrc[4224 + 33 * mv.toNat +
                                          (cid.toNat - 1)]'(by omega) := by
                                      dsimp only [cid']; simp only [hcid1]
                                    rw [heq_m] at hcore; exact hcore hnot_core
                                  · exact hcls c (by omega) hc2 hcore
                          · ftactic =>
                            have hcid0 : cid.toNat = 0 := by change ¬ 0 < cid.toNat at hc; omega
                            exact hLp (pass + 1#32, chg_c, scrc) mc
                              (by dsimp only; cases chg_c <;> simp [hchg_t, hp1] <;> omega)
                              ⟨by dsimp only; rw [hp1]; omega, hikc, hclc, fun hi hinc =>
                                ⟨fun β hβ => (hsemc hi hinc).1 β
                                  (fun c hc => hβ c (by rw [← hnc_n]; exact hc)),
                                  fun _ => hcid0 ▸ hsemc hi hinc⟩,
                                fun h0 => by dsimp only at h0; rw [hp1] at h0; omega, hmc⟩
                    · ftactic =>
                      exact hfin (Or.inr (by change ¬ pass.toNat < nc.toNat at hc; omega))
                    · ftactic =>
                      exact hfin (Or.inl (by
                        change chg = false; cases chg <;> first | rfl | contradiction))
              · intro _ hJ2
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    let inc := scrl[4199]'(by omega)
                    have hinc_lt : inc.toNat < nc.toNat := hc
                    have hinc_0 : scr0[fkhIncons]?.getD 0xFFFFFFFF#32 = inc := by
                      have h1 := hikl.2.2.1 fkhIncons (by unfold fkhIncons; omega)
                        (Or.inl (by unfold fkhIncons; omega))
                      dsimp only [inc, fkhIncons] at h1 ⊢
                      rw [← h1, List.getElem?_eq_getElem (by omega), Option.getD_some]
                    refine wp_while_state1 (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
                      (fun st => nv.toNat - st.1.toNat)
                      (fun st ma => st.1.toNat ≤ nv.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) ma) ?_ ?_
                    · intro _ hLa
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hLa (0#32, scrl) ml ⟨Nat.zero_le _, hikl, hml⟩
                    · rintro _ ⟨j, scra⟩ ma ⟨hj_le, hika, hma⟩ hLa
                      dsimp only at hj_le hika hma hLa
                      rw [Blocks.get_here]
                      have hla : scra.length = scr0.length := hika.2.1
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hj_lt : j.toNat < nv.toNat := hc
                          have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
                            fa2_bv32_add1_toNat (by omega)
                          have hstep := core_step_flags (v := j.toNat) hmv_n hika (by omega) rfl
                            (by assumption) (by assumption)
                          exact hLa (j + 1#32, _) _ (by dsimp only; rw [hj1]; omega)
                            ⟨by dsimp only; rw [hj1]; omega, hstep⟩
                        · ftactic =>
                          let scrb := scra.set (4224 + 33 * mv.toNat + inc.toNat)
                            (scra[4224 + 33 * mv.toNat + inc.toNat]'(by omega) ||| 2147483648#32)
                          have hstep_b0 := core_step_meta_or hmv_n hnc_le hika hinc_lt rfl
                            (by omega) (by assumption) (by assumption)
                          have hpk_b : ∀ (x : List (BitVec 32)), x = scrb →
                              FidCoreInv scr0 mv.toNat nc.toNat x →
                              FidCoreInv scr0 mv.toNat nc.toNat scrb := fun x hx h1 => hx ▸ h1
                          have hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb :=
                            hpk_b _ (by assumption) hstep_b0.1
                          have hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) _ :=
                            (by assumption : _ = scrb) ▸ hstep_b0.2
                          have hinc_core_b' : dk6IsCore scrb inc.toNat := by
                            have hmv_a : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
                              rw [hika.2.2.1 fkhMaxV (by unfold fkhMaxV; omega)
                                (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
                            have hmv_s : ∀ val,
                                ((scra.set (4224 + 33 * mv.toNat + inc.toNat) val)[fkhMaxV]?.getD
                                  0#32).toNat = mv.toNat := fun _ => by
                              rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_a]
                            dsimp only [dk6IsCore, dk6Meta, scrb]
                            rw [hmv_s, List.getElem?_set_self (by omega), Option.getD_some]
                            exact bv32_or_core_ne0 _
                          refine wp_join0 (fun mm =>
                              ∃ scrm, FidCoreInv scr0 mv.toNat nc.toNat scrm ∧
                              (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
                                CoreTraceSem scr0 scrm (scr0[fkhTrlEnd]?.getD 0#32).toNat) ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm) ?_ ?_
                          · rintro _ mm ⟨scrm, hikm, hsemm, hmm⟩
                            rw [Blocks.get_here]
                            have hlm : scrm.length = scr0.length := hikm.2.1
                            have hte_eq : scrm[4197]'(by omega) = scr0[fkhTrlEnd]?.getD 0#32 := by
                              have h1 := hikm.2.2.1 fkhTrlEnd (by unfold fkhTrlEnd; omega)
                                (Or.inl (by unfold fkhTrlEnd; omega))
                              dsimp only [fkhTrlEnd] at h1 ⊢
                              rw [← h1, List.getElem?_eq_getElem (by omega), Option.getD_some]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state_pure (α := BitVec 32) (fun ti => (ti, ()))
                                  (fun ti => ti.toNat ≤ mv.toNat ∧
                                    (DefK6Inv scr0 →
                                      ti.toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat)) ?_ ?_
                                · rintro _ ti0 ⟨hti0, hti0_eq⟩
                                  rw [Blocks.get_here]
                                  exact core_phase2_trace_wp hmv_n hnc_n hnv_n hac_n hmv_lo' hmv_hi'
                                    hnc_le hnv_le hfit' hlt_cap hti0 hikm
                                    (fun hi hinc => ⟨hti0_eq hi, hti0_eq hi ▸ hsemm hi hinc⟩) hmm
                                    (fun x scrf mf h1 h2 h3 h4 =>
                                      hJ2 (x, scrf) mf ⟨h1, fun _ => h2, h3, h4⟩)
                                · intro _ hJti
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      refine ⟨Nat.le_refl _, fun hinv0 => by
                                        exfalso
                                        have hte_le := hinv0.2.2.2.2.1.1
                                        have hgt : mv.toNat < (scrm[4197]'(by omega)).toNat := hc
                                        rw [hte_eq] at hgt; rw [hnv_n] at hte_le; omega⟩
                                    · ftactic =>
                                      exact ⟨Nat.le_of_not_lt hc, fun _ => by rw [hte_eq]⟩
                          · intro _ hJm
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hcl := fidCoreInv_clause_ok hmv_n hnc_n hikb hinc_lt
                                rw [hac_n] at hcl
                                have hlb : scrb.length = scr0.length := hikb.2.1
                                let off_i := scrb[4224 + 29 * mv.toNat + inc.toNat]'(by omega)
                                let meta_i := scrb[4224 + 33 * mv.toNat + inc.toNat]'(by omega)
                                let sz_i := meta_i &&& 0xFFFF#32
                                have hszi_le : sz_i.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
                                have hszi_bnd : off_i.toNat + sz_i.toNat ≤ acap.toNat := by
                                  have h1 := hcl.1
                                  rwa [fa2_list_getElem?_getD_eq (by omega),
                                    fa2_list_getElem?_getD_eq (by omega)] at h1
                                have hoff_i_0 : off_i.toNat = dk6Off scr0 inc.toNat := by
                                  dsimp only [off_i, dk6Off]
                                  rw [hmv_n, ← hikb.2.2.1 (4224 + 29 * mv.toNat + inc.toNat)
                                    (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
                                    List.getElem?_eq_getElem (by omega), Option.getD_some]
                                have hsz_i_0 : sz_i.toNat = dk6Sz scr0 inc.toNat := by
                                  dsimp only [sz_i, meta_i, dk6Sz, dk6Meta]
                                  rw [hmv_n, ← (hikb.2.2.2 inc.toNat hinc_lt).1,
                                    List.getElem?_eq_getElem (by omega), Option.getD_some]
                                exact core_inc_mark_wp hmv_n hmv_lo' hmv_hi' hnv_le hfit' hlt_cap
                                  hszi_le hszi_bnd hikb hmb
                                  (fun scr' m' h1 hcore' hmk' h2 => hJm m' ⟨scr', h1, fun hi hinc =>
                                    core_base_trace_sem hmv_n hnc_n hnv_n hinc_0 hi hinc
                                      ((hcore' inc.toNat hinc_lt).mpr hinc_core_b')
                                      (fun k hk => by
                                        have h1' := hmk' k
                                          (by change k < sz_i.toNat; rw [hsz_i_0]; exact hk)
                                        dsimp only [dk6Lit] at h1' ⊢
                                        rwa [hmv_n, ← hoff_i_0]), h2⟩)
                              · ftactic =>
                                refine ⟨scrb, hikb, fun hinv0 hinc => by
                                  exfalso
                                  have hcl := fidCoreInv_clause_ok hmv_n hnc_n hikb hinc_lt
                                  rw [hac_n] at hcl
                                  have hlb : scrb.length = scr0.length := hikb.2.1
                                  have h1 := hcl.1
                                  rw [fa2_list_getElem?_getD_eq (by omega),
                                    fa2_list_getElem?_getD_eq (by omega)] at h1
                                  have hnot :
                                    ¬ ((scrb[4224 + 29 * mv.toNat + inc.toNat]'(by omega)).toNat +
                                      (scrb[4224 + 33 * mv.toNat + inc.toNat]'(by omega) &&&
                                        65535#32).toNat) % 2 ^ 32 ≤ acap.toNat := hc
                                  rw [Nat.mod_eq_of_lt (by omega)] at hnot
                                  exact hnot h1, hmb⟩
                  · ftactic =>
                    refine hJ2 (i, scrl) ml ⟨hikl, hclean_l, fun hinv0 hinc => by
                      exfalso
                      have hinc_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hinc).1
                      rw [hnc_n] at hinc_lt
                      have hge : nc.toNat ≤ (scrl[4199]'(by omega)).toNat := by
                        change ¬ (scrl[4199]'(by omega)).toNat < nc.toNat at hc; omega
                      have h1 := hikl.2.2.1 fkhIncons (by unfold fkhIncons; omega)
                        (Or.inl (by unfold fkhIncons; omega))
                      dsimp only [fkhIncons] at h1 hinc_lt
                      rw [← h1, List.getElem?_eq_getElem (by omega), Option.getD_some] at hinc_lt
                      omega, hml⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
