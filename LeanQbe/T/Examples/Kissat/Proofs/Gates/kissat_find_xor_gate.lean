/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_xor_gate
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.XorHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_find_xor_gate`
(`Proofs.Gates.kissat_find_xor_gate`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Gates
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

private def m7XorPosStepExpr (hp pScr : Val i64) (pl i0 k etgt pmask j : Val i32)
    (cj : Val i32) (lpLbl : Cont [i32, i32]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun _Js =>
    Blocks.cons (fun p =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var j, Arg.imm 1, ()) } fun p_44 =>
    Expr.jump lpLbl (Arg.var p.fst, Arg.var p_44.fst, ()))
    Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var j, Arg.var i0, ()) } fun p_44 =>
    Expr.jnz (Arg.var p_44.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var cj, Arg.imm 2147483648, ()) }
    fun p_45 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var p_45.fst, Arg.imm 0, ()) }
    fun p_46 =>
    Expr.jnz (Arg.var p_46.fst) (Expr.call (as := [i64, i32, i32, i32]) (bs := [i32])
    "kissat_xor_gate_pattern" (Arg.var hp, Arg.var pl, Arg.var cj, Arg.var k, ()) fun p =>
    Expr.group (sig := [[i32]]) (fun _Js_6 =>
    Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ult i32, args := (Arg.var p.fst, Arg.imm 16, ()) }
    fun p_47 =>
    Expr.jnz (Arg.var p_47.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var etgt, Arg.var p.fst, ()) }
    fun p_48 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p_48.fst, Arg.imm 1, ()) }
    fun p_49 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var p_49.fst, Arg.imm 0, ()) }
    fun p_50 =>
    Expr.jnz (Arg.var p_50.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var pmask, Arg.var p.fst, ()) }
    fun p_51 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var p_51.fst, Arg.imm 1, ()) }
    fun p_52 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var p_52.fst, Arg.imm 0, ()) }
    fun p_53 =>
    Expr.jnz (Arg.var p_53.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.imm 1, Arg.var p.fst, ()) }
    fun p_54 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var pmask, Arg.var p_54.fst, ()) }
    fun p_55 =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.imm 1060, Arg.var p.fst, ()) }
    fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p.fst, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p.fst, ()) }
    fun p =>
    Expr.store (Arg.var j) (Arg.var p.fst) (Expr.jump Js.fst (Arg.var p_55.fst, ())))
    (Expr.jump Js.fst (Arg.var pmask, ()))) (Expr.jump Js.fst (Arg.var pmask, ())))
    (Expr.jump Js.fst (Arg.var pmask, ()))) (Expr.jump Js.fst (Arg.var pmask, ())))
    (Expr.jump Js.fst (Arg.var pmask, ()))

private def m7XorPosScanExpr (hp pScr pLm : Val i64) (np nn pl nl i0 k etgt otgt : Val i32)
    (onRejectLbl : Cont []) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]]) (fun Js_5 =>
    Blocks.cons (fun p_38 =>
    Expr.group (sig := [[]]) (fun _Js_6 =>
    Blocks.cons (fun _p_39 =>
    Expr.group (sig := [[i32]]) (fun _Js_7 =>
    Blocks.cons (fun p =>
    m7XorLmClearExpr pScr pLm k
      (Expr.let_
        { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var p_38.fst, Arg.var etgt, ()) }
        fun p_42 =>
        Expr.jnz (Arg.var p_42.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var p.fst, Arg.var otgt, ()) }
            fun p =>
            Expr.jnz (Arg.var p.fst)
              (m7XorCommitExpr pScr k etgt otgt)
              (Expr.jump onRejectLbl ()))
          (Expr.jump onRejectLbl ())))
    Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var p_38.fst, Arg.var etgt, ()) }
    fun p_40 =>
    Expr.jnz (Arg.var p_40.fst)
      (m7XorNegScanExpr hp pScr nn nl k otgt (fun x => Expr.jump Js.fst (Arg.var x, ())))
      (Expr.jump Js.fst (Arg.imm 0, ())))
    Blocks.nil) fun Js =>
    Expr.let_
    { sig := [i32, i32], code := OpCode.ult i32, args := (Arg.var p_38.snd.fst, Arg.var np, ()) }
    fun p_39 =>
    Expr.jnz (Arg.var p_39.fst) (Expr.let_
    { sig := [i32, i32], code := OpCode.ne i32, args := (Arg.var p_38.fst, Arg.var etgt, ()) }
    fun p_40 =>
    Expr.jnz (Arg.var p_40.fst) (Expr.let_
    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.snd.fst, ()) } fun p_41 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_41.fst, Arg.imm 4, ()) }
    fun p_42 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p_42.fst, ()) }
    fun p_43 =>
    Expr.load i32 (Arg.var p_43.fst) fun ld =>
      m7XorPosStepExpr hp pScr pl i0 k etgt p_38.fst p_38.snd.fst ld Js_5.fst)
    (Expr.jump Js.fst ())) (Expr.jump Js.fst ()))
    Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 1, Arg.imm 0, ())

private def m7XorBreakExpr (hp pScr pLm : Val i64) (np nn pl nl i0 k : Val i32)
    (onDoneLbl : Cont []) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32]]) (fun _Js_3 =>
    Blocks.cons (fun p_33 =>
    Expr.group (sig := [[i32]]) (fun _Js_4 =>
    Blocks.cons (fun p_34 =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1060, ()) } fun p_35 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_35.fst, Arg.imm 4, ()) }
    fun p_36 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pScr, Arg.var p_36.fst, ()) }
    fun p_37 =>
    Expr.store (Arg.var i0) (Arg.var p_37.fst)
      (m7XorPosScanExpr hp pScr pLm np nn pl nl i0 k p_33.fst p_34.fst onDoneLbl))
    Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var k, Arg.imm 2, ()) }
    fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 6, ()))
    (Expr.group (sig := [[i32]]) (fun _Js_4 =>
    Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var k, Arg.imm 3, ()) }
    fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 150, ()))
      (Expr.jump Js.fst (Arg.imm 27030, ()))))
    Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var k, Arg.imm 2, ()) }
    fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 9, ()))
    (Expr.group (sig := [[i32]]) (fun _Js_3 =>
    Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.eq i32, args := (Arg.var k, Arg.imm 3, ()) }
    fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 105, ()))
      (Expr.jump Js.fst (Arg.imm 38505, ())))

private theorem m7_xor_pos_step_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lmc : List (BitVec 8)) (scr0 scrc scrp : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop)
    (np pl i0 k_b etgt pmask j cj : BitVec 32)
    (mp : Mem 64) (Q : Post [.bool]) (X : XPost) (lpLbl : Cont [i32, i32])
    (hXorPat : ∀ (cr : BitVec 32) (scr_c : List (BitVec 32)) (m_c : Mem 64)
      (Qc : Post [i32]) (Xc : XPost),
      (∃ i < np.toNat, cr = scr0[i]?.getD 0#32) →
      (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
      ScrFrame scr0 scr_c 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Qc (pat, ()) m_c) →
      Γ "kissat_xor_gate_pattern" [i64, i32, i32, i32] [i32] (hp, pl, cr, k_b, ()) m_c Qc Xc)
    (h1096 : 1096 ≤ scr0.length) (hf_c : ScrFrame scr0 scrc 1024 1096)
    (hf_p : ScrFrame scrc scrp 1060 1076)
    (_hnp512 : np.toNat ≤ 512)
    (hj_lt : j.toNat < np.toNat) (hcj_orig : cj = scr0[j.toNat]?.getD 0#32)
    (hp_ok : ∀ i < np.toNat, GateEntryOk ar nv (scr0[i]?.getD 0#32))
    (hpm_ok : XorMaskEntriesOk scrp 1060 np.toNat pmask)
    (hmp : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrp ⋆ R) mp)
    (hlp : ∀ (pm' : BitVec 32) (scr_k : List (BitVec 32)) (mp' : Mem 64),
      ScrFrame scrc scr_k 1060 1076 → XorMaskEntriesOk scr_k 1060 np.toNat pm' →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_k ⋆ R) mp' →
      lpLbl (pm', j + 1#32, ()) mp') :
    wp Γ Q X (m7XorPosStepExpr hp h.scratch_buf pl i0 k_b etgt pmask j cj lpLbl) mp := by
  have hscrp_len : 1096 ≤ scrp.length := by rw [hf_p.1, hf_c.1]; exact h1096
  unfold m7XorPosStepExpr
  refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
    (fun pm' mp' =>
      ∃ scr_k : List (BitVec 32),
        ScrFrame scrc scr_k 1060 1076 ∧ XorMaskEntriesOk scr_k 1060 np.toNat pm' ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_k ⋆ R) mp')
    ?_ ?_
  · rintro _ pm' mp' ⟨scr_k, h1, h2, h3⟩
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps
      ftactic => exact hlp pm' scr_k mp' h1 h2 h3
  · intro _ hJpm
    sym =>
      fsteps_nogrp
      · ftactic => (
          have hcj_nb : (cj &&& 0x80000000#32) = 0#32 := by assumption
          have hcl : GateClauseOk ar nv cj.toNat := by
            have hent := hp_ok j.toNat hj_lt
            rw [← hcj_orig] at hent
            exact gateEntryOk_clause hent hcj_nb
          refine wp_call_of_spec _ _
            (hXorPat cj scrp mp _ X ⟨j.toNat, hj_lt, hcj_orig⟩ hcj_nb hcl
              (scrFrame_trans hf_c (scrFrame_weaken (by omega) (by omega) hf_p)) hmp ?_)
          intro pat hpat
          refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
            (fun pm' mp' =>
              ∃ scr_k : List (BitVec 32),
                ScrFrame scrc scr_k 1060 1076 ∧ XorMaskEntriesOk scr_k 1060 np.toNat pm' ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
                  array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_k ⋆ R) mp')
            ?_ ?_
          · rintro _ pm' mp' hst
            rw [Blocks.get_here]; dsimp only
            simp only [wp_jump]
            exact hJpm pm' mp' hst
          · intro _ hJp1
            sym =>
              fsteps_nogrp
              · ftactic => (
                  have hpat_lt : pat.toNat < 16 := by assumption
                  have h1060_eq : (1060#32 + pat).toNat = 1060 + pat.toNat := by
                    rw [BitVec.toNat_add, show (1060#32 : BitVec 32).toNat = 1060 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hsh : (1 : BitVec 32) <<< (pat.toNat % 32) = 1#32 <<< pat := by
                    change 1#32 <<< (pat.toNat % 32) = 1#32 <<< pat.toNat
                    rw [Nat.mod_eq_of_lt (by omega)]
                  have hpm_s := xorMaskEntriesOk_set hpm_ok (by omega) hpat_lt hj_lt
                  refine ⟨_, ?_, ?_, by simp only [sep_assoc]; assumption⟩
                  · subst_vars
                    exact scrFrame_set_trans hf_p (by omega) (by omega)
                  · subst_vars
                    rw [show scrp.set _ j = scrp.set (1060 + pat.toNat) j from
                      congrArg (fun x => scrp.set x j) (by omega), hsh]
                    exact hpm_s)
              · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩
              · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩
              · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩)
      · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩
      · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩

private theorem m7_xor_pos_scan_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm0 lmc : List (BitVec 8))
    (scr0 scrc scr_init : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop)
    (np nn pl nl i0 k_b full_pm full_nm : BitVec 32) (m0 : Mem 64)
    (Q : Post [.bool]) (X : XPost) (onRejectLbl : Cont [])
    (hXorPat : ∀ (v_lit cr : BitVec 32) (lm_c : List (BitVec 8)) (scr_c : List (BitVec 32))
      (m_c : Mem 64) (Qc : Post [i32]) (Xc : XPost),
      ((∃ i < np.toNat, cr = scr0[i]?.getD 0#32) ∨
        (∃ j < nn.toNat, cr = scr0[512 + j]?.getD 0#32)) →
      (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
      lm_c.length = lm0.length → ScrFrame scr0 scr_c 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm_c ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Qc (pat, ()) m_c) →
      Γ "kissat_xor_gate_pattern" [i64, i32, i32, i32] [i32] (hp, v_lit, cr, k_b, ()) m_c Qc Xc)
    (hlm0 : 2 * nv ≤ lm0.length) (hlmc : lmc.length = lm0.length)
    (h1096 : 1096 ≤ scr0.length) (hf_c : ScrFrame scr0 scrc 1024 1096)
    (hf_init : ScrFrame scrc scr_init 1060 1076)
    (hnp512 : np.toNat ≤ 512) (hnn512 : nn.toNat ≤ 512)
    (hk2 : 2 ≤ k_b.toNat) (hk4 : k_b.toNat ≤ 4)
    (hp_ok : ∀ i < np.toNat, GateEntryOk ar nv (scr0[i]?.getD 0#32))
    (hn_ok : ∀ j < nn.toNat, GateEntryOk ar nv (scr0[512 + j]?.getD 0#32))
    (hpm0 : XorMaskEntriesOk scr_init 1060 np.toNat 1#32)
    (h1092_bd : ∀ j < k_b.toNat, (scrc[1092 + j]?.getD 0#32).toNat < 2 * nv)
    (hnz_c : ∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
      ∃ j < k_b.toNat, y = (scrc[1092 + j]?.getD 0#32).toNat ∨
        y = ((scrc[1092 + j]?.getD 0#32) ^^^ 1#32).toNat)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_init ⋆ R) m0)
    (honReject : ∀ (lmf : List (BitVec 8)) (scrf : List (BitVec 32)) (mf : Mem 64),
      lmf.length = lm0.length → LitMarkClear lmf → ScrFrame scr0 scrf 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmf ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf →
      onRejectLbl () mf)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm0.length → LitMarkClear lm' → ScrFrame scr0 scr' 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7XorPosScanExpr hp h.scratch_buf h.lit_mark
      np nn pl nl i0 k_b full_pm full_nm onRejectLbl) m0 := by
  unfold m7XorPosScanExpr
  refine wp_loop_group (ts := [i32, i32])
    (fun remp (pmask, j, ()) mp =>
      ∃ scrp : List (BitVec 32),
        j.toNat ≤ np.toNat ∧ remp = np.toNat - j.toNat ∧
        ScrFrame scrc scrp 1060 1076 ∧ XorMaskEntriesOk scrp 1060 np.toNat pmask ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrp ⋆ R) mp)
    ?_ ?_
  · rintro Lp remp ⟨pmask, j, ⟨⟩⟩ mp hLp ⟨scrp, hj_le, rfl, hf_p, hpm_ok, hmp⟩
    have hscrp_len : 1096 ≤ scrp.length := by rw [hf_p.1, hf_c.1]; exact h1096
    refine wp_join_group (ts := [])
      (fun _ mp' =>
        ∃ scrp' : List (BitVec 32),
          ScrFrame scrc scrp' 1060 1076 ∧ XorMaskEntriesOk scrp' 1060 np.toNat pmask ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
            array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrp' ⋆ R) mp')
      ?_ ?_
    · rintro _ ⟨⟩ mp' ⟨scrp', hf_p', hpm_ok', hmp'⟩
      rw [Blocks.get_here]
      have hfp0 : ScrFrame scr0 scrp' 1024 1096 :=
        scrFrame_trans hf_c (scrFrame_weaken (by omega) (by omega) hf_p')
      have hscrp'_len : 1096 ≤ scrp'.length := by rw [hfp0.1]; exact h1096
      have h1092_p' : ∀ t < k_b.toNat, (scrp'[1092 + t]?.getD 0#32).toNat < 2 * nv := by
        intro t ht
        rw [hf_p'.2 (1092 + t) (by rw [hf_c.1]; omega) (Or.inr (by omega))]
        exact h1092_bd t ht
      have hnz_p' : ∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
          ∃ t < k_b.toNat, y = (scrp'[1092 + t]?.getD 0#32).toNat ∨
            y = ((scrp'[1092 + t]?.getD 0#32) ^^^ 1#32).toNat := by
        intro y hy hyn
        obtain ⟨jj, hjj, hyeq⟩ := hnz_c y hy hyn; refine ⟨jj, hjj, ?_⟩
        rwa [hf_p'.2 (1092 + jj) (by rw [hf_c.1]; omega) (Or.inr (by omega))]
      refine wp_join_state (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
        (fun nmask' mv =>
          ∃ scr_v : List (BitVec 32),
            ScrFrame scr0 scr_v 1024 1096 ∧
            (∀ t < k_b.toNat, (scr_v[1092 + t]?.getD 0#32).toNat < 2 * nv) ∧
            (∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
              ∃ t < k_b.toNat, y = (scr_v[1092 + t]?.getD 0#32).toNat ∨
                y = ((scr_v[1092 + t]?.getD 0#32) ^^^ 1#32).toNat) ∧
            (∀ t < 16, (pmask &&& (1#32 <<< t)) ≠ 0#32 →
              (scr_v[1060 + t]?.getD 0#32).toNat < np.toNat) ∧
            XorMaskEntriesOk scr_v 1076 nn.toNat nmask' ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
              array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scr_v ⋆ R) mv)
        ?_ ?_
      · rintro _ nmask' mv ⟨scr_v, hf_v, h1092_v, hnz_v, hpm_bd_v, hnm_ok_v, hmv⟩
        rw [Blocks.get_here]; dsimp only
        refine m7_xor_clean_lm_wp Γ hp h ar vals lm0 lmc scr_v nv R k_b mv Q X _
          hlm0 hlmc (by rw [hf_v.1]; exact h1096) hk4 h1092_v hnz_v hmv ?_
        intro lm_cl m_cl hlm_cl hclr_cl hm_cl
        sym =>
          fsteps_nogrp
          · ftactic => (
              have hpm_f : pmask = full_pm := by assumption
              have hnm_f : nmask' = full_nm := by assumption
              refine m7_xor_commit_wp Γ hp h ar vals lm_cl scr0 scr_v R k_b full_pm full_nm
                m_cl Q X h1096 hf_v (by omega) hk4
                (fun b hb hbit => Nat.lt_of_lt_of_le
                  (hpm_bd_v b hb (by rw [hpm_f]; exact hbit)) hnp512)
                (fun b hb hbit => Nat.lt_of_lt_of_le
                  (hnm_ok_v.2 b hb (by rw [hnm_f]; exact hbit)) hnn512)
                hm_cl (fun ok scr' m' hf' hm' =>
                  hQ ok lm_cl scr' m' hlm_cl hclr_cl hf' hm'))
          · ftactic => exact honReject lm_cl scr_v m_cl hlm_cl hclr_cl hf_v hm_cl
          · ftactic => exact honReject lm_cl scr_v m_cl hlm_cl hclr_cl hf_v hm_cl
      · intro _ hJ60
        sym =>
          fsteps_nogrp
          · ftactic => (
              refine m7_xor_neg_scan_wp Γ hp h ar vals lmc scr0 scrp' nv R nn nl k_b full_nm
                mp' Q X _
                (fun cr sc mc Qc Xc hex hnb hcl hfc hmc hQc =>
                  hXorPat nl cr lmc sc mc Qc Xc (Or.inr hex) hnb hcl hlmc hfc hmc hQc)
                h1096 hfp0 hnn512 hn_ok hmp' ?_
              intro nmask scrn mn hfn hnm_ok hmn
              have hf_n0 : ScrFrame scr0 scrn 1024 1096 :=
                scrFrame_trans hfp0 (scrFrame_weaken (by omega) (by omega) hfn)
              have h1092_n : ∀ t < k_b.toNat, (scrn[1092 + t]?.getD 0#32).toNat < 2 * nv := by
                intro t ht
                rw [hfn.2 (1092 + t) (by rw [hfp0.1]; omega) (Or.inr (by omega))]
                exact h1092_p' t ht
              have hnz_n : ∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
                  ∃ t < k_b.toNat, y = (scrn[1092 + t]?.getD 0#32).toNat ∨
                    y = ((scrn[1092 + t]?.getD 0#32) ^^^ 1#32).toNat := by
                intro y hy hyn
                obtain ⟨jj, hjj, hyeq⟩ := hnz_p' y hy hyn; refine ⟨jj, hjj, ?_⟩
                rwa [hfn.2 (1092 + jj) (by rw [hfp0.1]; omega) (Or.inr (by omega))]
              have hpm_bd_n : ∀ t < 16, (pmask &&& (1#32 <<< t)) ≠ 0#32 →
                  (scrn[1060 + t]?.getD 0#32).toNat < np.toNat := by
                intro t ht hb
                rw [hfn.2 (1060 + t) (by rw [hfp0.1]; omega) (Or.inl (by omega))]
                exact hpm_ok'.2 t ht hb
              simp only [wp_jump]
              exact hJ60 nmask mn ⟨scrn, hf_n0, h1092_n, hnz_n, hpm_bd_n, hnm_ok, hmn⟩)
          · ftactic => (
              exact ⟨scrp', hfp0, h1092_p', hnz_p', hpm_ok'.2, xorMaskEntriesOk_zero _ _ _, hmp'⟩)
    · intro _ hJex1
      sym =>
        fsteps_nogrp
        · ftactic => (
            have hj_lt : j.toNat < np.toNat := by assumption
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hj_sc : j.toNat < scrp.length := by omega
            let cj := scrp[j.toNat]'hj_sc
            have hcj_orig : cj = scr0[j.toNat]?.getD 0#32 := by
              have hfp0 : ScrFrame scr0 scrp 1024 1096 :=
                scrFrame_trans hf_c (scrFrame_weaken (by omega) (by omega) hf_p)
              have hg := hfp0.2 j.toNat (by omega) (Or.inl (by omega))
              rw [List.getElem?_eq_getElem hj_sc] at hg
              rw [← hg, Option.getD_some]
            refine m7_xor_pos_step_wp Γ hp h ar vals lmc scr0 scrc scrp nv R np pl i0 k_b
              full_pm pmask j cj mp Q X _
              (fun cr sc mc Qc Xc hex hnb hcl hfc hmc hQc =>
                hXorPat pl cr lmc sc mc Qc Xc (Or.inl hex) hnb hcl hlmc hfc hmc hQc)
              h1096 hf_c hf_p hnp512 hj_lt hcj_orig hp_ok hpm_ok hmp ?_
            intro pm' scr_k mp' h1 h2 h3
            exact hLp (np.toNat - (j + 1#32).toNat) (pm', j + 1#32, ()) mp' (by omega)
              ⟨scr_k, by omega, rfl, h1, h2, h3⟩)
        · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩
        · ftactic => exact ⟨scrp, hf_p, hpm_ok, hmp⟩
  · intro Lp hLp
    simp only [wp_jump]
    exact hLp np.toNat (1#32, 0#32, ()) m0
      ⟨scr_init, Nat.zero_le _, by simp, hf_init, hpm0, hm0⟩

private theorem m7_xor_break_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm0 lmc : List (BitVec 8))
    (scr0 scrc : List (BitVec 32)) (nv : Nat) (R : Mem 64 → Prop)
    (np nn pl nl i0 k_b : BitVec 32) (mc : Mem 64)
    (Q : Post [.bool]) (X : XPost) (onDoneLbl : Cont [])
    (hXorPat : ∀ (v_lit cr : BitVec 32) (lm_c : List (BitVec 8)) (scr_c : List (BitVec 32))
      (m_c : Mem 64) (Qc : Post [i32]) (Xc : XPost),
      ((∃ i < np.toNat, cr = scr0[i]?.getD 0#32) ∨
        (∃ j < nn.toNat, cr = scr0[512 + j]?.getD 0#32)) →
      (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
      lm_c.length = lm0.length → ScrFrame scr0 scr_c 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm_c ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Qc (pat, ()) m_c) →
      Γ "kissat_xor_gate_pattern" [i64, i32, i32, i32] [i32] (hp, v_lit, cr, k_b, ()) m_c Qc Xc)
    (hlm0 : 2 * nv ≤ lm0.length) (hlmc : lmc.length = lm0.length)
    (h1096 : 1096 ≤ scr0.length) (hf_c : ScrFrame scr0 scrc 1024 1096)
    (hnp512 : np.toNat ≤ 512) (hnn512 : nn.toNat ≤ 512)
    (hi0_lt : i0.toNat < np.toNat) (hk2 : 2 ≤ k_b.toNat) (hk4 : k_b.toNat ≤ 4)
    (hp_ok : ∀ i < np.toNat, GateEntryOk ar nv (scr0[i]?.getD 0#32))
    (hn_ok : ∀ j < nn.toNat, GateEntryOk ar nv (scr0[512 + j]?.getD 0#32))
    (h1092_bd : ∀ j < k_b.toNat, (scrc[1092 + j]?.getD 0#32).toNat < 2 * nv)
    (hnz_c : ∀ y < lmc.length, lmc[y]?.getD 0#8 ≠ 0#8 →
      ∃ j < k_b.toNat, y = (scrc[1092 + j]?.getD 0#32).toNat ∨
        y = ((scrc[1092 + j]?.getD 0#32) ^^^ 1#32).toNat)
    (hmc : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lmc ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
    (honDone : ∀ (lmf : List (BitVec 8)) (scrf : List (BitVec 32)) (mf : Mem 64),
      lmf.length = lm0.length → LitMarkClear lmf → ScrFrame scr0 scrf 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lmf ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf →
      onDoneLbl () mf)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm0.length → LitMarkClear lm' → ScrFrame scr0 scr' 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    wp Γ Q X (m7XorBreakExpr hp h.scratch_buf h.lit_mark np nn pl nl i0 k_b onDoneLbl) mc := by
  have hscrc_len : 1096 ≤ scrc.length := by rw [hf_c.1]; exact h1096
  unfold m7XorBreakExpr
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ())) (fun _ => True) ?_ ?_
  · rintro _ full_pm _
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
      (fun x => (x, ())) (fun _ => True) ?_ ?_
    · rintro _ full_nm _
      rw [Blocks.get_here]; dsimp only
      sym =>
        fsteps_nogrp
        ftactic => (
          have hxmi := xorMaskEntriesOk_init (scr := scrc) (base := 1060) (lim := np.toNat)
            (by omega) hi0_lt
          refine m7_xor_pos_scan_wp Γ hp h ar vals lm0 lmc scr0 scrc _ nv R
            np nn pl nl i0 k_b full_pm full_nm _ Q X onDoneLbl hXorPat hlm0 hlmc h1096
            hf_c ?_ hnp512 hnn512 hk2 hk4 hp_ok hn_ok ?_ h1092_bd hnz_c
            (by simp only [sep_assoc]; assumption) honDone hQ
          · subst_vars; exact scrFrame_set (by omega) (by omega)
          · subst_vars; exact hxmi)
    · intro _ hJfn
      sym =>
        fsteps_nogrp
        · ftactic => exact trivial
        · ftactic => (
            refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
              (fun _ => True) ?_ ?_
            · rintro _ x _
              rw [Blocks.get_here]; dsimp only
              simp only [wp_jump]; exact hJfn x trivial
            · intro _ hJfn2
              sym =>
                fsteps
                · ftactic => exact trivial
                · ftactic => exact trivial)
  · intro _ hJfp
    sym =>
      fsteps_nogrp
      · ftactic => exact trivial
      · ftactic => (
          refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
            (fun _ => True) ?_ ?_
          · rintro _ x _
            rw [Blocks.get_here]; dsimp only
            simp only [wp_jump]; exact hJfp x trivial
          · intro _ hJfp2
            sym =>
              fsteps
              · ftactic => exact trivial
              · ftactic => exact trivial)

private def m7XorCollectStepExpr (pAr pScr pLm pVals : Val i64)
    (v pl cr sz k_c ci_c : Val i32)
    (onBrk : Cont [.bool, i32, i32]) (onLp : Cont [i32, i32]) : Expr Val Cont [.bool] :=
  Expr.let_ ⟨OpCode.ult i32, (Arg.var ci_c, Arg.var sz, ())⟩ fun p0 =>
  Expr.jnz (Arg.var p0.fst)
    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var cr, ())⟩ fun q0 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var q0.fst, Arg.imm 3, ())⟩ fun q1 =>
     Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ci_c, ())⟩ fun q2 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var q1.fst, Arg.var q2.fst, ())⟩ fun q3 =>
     Expr.let_ ⟨OpCode.mul i64, (Arg.var q3.fst, Arg.imm 4, ())⟩ fun q4 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var pAr, Arg.var q4.fst, ())⟩ fun q5 =>
     Expr.load i32 (Arg.var q5.fst) fun ld =>
     Expr.group (sig := [[.bool, i32]])
       (fun _ => Blocks.cons (fun p8 =>
         Expr.let_ ⟨OpCode.add i32, (Arg.var ci_c, Arg.imm 1, ())⟩ fun nx =>
         Expr.jump onLp (Arg.var p8.2.1, Arg.var nx.fst, ())) Blocks.nil)
       (fun Js_2 =>
         Expr.let_ ⟨OpCode.ne i32, (Arg.var ld, Arg.var pl, ())⟩ fun c0 =>
         Expr.jnz (Arg.var c0.fst)
           (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun v0 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var v0.fst, ())⟩ fun v1 =>
            Expr.load i8 (Arg.var v1.fst) fun vl =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm (t := i32) 0, ())⟩ fun z0 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var vl, ())⟩ fun s0 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var z0.fst, ())⟩ fun s1 =>
            Expr.let_ ⟨OpCode.sgt i32, (Arg.var s0.fst, Arg.var s1.fst, ())⟩ fun c1 =>
            Expr.jnz (Arg.var c1.fst)
              (Expr.jump onBrk (Arg.imm false, Arg.var k_c, Arg.var ci_c, ()))
              (Expr.group (sig := [[.bool, i32]])
                (fun _ => Blocks.cons (fun p9 =>
                  Expr.jump Js_2.1 (Arg.var p9.1, Arg.var p9.2.1, ())) Blocks.nil)
                (fun Js_3 =>
                  Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm (t := i32) 0, ())⟩ fun z1 =>
                  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var vl, ())⟩ fun s2 =>
                  Expr.let_ ⟨OpCode.sext 8 32, (Arg.var z1.fst, ())⟩ fun s3 =>
                  Expr.let_ ⟨OpCode.eq i32, (Arg.var s2.fst, Arg.var s3.fst, ())⟩ fun c2 =>
                  Expr.jnz (Arg.var c2.fst)
                    (Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld, Arg.imm 1, ())⟩ fun d0 =>
                     Expr.let_ ⟨OpCode.eq i32, (Arg.var d0.fst, Arg.var v, ())⟩ fun c3 =>
                     Expr.jnz (Arg.var c3.fst)
                       (Expr.jump onBrk (Arg.imm false, Arg.var k_c, Arg.var ci_c, ()))
                       (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun m0 =>
                        Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var m0.fst, ())⟩ fun m1 =>
                        Expr.load i8 (Arg.var m1.fst) fun lm_v =>
                        Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm (t := i32) 0, ())⟩ fun z2 =>
                        Expr.let_ ⟨OpCode.zext 8 32, (Arg.var lm_v, ())⟩ fun u0 =>
                        Expr.let_ ⟨OpCode.zext 8 32, (Arg.var z2.fst, ())⟩ fun u1 =>
                        Expr.let_ ⟨OpCode.ne i32, (Arg.var u0.fst, Arg.var u1.fst, ())⟩ fun c4 =>
                        Expr.jnz (Arg.var c4.fst)
                          (Expr.jump onBrk (Arg.imm false, Arg.var k_c, Arg.var ci_c, ()))
                          (Expr.let_ ⟨OpCode.uge i32, (Arg.var k_c, Arg.imm 4, ())⟩ fun c5 =>
                           Expr.jnz (Arg.var c5.fst)
                             (Expr.jump onBrk (Arg.imm false, Arg.var k_c, Arg.var ci_c, ()))
                             (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld, ())⟩ fun a0 =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var a0.fst, ())⟩
                                fun a1 =>
                              Expr.let_ ⟨OpCode.shl i32, (Arg.var k_c, Arg.imm 1, ())⟩ fun k0 =>
                              Expr.let_ ⟨OpCode.add i32, (Arg.imm 2, Arg.var k0.fst, ())⟩ fun k1 =>
                              Expr.let_ ⟨OpCode.trunc 32 8, (Arg.var k1.fst, ())⟩ fun b0 =>
                              Expr.store (Arg.var b0.fst) (Arg.var a1.fst) (
                              Expr.let_ ⟨OpCode.xor i32, (Arg.var ld, Arg.imm 1, ())⟩ fun lx =>
                              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var lx.fst, ())⟩ fun a2 =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var pLm, Arg.var a2.fst, ())⟩
                                fun a3 =>
                              Expr.let_ ⟨OpCode.shl i32, (Arg.var k_c, Arg.imm 1, ())⟩ fun k2 =>
                              Expr.let_ ⟨OpCode.add i32, (Arg.imm 3, Arg.var k2.fst, ())⟩ fun k3 =>
                              Expr.let_ ⟨OpCode.trunc 32 8, (Arg.var k3.fst, ())⟩ fun b1 =>
                              Expr.store (Arg.var b1.fst) (Arg.var a3.fst) (
                              Expr.let_ ⟨OpCode.add i32, (Arg.imm 1092, Arg.var k_c, ())⟩ fun r0 =>
                              Expr.let_ ⟨OpCode.zext 32 64, (Arg.var r0.fst, ())⟩ fun r1 =>
                              Expr.let_ ⟨OpCode.mul i64, (Arg.var r1.fst, Arg.imm 4, ())⟩ fun r2 =>
                              Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var r2.fst, ())⟩
                                fun r3 =>
                              Expr.store (Arg.var ld) (Arg.var r3.fst) (
                              Expr.let_ ⟨OpCode.add i32, (Arg.var k_c, Arg.imm 1, ())⟩ fun nk =>
                              Expr.jump Js_3.1 (Arg.imm true, Arg.var nk.fst, ()))))))))
                    (Expr.jump Js_3.1 (Arg.imm true, Arg.var k_c, ())))))
           (Expr.jump Js_2.1 (Arg.imm true, Arg.var k_c, ()))))
    (Expr.jump onBrk (Arg.imm true, Arg.var k_c, Arg.var ci_c, ()))

private theorem m7_xor_collect_step_wp (Γ : Env) (hp : BitVec 64) (h : FullHdr)
    (ar : List (BitVec 32)) (vals lm : List (BitVec 8)) (scr : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop) (v pl cr sz k_c ci_c : BitVec 32) (mc : Mem 64)
    (Q : Post [.bool]) (X : XPost)
    (onBrk : Cont [.bool, i32, i32]) (onLp : Cont [i32, i32])
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm.length) (h1096 : 1096 ≤ scr.length)
    (hcl_cr : GateClauseOk ar nv cr.toNat) (hsz_eq : sz.toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat)
    (hInv : XorCollectInv hp h ar vals lm scr nv R sz k_c ci_c mc)
    (hBrk : ∀ ok_b k_b ci_b mb,
      XorCollectInv hp h ar vals lm scr nv R sz k_b ci_b mb → onBrk (ok_b, k_b, ci_b, ()) mb)
    (hLp : ∀ k' ci' ms, sz.toNat - ci'.toNat < sz.toNat - ci_c.toNat →
      XorCollectInv hp h ar vals lm scr nv R sz k' ci' ms → onLp (k', ci', ()) ms) :
    wp Γ Q X
      (m7XorCollectStepExpr h.arena h.scratch_buf h.lit_mark h.values v pl cr sz k_c ci_c
        onBrk onLp) mc := by
  obtain ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩ := hInv
  unfold m7XorCollectStepExpr
  sym =>
    fsteps_nogrp
    · ftactic => (
        have hci_lt : ci_c.toNat < sz.toNat := by assumption
        have ⟨hcri_lt, hl_lt⟩ :=
          gateClauseOk_lit_lt hcl_cr (i := ci_c) (by rw [← hsz_eq]; exact hci_lt)
        have hcri_idx :
            ((cr.setWidth 64 + 3#64 + ci_c.setWidth 64) * 4#64).toNat / 4 =
              cr.toNat + 3 + ci_c.toNat := by
          have := cr.isLt; have := ci_c.isLt
          simp only [BitVec.toNat_mul, BitVec.toNat_add, zext32_toNat, BitVec.toNat_ofNat]; omega
        have hcri_ar :
            ((cr.setWidth 64 + 3#64 + ci_c.setWidth 64) * 4#64).toNat / 4 < ar.length := by
          rw [hcri_idx]; exact hcri_lt
        let l := ar[((cr.setWidth 64 + 3#64 + ci_c.setWidth 64) * 4#64).toNat / 4]'hcri_ar
        have hl_lt' : l.toNat < 2 * nv := by
          dsimp only [l]; rw [getElem_congr hcri_idx hcri_ar hcri_lt]; exact hl_lt
        have hl1_lt : (l ^^^ 1#32).toNat < 2 * nv := xor1_lt l hl_lt'
        have hci1 : (ci_c + 1#32).toNat = ci_c.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := sz.isLt; omega)]
        have hscrc_len : 1096 ≤ scrc.length := by rw [hfc.1]; exact h1096
        dsimp only [l] at hl_lt' hl1_lt
        sym =>
          fsteps_nogrp
          ftactic => (
            refine wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32)
              (fun x => (x.1, x.2, ()))
              (fun (_, k') ms => XorCollectInv hp h ar vals lm scr nv R sz k' ci_c ms)
              ?_ ?_
            · rintro _ ⟨ok_s, k'⟩ ms ⟨ls, ss, _, hks, h1s, h2s, h3s, h4s, hms⟩
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps
                · ftactic => (change sz.toNat - (ci_c + 1#32).toNat < _; omega)
                · ftactic => (exact ⟨ls, ss, by change (ci_c + 1#32).toNat ≤ _; omega,
                    hks, h1s, h2s, h3s, h4s, hms⟩)
            · intro _ hJ54
              sym =>
                fsteps_nogrp
                · ftactic => (
                    exact ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩)
                · ftactic => (
                    refine wp_join_state (ts := [.bool, i32]) (α := Bool × BitVec 32)
                      (fun x => (x.1, x.2, ()))
                      (fun (_, k') ms => XorCollectInv hp h ar vals lm scr nv R sz k' ci_c ms)
                      ?_ ?_
                    · rintro _ ⟨ok_s, k'⟩ ms hst
                      rw [Blocks.get_here]; dsimp only
                      simp only [wp_jump]; exact hJ54 (ok_s, k') ms hst
                    · intro _ hJ55
                      sym =>
                        fsteps_nogrp
                        · ftactic => (
                            exact ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩)
                        · ftactic => (
                            exact ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩)
                        · ftactic => (
                            exact ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩)
                        · ftactic => (
                            have hk_lt4 : k_c.toNat < 4 := by
                              have hc' : ¬ 4 ≤ k_c.toNat := by assumption
                              omega
                            have hk1 : (k_c + 1#32).toNat = k_c.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have h1092_k : (1092#32 + k_c).toNat = 1092 + k_c.toNat := by
                              rw [BitVec.toNat_add, show (1092#32 : BitVec 32).toNat = 1092 from
                                rfl, Nat.mod_eq_of_lt (by omega)]
                            sym =>
                              fsteps
                              ftactic => (
                                refine hJ55 (true, k_c + 1#32) _
                                  ⟨_, _, hci_le, by omega, ?_, ?_, ?_, ?_,
                                    by simp only [sep_assoc]; assumption⟩
                                · subst_vars; simp [hlmc]
                                · subst_vars
                                  exact scrFrame_set_trans hfc (by omega) (by omega)
                                · subst_vars; intro t ht
                                  by_cases htk : t = k_c.toNat
                                  · subst htk
                                    rw [show 1092 + k_c.toNat = (1092#32 + k_c).toNat from
                                        h1092_k.symm,
                                      List.getElem?_set_self (by omega), Option.getD_some]
                                    exact hl_lt'
                                  · rw [List.getElem?_set_ne (by omega)]
                                    exact h1092_bd t (by omega)
                                · subst_vars
                                  refine lm_set2_at (fun y hy hyn => ?_)
                                    ⟨k_c.toNat, by omega, Or.inl (by
                                      rw [show 1092 + k_c.toNat = (1092#32 + k_c).toNat from
                                          h1092_k.symm,
                                        List.getElem?_set_self (by omega), Option.getD_some])⟩
                                    ⟨k_c.toNat, by omega, Or.inr (by
                                      rw [show 1092 + k_c.toNat = (1092#32 + k_c).toNat from
                                          h1092_k.symm,
                                        List.getElem?_set_self (by omega), Option.getD_some])⟩
                                  obtain ⟨jj, hjj, hyeq⟩ := hnz_c y hy hyn
                                  refine ⟨jj, by omega, ?_⟩
                                  rwa [List.getElem?_set_ne (by omega)]))
                        · ftactic => (
                            exact hJ55 (true, k_c) mc
                              ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩))
                · ftactic => (
                    exact hJ54 (true, k_c) mc
                      ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩)))
    · ftactic => (
        exact ⟨lmc, scrc, hci_le, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmc⟩)

public theorem kissat_find_xor_gate_wp_framed (Γ : Env)
    (hp : BitVec 64) (v np nn : BitVec 32) (m0 : Mem 64) (Q : Post [.bool]) (X : XPost)
    (h : FullHdr) (ar : List (BitVec 32)) (vals lm : List (BitVec 8)) (scr : List (BitVec 32))
    (nv : Nat) (R : Mem 64 → Prop)
    (hvals : 2 * nv ≤ vals.length) (hlm : 2 * nv ≤ lm.length) (hlm_clr : LitMarkClear lm)
    (hscr : scr.length = h.scratch_cap.toNat) (hnp512 : np.toNat ≤ 512) (hnn512 : nn.toNat ≤ 512)
    (hp_ok : ∀ i < np.toNat, GateEntryOk ar nv (scr[i]?.getD 0#32))
    (hn_ok : ∀ j < nn.toNat, GateEntryOk ar nv (scr[512 + j]?.getD 0#32))
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m0)
    (hXorPat : ∀ (v_lit cr k_b : BitVec 32) (lm_c : List (BitVec 8)) (scr_c : List (BitVec 32))
      (m_c : Mem 64) (Qc : Post [i32]) (Xc : XPost),
      1 ≤ k_b.toNat → k_b.toNat ≤ 4 →
      ((∃ i < np.toNat, cr = scr[i]?.getD 0#32) ∨
        (∃ j < nn.toNat, cr = scr[512 + j]?.getD 0#32)) →
      (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
      lm_c.length = lm.length → ScrFrame scr scr_c 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm_c ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
      (∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Qc (pat, ()) m_c) →
      Γ "kissat_xor_gate_pattern" [i64, i32, i32, i32] [i32] (hp, v_lit, cr, k_b, ()) m_c Qc Xc)
    (hQ : ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 1024 1096 →
      (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (ok, ()) m') :
    Func.wp Γ kissat_find_xor_gate_body (hp, v, np, nn, ()) m0 Q X := by
  have hXorW : False ∨
      ∀ (v_lit cr k_b : BitVec 32) (lm_c : List (BitVec 8)) (scr_c : List (BitVec 32))
        (m_c : Mem 64) (Qc : Post [i32]) (Xc : XPost),
        1 ≤ k_b.toNat → k_b.toNat ≤ 4 →
        ((∃ i < np.toNat, cr = scr[i]?.getD 0#32) ∨
          (∃ j < nn.toNat, cr = scr[512 + j]?.getD 0#32)) →
        (cr &&& 0x80000000#32) = 0#32 → GateClauseOk ar nv cr.toNat →
        lm_c.length = lm.length → ScrFrame scr scr_c 1024 1096 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lm_c ⋆ array (t := i32) h.scratch_buf scr_c ⋆ R) m_c →
        (∀ pat : BitVec 32, (pat = 0xFFFFFFFF#32 ∨ pat.toNat < 16) → Qc (pat, ()) m_c) →
        Γ "kissat_xor_gate_pattern" [i64, i32, i32, i32] [i32] (hp, v_lit, cr, k_b, ())
          m_c Qc Xc := Or.inr hXorPat
  clear hXorPat
  have hQw : False ∨
      ∀ (ok : Bool) (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
        lm'.length = lm.length → LitMarkClear lm' → ScrFrame scr scr' 1024 1096 →
        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
          array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m' := Or.inr hQ
  clear hQ
  unfold Func.wp kissat_find_xor_gate_body
  sym =>
    fsteps_nogrp
    · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                  exact hQ false lm scr m0 rfl hlm_clr (scrFrame_refl scr _ _) hm0)
    · ftactic => (
      have h1096 : 1096 ≤ scr.length := by
        have hc' : ¬ h.scratch_cap.toNat < BitVec.toNat (1096#64) := by assumption
        rw [show (1096#64 : BitVec 64).toNat = 1096 from rfl] at hc'; omega
      refine wp_loop_group (ts := [i32, i32])
        (fun rem (lp, i, ()) mi => mi = m0 ∧ i.toNat ≤ np.toNat ∧ rem = np.toNat - i.toNat)
        ?_ ?_
      · rintro L rem ⟨lp, i, ⟨⟩⟩ mi hL ⟨rfl, hi_le, rfl⟩
        sym =>
          fsteps_nogrp
          · ftactic => (
            have hi_lt : i.toNat < np.toNat := by assumption
            have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
              (fun _ => True) ?_ ?_
            · rintro _ lp' _
              rw [Blocks.get_here]; dsimp only
              sym =>
                fsteps
                ftactic => (
                  exact hL (np.toNat - (i + 1#32).toNat) (lp', i + 1#32, ()) mi
                    (by omega) ⟨rfl, by omega, rfl⟩)
            · intro _ hJ
              sym =>
                fsteps
                · ftactic => exact trivial
                · ftactic => exact trivial)
          · ftactic => (
            refine wp_loop_group (ts := [i32, i32])
              (fun rem2 (ln, j, ()) mj => mj = mi ∧ j.toNat ≤ nn.toNat ∧
                rem2 = nn.toNat - j.toNat)
              ?_ ?_
            · rintro L2 rem2 ⟨ln, j, ⟨⟩⟩ mj hL2 ⟨rfl, hj_le, rfl⟩
              sym =>
                fsteps_nogrp
                · ftactic => (
                  have hj_lt : j.toNat < nn.toNat := by assumption
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                    (fun _ => True) ?_ ?_
                  · rintro _ ln' _
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps
                      ftactic => (
                        exact hL2 (nn.toNat - (j + 1#32).toNat) (ln', j + 1#32, ()) mj
                          (by omega) ⟨rfl, by omega, rfl⟩)
                  · intro _ hJ2
                    sym =>
                      fsteps
                      · ftactic => exact trivial
                      · ftactic => exact trivial)
                · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                              exact hQ false lm scr mj rfl hlm_clr (scrFrame_refl scr _ _) hm0)
                · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                              exact hQ false lm scr mj rfl hlm_clr (scrFrame_refl scr _ _) hm0)
                · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                              exact hQ false lm scr mj rfl hlm_clr (scrFrame_refl scr _ _) hm0)
                · ftactic => (
                  refine wp_loop_group (ts := [i32])
                    (fun rem3 (i, ()) m3 =>
                      ∃ (lmi : List (BitVec 8)) (scri : List (BitVec 32)),
                        lmi.length = lm.length ∧ LitMarkClear lmi ∧
                        ScrFrame scr scri 1024 1096 ∧ i.toNat ≤ np.toNat ∧
                        rem3 = np.toNat - i.toNat ∧
                        (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                          array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lmi ⋆
                          array (t := i32) h.scratch_buf scri ⋆ R) m3)
                    ?_ ?_
                  · rintro L3 rem3 ⟨i, ⟨⟩⟩ m3 hL3
                      ⟨lmi, scri, hlmi, hclri, hfi, hi_le3, rfl, hm3⟩
                    have hscri_len : 1096 ≤ scri.length := by rw [hfi.1]; exact h1096
                    sym =>
                      fsteps_nogrp
                      · ftactic => (
                        have hi_lt3 : i.toNat < np.toNat := by assumption
                        have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hi_sc : i.toNat < scri.length := by omega
                        let cr := scri[i.toNat]'hi_sc
                        have hcr_orig : cr = scr[i.toNat]?.getD 0#32 := by
                          have hg := hfi.2 i.toNat (by omega) (Or.inl (by omega))
                          rw [List.getElem?_eq_getElem hi_sc] at hg
                          rw [← hg, Option.getD_some]
                        refine wp_join_group (ts := [])
                          (fun _ mn => ∃ (lmn : List (BitVec 8)) (scrn : List (BitVec 32)),
                            lmn.length = lm.length ∧ LitMarkClear lmn ∧
                            ScrFrame scr scrn 1024 1096 ∧
                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                              array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lmn ⋆
                              array (t := i32) h.scratch_buf scrn ⋆ R) mn)
                          ?_ ?_
                        · rintro _ ⟨⟩ mn ⟨lmn, scrn, hlmn, hclrn, hfn, hmn⟩
                          rw [Blocks.get_here]
                          sym =>
                            fsteps
                            ftactic => (
                              exact hL3 (np.toNat - (i + 1#32).toNat) (i + 1#32, ()) mn
                                (by omega) ⟨lmn, scrn, hlmn, hclrn, hfn, by omega, rfl, hmn⟩)
                        · intro _ hJ34
                          sym =>
                            fsteps_nogrp
                            · ftactic => (
                              have hcr_nb : (cr &&& 0x80000000#32) = 0#32 := by assumption
                              have hcl_cr : GateClauseOk ar nv cr.toNat := by
                                have hent := hp_ok i.toNat hi_lt3
                                rw [← hcr_orig] at hent
                                exact gateEntryOk_clause hent hcr_nb
                              have ⟨hcr2_lt, hsz_eq⟩ := gateClauseOk_sz_lt hcl_cr
                              sym =>
                                fsteps_nogrp
                                ftactic => (
                                  let sz := ar[((cr.setWidth 64 + 2#64) * 4#64).toNat / 4]'
                                    (by rw [show ((cr.setWidth 64 + 2#64) * 4#64).toNat / 4 =
                                          cr.toNat + 2 by
                                          dsimp only [cr]; have := (scri[i.toNat]'hi_sc).isLt
                                          simp only [BitVec.toNat_mul, BitVec.toNat_add,
                                            zext32_toNat, BitVec.toNat_ofNat]; omega]
                                        exact hcr2_lt)
                                  have hsz_eq' :
                                      sz.toNat = (ar[cr.toNat + 2]?.getD 0#32).toNat := by
                                    dsimp only [sz]
                                    rw [getElem_congr (by
                                      dsimp only [cr]; have := (scri[i.toNat]'hi_sc).isLt
                                      simp only [BitVec.toNat_mul, BitVec.toNat_add,
                                        zext32_toNat, BitVec.toNat_ofNat]; omega) _ hcr2_lt]
                                    exact hsz_eq
                                  refine wp_loop_break_group (brkTs := [.bool, i32, i32])
                                    (lpTs := [i32, i32])
                                    (fun (_, k_b, ci_b, ()) mb =>
                                      XorCollectInv hp h ar vals lm scr nv R sz k_b ci_b mb)
                                    (fun rem_c (k_c, ci_c, ()) mc =>
                                      rem_c = sz.toNat - ci_c.toNat ∧
                                      XorCollectInv hp h ar vals lm scr nv R sz k_c ci_c mc)
                                    ?_ ?_ ?_
                                  · rintro _ ⟨ok_b, k_b, ci_b, ⟨⟩⟩ mb
                                      ⟨lmc, scrc, _, hk_le, hlmc, hfc, h1092_bd, hnz_c, hmb⟩
                                    rw [Blocks.get_here]; dsimp only
                                    refine wp_join_group (ts := [])
                                      (fun _ mf =>
                                        ∃ (lmf : List (BitVec 8)) (scrf : List (BitVec 32)),
                                          lmf.length = lm.length ∧ LitMarkClear lmf ∧
                                          ScrFrame scr scrf 1024 1096 ∧
                                          (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                            array (t := i8) h.values vals ⋆
                                            array (t := i8) h.lit_mark lmf ⋆
                                            array (t := i32) h.scratch_buf scrf ⋆ R) mf)
                                      ?_ ?_
                                    · rintro _ ⟨⟩ mf ⟨lmf, scrf, h1, h2, h3, h4⟩
                                      rw [Blocks.get_here]; simp only [wp_jump]
                                      exact hJ34 () mf ⟨lmf, scrf, h1, h2, h3, h4⟩
                                    · intro J46 hJ46
                                      refine wp_join_group (ts := [])
                                        (fun _ mc' =>
                                          ∃ (lmc' : List (BitVec 8)) (scrc' : List (BitVec 32)),
                                            lmc'.length = lm.length ∧ k_b.toNat ≤ 4 ∧
                                            ScrFrame scr scrc' 1024 1096 ∧
                                            (∀ t < k_b.toNat,
                                              (scrc'[1092 + t]?.getD 0#32).toNat < 2 * nv) ∧
                                            (∀ y < lmc'.length, lmc'[y]?.getD 0#8 ≠ 0#8 →
                                              ∃ t < k_b.toNat,
                                                y = (scrc'[1092 + t]?.getD 0#32).toNat ∨
                                                y = ((scrc'[1092 + t]?.getD 0#32) ^^^ 1#32).toNat) ∧
                                            (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆
                                              array (t := i8) h.values vals ⋆
                                              array (t := i8) h.lit_mark lmc' ⋆
                                              array (t := i32) h.scratch_buf scrc' ⋆ R) mc')
                                        ?_ ?_
                                      · rintro _ ⟨⟩ mc'
                                          ⟨lmc', scrc', hlmc', hk', hfc', hbd', hnz', hmc'⟩
                                        rw [Blocks.get_here]
                                        refine m7_xor_clean_lm_wp Γ hp h ar vals lm lmc' scrc' nv R
                                          k_b mc' Q X _ hlm hlmc' (by rw [hfc'.1]; exact h1096)
                                          hk' hbd' hnz' hmc' ?_
                                        intro lm_cl m_cl hlm_cl hclr_cl hm_cl
                                        simp only [wp_jump]
                                        exact hJ46 () m_cl
                                          ⟨lm_cl, scrc', hlm_cl, hclr_cl, hfc', hm_cl⟩
                                      · intro _ hJ47
                                        rw [wp_jnz]
                                        refine ⟨fun _ => ?_, fun _ => by
                                          rw [wp_jump]
                                          exact hJ47 () mb
                                            ⟨lmc, scrc, hlmc, hk_le, hfc, h1092_bd, hnz_c, hmb⟩⟩
                                        refine wp_let_cmp _ _ rfl _ _ _ rfl ?_
                                        rw [wp_jnz]
                                        refine ⟨fun hge => ?_, fun _ => by
                                          rw [wp_jump]
                                          exact hJ47 () mb
                                            ⟨lmc, scrc, hlmc, hk_le, hfc, h1092_bd, hnz_c, hmb⟩⟩
                                        refine wp_let_cmp _ _ rfl _ _ _ rfl ?_
                                        rw [wp_jnz]
                                        refine ⟨fun _ => ?_, fun _ => by
                                          rw [wp_jump]
                                          exact hJ47 () mb
                                            ⟨lmc, scrc, hlmc, hk_le, hfc, h1092_bd, hnz_c, hmb⟩⟩
                                        have hk2 : 2 ≤ k_b.toNat := by
                                          simp [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ule] at hge
                                          exact hge
                                        rcases hQw with hF | hQ; · exact hF.elim
                                        rcases hXorW with hF | hXp; · exact hF.elim
                                        exact m7_xor_break_wp Γ hp h ar vals lm lmc scr scrc
                                          nv R np nn (v <<< (1 : Nat))
                                          ((v <<< (1 : Nat)) ||| 1#32) i k_b mb Q X J46
                                          (fun vl cr' lmc' sc mc Qc Xc hex hnb hcl hl' hfc'
                                              hmc' hQc =>
                                            hXp vl cr' k_b lmc' sc mc Qc Xc (by omega) hk_le
                                              hex hnb hcl hl' hfc' hmc' hQc)
                                          hlm hlmc h1096 hfc hnp512 hnn512 hi_lt3 hk2 hk_le
                                          hp_ok hn_ok h1092_bd hnz_c hmb
                                          (fun lmf scrf mf h1 h2 h3 hm =>
                                            hJ46 () mf ⟨lmf, scrf, h1, h2, h3, hm⟩) hQ
                                  · rintro B42 L43 rem_c ⟨k_c, ci_c, ⟨⟩⟩ mc hB42 hL43 ⟨rfl, hInv⟩
                                    exact m7_xor_collect_step_wp Γ hp h ar vals lm scr nv R
                                      v (v <<< (1 : Nat)) cr sz k_c ci_c mc Q X B42 L43
                                      hvals hlm h1096 hcl_cr hsz_eq' hInv
                                      (fun ok_b k_b ci_b mb hb => hB42 (ok_b, k_b, ci_b, ()) mb hb)
                                      (fun k' ci' ms hlt hs =>
                                        hL43 (sz.toNat - ci'.toNat) (k', ci', ()) ms hlt ⟨rfl, hs⟩)
                                  · intro _ L43 _ hL43
                                    simp only [wp_jump]
                                    exact hL43 sz.toNat (0#32, 0#32, ()) m3
                                      ⟨by simp, lmi, scri, Nat.zero_le _, Nat.zero_le _, hlmi, hfi,
                                        fun _ hj => False.elim (Nat.not_lt_zero _ hj),
                                        fun y hy hyn => False.elim (hyn (hclri y hy)), hm3⟩))
                            · ftactic => exact ⟨lmi, scri, hlmi, hclri, hfi, hm3⟩)
                      · ftactic => (rcases hQw with hF | hQ; · exact hF.elim
                                    exact hQ false lmi scri m3 hlmi hclri hfi hm3)
                  · intro L3 hL3
                    simp only [wp_jump]
                    exact hL3 np.toNat (0#32, ()) mj
                      ⟨lm, scr, rfl, hlm_clr, scrFrame_refl scr _ _, Nat.zero_le _, by simp,
                        hm0⟩)
            · intro L2 hL2
              simp only [wp_jump]
              exact hL2 nn.toNat (0#32, 0#32, ()) mi ⟨rfl, Nat.zero_le _, by simp⟩)
      · intro L hL
        simp only [wp_jump]
        exact hL np.toNat (0#32, 0#32, ()) m0 ⟨rfl, Nat.zero_le _, by simp⟩)

public theorem kissat_find_xor_gate_wp (Γ : Env)
    (hXorPat : Γ.Has "kissat_xor_gate_pattern" xorGatePatternSpec) :
    ∀ a m0 Q X, findXorGateSpec a m0 Q X →
      Func.wp Γ kissat_find_xor_gate_body a m0 Q X := by
  intro (hp, v, np, nn, ()) m0 Q X
    ⟨h, ar, vals, lm, scr, nv, R, hvals, hlm, hlm_clr, hscr, hnp512, hnn512, hp_ok, hn_ok,
      hm0, hQ⟩
  exact kissat_find_xor_gate_wp_framed Γ hp v np nn m0 Q X h ar vals lm scr nv R
    hvals hlm hlm_clr hscr hnp512 hnn512 hp_ok hn_ok hm0
    (fun v_lit cr k_b lm_c scr_c m_c Qc Xc hk1 hk4 _ _ hcl hlm_c _ hm_c hQc =>
      hXorPat (hp, v_lit, cr, k_b, ()) m_c Qc Xc
        ⟨h, ar, vals, lm_c, nv, array (t := i32) h.scratch_buf scr_c ⋆ R,
          hvals, by omega, hcl, hk1, hk4, by simpa only [sep_assoc] using hm_c, hQc⟩)
    hQ

end LeanQbe.T.Examples.Kissat.Proofs.Gates
