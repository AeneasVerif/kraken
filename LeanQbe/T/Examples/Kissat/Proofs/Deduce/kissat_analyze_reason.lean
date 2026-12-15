/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.AnalyzeReasonHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# FrameCalc WP Proof of `kissat_analyze_reason` (`Proofs.Deduce.kissat_analyze_reason`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem bv32_ushr1_toNat (x : BitVec 32) : (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 :=
  bv32_lshr1_toNat x

private def RsnArrsMem (h : FullHdr) (ar lvl ftrl mclr : List (BitVec 32))
    (mrk : List (BitVec 8)) (tmp ws1 : List (BitVec 32)) : Mem 64 → Prop :=
  array (t := i32) h.arena ar ⋆ array (t := i32) h.level lvl ⋆
  array (t := i32) h.frame_trail ftrl ⋆ array (t := i32) h.min_clr mclr ⋆
  array (t := i8) h.mark mrk ⋆ array (t := i32) h.tmp_lits tmp ⋆
  array (t := i32) h.work_stk1 ws1

private def RsnRedInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop)
    (st : List (BitVec 64) × List (BitVec 32) × List (BitVec 32) × BitVec 32)
    (m1 : Mem 64) : Prop :=
  let (ext1, ar1, mclr1, _) := st
  M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧
  ar1.length = h.arena_cap.toNat ∧ mclr1.length = h.max_vars.toNat ∧
  DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar1, min_clr := mclr1 } ∧
  arenaClauseRefs h ar1 = arenaClauseRefs h vs.arena ∧
  (∀ r ∈ arenaClauseRefs h vs.arena,
    arenaClauseSize ar1 r = arenaClauseSize vs.arena r ∧
    arenaClauseGarb ar1 r = arenaClauseGarb vs.arena r ∧
    arenaClauseLits ar1 r = arenaClauseLits vs.arena r) ∧
  (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
    RsnArrsMem h ar1 vs.level vs.frame_trail mclr1 vs.mark vs.tmp_lits vs.work_stk1 ⋆ R) m1

private def RsnGlueInv (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (rsn : BitVec 32) (R : Mem 64 → Prop)
    (st : List (BitVec 32) × List (BitVec 32) × BitVec 32 × BitVec 64)
    (m_g : Mem 64) : Prop :=
  let (ar_g, mclr_g, hdr_g, glue_g) := st
  hdr_g = arenaHdr ar_g rsn.toNat ∧ glue_g.toNat < 2 ^ 19 ∧
  ar_g.length = h.arena_cap.toNat ∧ mclr_g.length = h.max_vars.toNat ∧
  DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar_g, min_clr := mclr_g } ∧
  arenaClauseRefs h ar_g = arenaClauseRefs h vs.arena ∧
  (∀ r ∈ arenaClauseRefs h vs.arena,
    arenaClauseSize ar_g r = arenaClauseSize vs.arena r ∧
    arenaClauseGarb ar_g r = arenaClauseGarb vs.arena r ∧
    arenaClauseLits ar_g r = arenaClauseLits vs.arena r) ∧
  (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    RsnArrsMem h ar_g vs.level vs.frame_trail mclr_g vs.mark vs.tmp_lits vs.work_stk1 ⋆ R) m_g

private def RsnProbeInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (ar_g mclr_g : List (BitVec 32)) (R : Mem 64 → Prop)
    (ext1 : List (BitVec 64)) (m_p : Mem 64) : Prop :=
  M6Geom hp ext1 ∧ M6ExtW2aRel ext ext1 ∧
  (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
    RsnArrsMem h ar_g vs.level vs.frame_trail mclr_g vs.mark vs.tmp_lits vs.work_stk1 ⋆ R) m_p

private def RsnGlueTail (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ array (t := i8) h.mark vs.mark ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.work_stk1 vs.work_stk1 ⋆ R

private def RsnGlueLpInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (ext : List (BitVec 64))
    (R : Mem 64 → Prop) (glue0 : BitVec 64) (szNat : Nat) (checkStrict : Bool)
    (st : BitVec 64 × BitVec 32 × List (BitVec 32) × List (BitVec 32))
    (ml : Mem 64) : Prop :=
  let (ng, k, ftrl1, mclr1) := st
  (if checkStrict then k.toNat ≤ szNat ∧ ng.toNat < glue0.toNat else True) ∧
  RsnGlueLoopInv h vs glue0 ng ftrl1 mclr1 ∧
  (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
    array (t := i32) h.frame_trail ftrl1 ⋆ array (t := i32) h.min_clr mclr1 ⋆
    RsnGlueTail hp h ext vs R) ml

private def RsnUnmInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (ext : List (BitVec 64))
    (R : Mem 64 → Prop) (ng : BitVec 64) (mclr1 : List (BitVec 32))
    (st : BitVec 64 × List (BitVec 32)) (mu : Mem 64) : Prop :=
  let (ui, ftrl2) := st
  RsnUnmarkInv h vs ng.toNat mclr1 ui ftrl2 ∧
  (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
    array (t := i32) h.frame_trail ftrl2 ⋆ array (t := i32) h.min_clr mclr1 ⋆
    RsnGlueTail hp h ext vs R) mu

private noncomputable def rsnGlueLoopsAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
  (pAr pLvl pFtrl pMclr pCv pClvl glue0 : V i64) (rsn hdr0 szv : V i32)
  (Js : Tup L [[i32, i64]]) : Expr V L rs :=
  Expr.group (sig := [[i64, i32]]) (fun _ => Blocks.cons (fun p_32 =>
    rsnUnmarkLoopsAst pAr pFtrl pMclr glue0 rsn hdr0 p_32.fst Js) Blocks.nil)
    fun Js =>
    Expr.group (sig := [[i64, i32]]) (fun Js_1 => Blocks.cons (fun p_32 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                args := (Arg.var p_32.snd.fst, Arg.var szv, ()) } fun p_33 =>
    Expr.jnz (Arg.var p_33.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var rsn, ()) } fun p_34 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_34.fst, Arg.imm 3, ()) } fun p_35 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p_32.snd.fst, ()) } fun p_36 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_35.fst, Arg.var p_36.fst, ()) } fun p_37 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_37.fst, Arg.imm 4, ()) } fun p_38 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pAr, Arg.var p_38.fst, ()) } fun p_39 =>
    Expr.load i32 (Arg.var p_39.fst) fun ld =>
    Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                args := (Arg.var ld, Arg.imm 1, ()) } fun p_40 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_40.fst, ()) }
    fun p_41 =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_32.snd.fst, Arg.imm 1, ()) } fun p_42 =>
    Expr.jump Js_1.fst (Arg.var p.fst, Arg.var p_42.fst, ())) Blocks.nil) fun Js_2 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var p_41.fst, Arg.var pCv, ()) } fun p_42 =>
    Expr.jnz (Arg.var p_42.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_41.fst, Arg.imm 4, ()) } fun p_43 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pLvl, Arg.var p_43.fst, ()) } fun p_44 =>
    Expr.load i32 (Arg.var p_44.fst) fun ld =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_45 =>
    Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Js_2.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_3 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ule i64 Ty.bool rfl,
                args := (Arg.var p_45.fst, Arg.var pClvl, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_45.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pFtrl, Arg.var p.fst, ()) } fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_45.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pFtrl, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_45.fst, Arg.imm 4, ()) } fun p_47 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pFtrl, Arg.var p_47.fst, ()) } fun p_48 =>
    Expr.load i32 (Arg.var p_48.fst) fun ld =>
    Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_49 =>
    Expr.store (Arg.var p_49.fst) (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_32.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pMclr, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p_45.fst, ()) }
    fun p_50 =>
    Expr.store (Arg.var p_50.fst) (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p_32.fst, Arg.imm 1, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.var glue0, ()) } fun p_51 =>
    Expr.jnz (Arg.var p_51.fst)
    (Expr.jump Js.fst (Arg.var p.fst, Arg.var p_32.snd.fst, ()))
    (Expr.jump Js_3.fst (Arg.var p.fst, ())))))
    (Expr.jump Js_3.fst (Arg.var p_32.fst, ())))
    (Expr.jump Js_3.fst (Arg.var p_32.fst, ())))
    (Expr.jump Js_2.fst (Arg.var p_32.fst, ())))
    (Expr.jump Js.fst (Arg.var p_32.fst, Arg.var p_32.snd.fst, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

private theorem rsn_unmark_loops_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {rsn : BitVec 32} {ng : BitVec 64}
    {ftrl1 mclr1 : List (BitVec 32)} {m : Mem 64} {J : Cont [i32, i64]}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hgl : RsnGlueLoopInv h vs ((arenaHdr vs.arena rsn.toNat &&& phGlueMask).setWidth 64)
      ng ftrl1 mclr1)
    (hmb : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i32) h.frame_trail ftrl1 ⋆ array (t := i32) h.min_clr mclr1 ⋆
      RsnGlueTail hp h ext vs R) m)
    (hJ : ∀ st m_g, RsnGlueInv F0 F_cur cut hp h ext vs rsn R st m_g →
      J (st.2.2.1, st.2.2.2, ()) m_g) :
    let hdr0 := arenaHdr vs.arena rsn.toNat
    let glue0 := (hdr0 &&& phGlueMask).setWidth 64
    wp Γ Q X (rsnUnmarkLoopsAst h.arena h.frame_trail h.min_clr glue0 rsn hdr0 ng (J, ())) m := by
  intro hdr0 glue0
  have hal_arr := hok.arena_len_arr; have hal_le := hok.arena_len_le
  have hwf := hw.arena.refs_wf rsn.toNat href
  have h0_lt : rsn.toNat < vs.arena.length := by omega
  have hhdr_eq0 : vs.arena[rsn.toNat]'h0_lt = hdr0 := by
    dsimp only [hdr0]; unfold arenaHdr; rw [List.getElem?_eq_getElem h0_lt, Option.getD_some]
  have hgl_lt : glue0.toNat < 2 ^ 19 := by
    dsimp only [glue0]; rw [bv32_setWidth64_toNat]; exact bv32_and_glue19_lt hdr0
  let UnmSt := BitVec 64 × List (BitVec 32)
  unfold rsnUnmarkLoopsAst
  refine wp_while_state1 (α := UnmSt) (fun st => st.1)
    (fun st => ng.toNat - st.1.toNat) (RsnUnmInv h vs hp ext R ng mclr1)
    (fun Ju hJu => by
      sym => fsteps_nogrp; ftactic => exact hJu (0#64, ftrl1) m ⟨rsn_unmark_init hgl, hmb⟩)
    (fun Ju ⟨ui, ftrl2⟩ m_u ⟨hunm, hm_u⟩ ihu => by
      clear hmb
      rw [Blocks.get_here]
      by_cases hui : ui.toNat < ng.toNat
      · have hstep := rsn_unmark_step hok hw hgl hunm hui
        have hfl2 := hunm.1; have hmcl := hgl.2.1
        have hml_lt : ui.toNat < mclr1.length := by omega
        have hml_eq : mclr1[ui.toNat]'hml_lt = mclr1[ui.toNat]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem hml_lt, Option.getD_some]
        have hft2_lt : (mclr1[ui.toNat]?.getD 0#32).toNat < ftrl2.length := by
          rw [hfl2]; exact hstep.2.1
        have hft2_eq : ftrl2[(mclr1[ui.toNat]?.getD 0#32).toNat]'hft2_lt =
            ftrl2[(mclr1[ui.toNat]?.getD 0#32).toNat]?.getD 0#32 := by
          rw [List.getElem?_eq_getElem hft2_lt, Option.getD_some]
        let ftrl3 := ftrl2.set (mclr1[ui.toNat]?.getD 0#32).toNat
          (ftrl2[(mclr1[ui.toNat]?.getD 0#32).toNat]?.getD 0#32 &&& 2147483647#32)
        have hft3_eq : ftrl3 = ftrl2.set (mclr1[ui.toNat]'hml_lt).toNat
            ((ftrl2[(mclr1[ui.toNat]'hml_lt).toNat]'(by rw [hml_eq]; exact hft2_lt)) &&&
              2147483647#32) := by simp only [ftrl3, hml_eq, hft2_eq]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ihu (ui + 1#64, ftrl3) _ (by
              dsimp only; rw [bv64_add1_toNat hstep.2.2.1]; omega) ?_
            refine ⟨by simpa only [pwLitMask] using hstep.2.2.2, ?_⟩
            rename_i hm_s; fold_pk at hm_s; rw [hft3_eq]; fperm hm_s
      · have hui_eq : ui = ng :=
          BitVec.eq_of_toNat_eq (Nat.le_antisymm hunm.2.1 (Nat.not_lt.mp hui))
        have hunm' : RsnUnmarkInv h vs ng.toNat mclr1 ng ftrl2 := hui_eq ▸ hunm
        have hf_done := rsn_unmark_done hunm' hok.frame_trail_len
        subst hf_done
        have hng_19 : ng.toNat < 2 ^ 19 := Nat.lt_of_le_of_lt hgl.2.2.2.1 hgl_lt
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (ts := [i32, i64]) (fun st => (st.1, st.2, ()))
              (fun (hdr_f, gl_f) mu => RsnGlueInv F0 F_cur cut hp h ext vs rsn R
                (if 0 < ng.toNat ∧ ng.toNat < glue0.toNat then
                  vs.arena.set rsn.toNat ((hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32)
                 else vs.arena, mclr1, hdr_f, gl_f) mu)
              (fun Jf st_f mu hst_f => by
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    by_cases hng_upd : 0 < ng.toNat ∧ ng.toNat < glue0.toNat
                    · simp only [hng_upd] at hst_f; exact hJ _ mu hst_f
                    · simp only [hng_upd] at hst_f; exact hJ _ mu hst_f)
              (fun Jf hJf => by
                by_cases hng0 : 0 < ng.toNat
                · by_cases hng_lt : ng.toNat < glue0.toNat
                  · have hng_upd : 0 < ng.toNat ∧ ng.toNat < glue0.toNat := ⟨hng0, hng_lt⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hupd := rsn_arena_upd_glue hw hal_arr hal_le href hng_19
                        dsimp only at hupd
                        let ar_u := vs.arena.set rsn.toNat
                          ((hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32)
                        have hhdr_u : (hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32 =
                            arenaHdr ar_u rsn.toNat := by
                          unfold arenaHdr ar_u
                          rw [List.getElem?_set_self (by omega), Option.getD_some]
                        refine hJf ((hdr0 &&& ~~~phGlueMask) ||| ng.setWidth 32, ng) _ ?_
                        simp only [hng_upd]
                        refine ⟨hhdr_u, hng_19, hupd.1, hgl.2.1, rsn_cutCore_min_clr hupd.2.1,
                          hupd.2.2.1, hupd.2.2.2, ?_⟩
                        unfold RsnGlueTail at *; dsimp only [RsnArrsMem]
                        rename_i hm_s; fold_pk at hm_s
                        rw [show phGlueMask = 524287#32 from rfl]
                        simp only [and_self, ↓reduceIte]; fperm hm_s
                  · have hng_upd : ¬ (0 < ng.toNat ∧ ng.toNat < glue0.toNat) :=
                      fun hc => hng_lt hc.2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine hJf (hdr0, glue0) m_u ?_
                        simp only [hng_upd, ↓reduceIte]
                        exact ⟨rfl, hgl_lt, hal_arr, hgl.2.1, rsn_cutCore_min_clr hw, rfl,
                          fun _ _ => ⟨rfl, rfl, rfl⟩,
                          by unfold RsnGlueTail at hm_u; dsimp only [RsnArrsMem]
                             fperm hm_u⟩
                · have hng_upd : ¬ (0 < ng.toNat ∧ ng.toNat < glue0.toNat) :=
                    fun hc => hng0 hc.1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine hJf (hdr0, glue0) m_u ?_
                      simp only [hng_upd, ↓reduceIte]
                      exact ⟨rfl, hgl_lt, hal_arr, hgl.2.1, rsn_cutCore_min_clr hw, rfl,
                        fun _ _ => ⟨rfl, rfl, rfl⟩,
                        by unfold RsnGlueTail at hm_u; dsimp only [RsnArrsMem]
                           fperm hm_u⟩))

private theorem rsn_glue_loops_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {rsn : BitVec 32} {m : Mem 64} {J : Cont [i32, i64]}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      RsnArrsMem h vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
        vs.work_stk1 ⋆ R) m)
    (hgl_gt1 : 1 < ((arenaHdr vs.arena rsn.toNat &&& phGlueMask).setWidth 64).toNat)
    (hJ : ∀ st m_g, RsnGlueInv F0 F_cur cut hp h ext vs rsn R st m_g →
      J (st.2.2.1, st.2.2.2, ()) m_g) :
    let hdr0 := arenaHdr vs.arena rsn.toNat
    let szv := BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat)
    let glue0 := (hdr0 &&& phGlueMask).setWidth 64
    wp Γ Q X (rsnGlueLoopsAst h.arena h.level h.frame_trail h.min_clr h.cur_vars h.cur_level
      glue0 rsn hdr0 szv (J, ())) m := by
  intro hdr0 szv glue0
  have hwf := hw.arena.refs_wf rsn.toNat href
  have hal_arr := hok.arena_len_arr; have hal_le := hok.arena_len_le
  have hac_lt := hok.arena_cap_lt; have hlvl_len := hok.level_len
  have hmv_lt := hok.max_vars_lt
  have hcl_le_mv : h.cur_level.toNat ≤ h.max_vars.toNat := by
    have := hw.cur_level_le; have := hok.trail_end_le; have := hok.cur_vars_le; omega
  let szNat := arenaClauseSize vs.arena rsn.toNat
  have hszv_nat : szv.toNat = szNat := by
    dsimp only [szv, szNat]; unfold dimacsBound at hac_lt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hgl_lt : glue0.toNat < 2 ^ 19 := by
    dsimp only [glue0]; rw [bv32_setWidth64_toNat]; exact bv32_and_glue19_lt hdr0
  let St1 := BitVec 64 × BitVec 32 × List (BitVec 32) × List (BitVec 32)
  unfold rsnGlueLoopsAst
  refine wp_while_break_state (β := St1) (α := St1)
    (fun st => (st.1, st.2.1, ())) (RsnGlueLpInv h vs hp ext R glue0 szNat false)
    (fun st => (st.1, st.2.1, ())) (fun st => szNat - st.2.1.toNat)
    (RsnGlueLpInv h vs hp ext R glue0 szNat true) ?_ ?_ ?_
  · intro _ ⟨ng, _k, ftrl1, mclr1⟩ mb ⟨_, hgl, hmb⟩
    clear hm
    rw [Blocks.get_here]
    exact rsn_unmark_loops_wp hok hw href hgl hmb hJ
  · intro B L ⟨ng, k, ftrl1, mclr1⟩ ml hB hL ⟨⟨hk_le, hng_lt⟩, hgl, hml⟩
    clear hm
    rw [Blocks.get_here]
    by_cases hk_lt : k.toNat < szNat
    · have hk_lt_sv : k.toNat < szv.toNat := by rwa [hszv_nat]
      have hk_bd : rsn.toNat + 3 + k.toNat < vs.arena.length := by omega
      have hk1_lt32 : k.toNat + 1 < 2 ^ 32 := by unfold dimacsBound at hac_lt; omega
      have hk1_bv : (k + 1#32).toNat = k.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt hk1_lt32]
      have hfl1 := hgl.1; have hmcl1 := hgl.2.1
      let StK := BitVec 64 × List (BitVec 32) × List (BitVec 32)
      let ContK : StK → Mem 64 → Prop := fun (ng', ftrl', mclr') m' =>
        ng'.toNat < glue0.toNat ∧ RsnGlueLoopInv h vs glue0 ng' ftrl' mclr' ∧
        (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.level vs.level ⋆
          array (t := i32) h.frame_trail ftrl' ⋆ array (t := i32) h.min_clr mclr' ⋆
          RsnGlueTail hp h ext vs R) m'
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_state1 (α := StK) (fun st => st.1) ContK ?_ ?_
          · intro Js ⟨ng', ftrl', mclr'⟩ m' ⟨hng'_lt, hgl', hm'⟩
            rw [Blocks.get_here]
            clear hw hok
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hL (ng', k + 1#32, ftrl', mclr') m'
                  (by dsimp only; rw [hk1_bv]; omega)
                  ⟨⟨by rw [hk1_bv]; omega, hng'_lt⟩, hgl', hm'⟩
          · intro Js hJs
            by_cases hkv : (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2 < h.cur_vars.toNat
            · have hkv_bv : ((vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd >>> 1#32).setWidth 64) <
                  h.cur_vars := by
                rw [BitVec.lt_def, bv32_setWidth64_toNat, bv32_lshr1_toNat]; exact hkv
              have hkv_lvl : (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2 <
                  vs.level.length := by have := hok.cur_vars_le; rw [hlvl_len]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state1 (α := StK) (fun st => st.1) ContK ?_ ?_
                  · intro Js1 st1 m1 hst1
                    rw [Blocks.get_here]
                    clear hw hok
                    sym => fsteps_nogrp
                  · intro Js1 hJs1
                    let kl_bv := vs.level[(vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat / 2]'
                      hkv_lvl
                    have hk_ar_comm : rsn.toNat + k.toNat + 3 = rsn.toNat + 3 + k.toNat := by omega
                    have hkl_step_lt : (vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                        (1 : BitVec 32)).toNat < vs.level.length := by
                      simp only [hk_ar_comm, bv32_ushr1_toNat]; exact hkv_lvl
                    have hkl_eq_step : kl_bv =
                        vs.level[(vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                          (1 : BitVec 32)).toNat]'hkl_step_lt := by
                      dsimp only [kl_bv]; congr 1
                      simp only [hk_ar_comm, bv32_ushr1_toNat]
                    have hkl_full : h.cur_level.toNat = h.max_vars.toNat → 1 ≤ kl_bv.toNat :=
                      fun hfull => by
                        by_cases h1 : 1 ≤ kl_bv.toNat
                        · exact h1
                        · exfalso
                          have hkl0 : kl_bv.toNat = 0 := by omega
                          have hmv := hok.cur_vars_le
                          let f (L : Nat) : Nat :=
                            if hL : L < h.max_vars.toNat then
                              (vs.trail[(hw.levels_inhabited (L + 1) (by omega)
                                (by omega)).choose]?.getD 0#32).toNat / 2
                            else 0
                          have hinj : ∀ L1 L2, L1 < h.max_vars.toNat → L2 < h.max_vars.toNat →
                              f L1 = f L2 → L1 = L2 := fun L1 L2 hL1 hL2 heq => by
                            have hs1 := (hw.levels_inhabited (L1 + 1) (by omega)
                              (by omega)).choose_spec.2
                            have hs2 := (hw.levels_inhabited (L2 + 1) (by omega)
                              (by omega)).choose_spec.2
                            simp only [f, hL1, hL2, ↓reduceDIte] at heq
                            rw [heq] at hs1; omega
                          have hlt : ∀ L < h.max_vars.toNat, f L < h.cur_vars.toNat :=
                            fun L hL => by
                            simp only [f, hL, ↓reduceDIte]
                            have hs := (hw.levels_inhabited (L + 1) (by omega)
                              (by omega)).choose_spec.1
                            have hlt2 := hw.trail_lits_lt _ hs
                            omega
                          have hmiss : ∀ L < h.max_vars.toNat,
                              f L ≠ (vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd >>>
                                (1 : BitVec 32)).toNat := fun L hL heq => by
                            have hs := (hw.levels_inhabited (L + 1) (by omega)
                              (by omega)).choose_spec.2
                            simp only [f, hL, ↓reduceDIte] at heq
                            rw [bv32_ushr1_toNat] at heq
                            rw [heq] at hs
                            have hkl_v : (vs.level[(vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd).toNat /
                                2]?.getD 0#32).toNat = 0 := by
                              rw [List.getElem?_eq_getElem hkv_lvl, Option.getD_some]
                              exact hkl0
                            omega
                          have hfin := inj_lt_of_missing f hinj hlt hkv hmiss
                          omega
                    by_cases hkl_le : kl_bv.toNat ≤ h.cur_level.toNat
                    · have hkl_le_bv : kl_bv.setWidth 64 ≤ h.cur_level := by
                        rw [BitVec.le_def, bv32_setWidth64_toNat]; exact hkl_le
                      have hfl_k : kl_bv.toNat < ftrl1.length := by omega
                      have hfl_eq : ftrl1[kl_bv.toNat]'hfl_k = ftrl1[kl_bv.toNat]?.getD 0#32 := by
                        rw [List.getElem?_eq_getElem hfl_k, Option.getD_some]
                      by_cases hfl0 : (ftrl1[kl_bv.toNat]?.getD 0#32 &&& pwBinFlag) = 0#32
                      · have hfl0_step :
                            (ftrl1[(vs.level[(vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                              (1 : BitVec 32)).toNat]'hkl_step_lt).toNat]'(by
                                rw [← hkl_eq_step]; exact hfl_k) &&&
                              (2147483648 : BitVec 32)) = (0 : BitVec 32) := by
                          simp only [← hkl_eq_step, hfl_eq]
                          simpa only [pwBinFlag, show (2147483648#32 : BitVec 32) = 2147483648
                            from rfl, show (0#32 : BitVec 32) = 0 from rfl] using hfl0
                        have hst := rsn_glue_step hok hw hgl hng_lt hkl_full hkl_le hfl0
                        have hng1_bv : (ng + (1 : BitVec 64)).toNat = ng.toNat + 1 :=
                          bv64_add1_toNat hst.2.1
                        let ftrl2 := ftrl1.set kl_bv.toNat
                          (ftrl1[kl_bv.toNat]?.getD 0#32 ||| 2147483648#32)
                        have hfl2_eq : ftrl2 = ftrl1.set kl_bv.toNat
                            (ftrl1[kl_bv.toNat]'hfl_k ||| 2147483648#32) := by
                          simp only [ftrl2, hfl_eq]
                        let mclr2 := mclr1.set ng.toNat kl_bv
                        have hgl'_inv : RsnGlueLoopInv h vs glue0 (ng + 1#64) ftrl2 mclr2 := by
                          simpa only [pwBinFlag] using hst.2.2.2.2
                        have hfl2_step : ftrl2 = ftrl1.set
                            (vs.level[(vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                              (1 : BitVec 32)).toNat]'hkl_step_lt).toNat
                            ((ftrl1[(vs.level[(vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                                (1 : BitVec 32)).toNat]'hkl_step_lt).toNat]'(by
                                  rw [← hkl_eq_step]; exact hfl_k)) |||
                              2147483648#32) := by simp only [hfl2_eq, ← hkl_eq_step]
                        have hmcl2_step : mclr2 = mclr1.set ng.toNat
                            (BitVec.setWidth 32 (BitVec.setWidth 64
                              (vs.level[(vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                                (1 : BitVec 32)).toNat]'hkl_step_lt))) := by
                          dsimp only [mclr2]; rw [← hkl_eq_step]; congr 1
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_setWidth, bv32_setWidth64_toNat,
                            Nat.mod_eq_of_lt kl_bv.isLt]
                        clear hw hok
                        by_cases hbrk : glue0.toNat ≤ ng.toNat + 1
                        · have hbrk_bv : glue0 ≤ ng + (1 : BitVec 64) := by
                            rw [BitVec.le_def, hng1_bv]; exact hbrk
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine hB (ng + 1#64, k, ftrl2, mclr2) _ ⟨trivial, hgl'_inv, ?_⟩
                              rename_i hm_s; (iterate 2 fold_pk at hm_s)
                              rw [hfl2_step, hmcl2_step]; fperm hm_s
                        · have hng1_lt : (ng + 1#64).toNat < glue0.toNat := by
                            have : (ng + 1#64).toNat = ng.toNat + 1 := bv64_add1_toNat hst.2.1
                            omega
                          have hnbrk_bv : ¬ glue0 ≤ ng + (1 : BitVec 64) := by
                            rw [BitVec.le_def, hng1_bv]; exact hbrk
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine hJs1 (ng + 1#64, ftrl2, mclr2) _ ⟨hng1_lt, hgl'_inv, ?_⟩
                              rename_i hm_s; (iterate 2 fold_pk at hm_s)
                              rw [hfl2_step, hmcl2_step]; fperm hm_s
                      · have hfl_nz :
                            (ftrl1[(vs.level[(vs.arena[rsn.toNat + k.toNat + 3]'(by omega) >>>
                              (1 : BitVec 32)).toNat]'hkl_step_lt).toNat]'(by
                                rw [← hkl_eq_step]; exact hfl_k) &&&
                              (2147483648 : BitVec 32)) ≠ (0 : BitVec 32) := by
                          simp only [← hkl_eq_step, hfl_eq]
                          simpa only [pwBinFlag, show (2147483648#32 : BitVec 32) = 2147483648
                            from rfl, show (0#32 : BitVec 32) = 0 from rfl] using hfl0
                        clear hw hok
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact hJs1 (ng, ftrl1, mclr1) ml ⟨hng_lt, hgl, hml⟩
                    · have hkl_nle : ¬ kl_bv.setWidth 64 ≤ h.cur_level := by
                        rw [BitVec.le_def, bv32_setWidth64_toNat]; exact hkl_le
                      clear hw hok
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hJs1 (ng, ftrl1, mclr1) ml ⟨hng_lt, hgl, hml⟩
            · have hkv_n : ¬ ((vs.arena[rsn.toNat + 3 + k.toNat]'hk_bd >>> 1#32).setWidth 64) <
                  h.cur_vars := by
                rw [BitVec.lt_def, bv32_setWidth64_toNat, bv32_lshr1_toNat]; exact hkv
              clear hw hok
              sym => fsteps_nogrp; ftactic => exact hJs (ng, ftrl1, mclr1) ml ⟨hng_lt, hgl, hml⟩
    · have hk_n : ¬ k.toNat < szv.toNat := by rwa [hszv_nat]
      clear hw hok
      sym => fsteps_nogrp; ftactic => exact hB (ng, k, ftrl1, mclr1) ml ⟨trivial, hgl, hml⟩
  · intro B L hB hL
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hL (0#64, 0#32, vs.frame_trail, vs.min_clr) _
          ⟨⟨Nat.zero_le _, Nat.lt_trans Nat.zero_lt_one (by simpa [glue0] using hgl_gt1)⟩,
            rsn_glue_init h vs glue0 hok.frame_trail_len hok.min_clr_len_arr, ?_⟩
        dsimp only [RsnArrsMem] at hm; unfold RsnGlueTail; fperm hm

private noncomputable def rsnRedBlockAst {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
  (hp pAr : V i64) (rsn hdr0 szv : V i32) (Js : Tup L [[i32]]) : Expr V L rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
              args := (Arg.var hdr0, Arg.imm 4194304, ()) } fun p_23 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var p_23.fst, Arg.imm 0, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                 args := (Arg.var hdr0, Arg.imm 524287, ()) } fun p_25 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_25.fst, ()) }
    fun p_26 =>
    Expr.group (sig := [[i32, i64]]) (fun _ => Blocks.cons (fun p_27 =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                args := (Arg.var p_27.fst, Arg.imm 27, ()) } fun p_29 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var p_29.fst, Arg.imm 31, ()) } fun p_30 =>
    Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    Expr.jump Js.fst (Arg.var p_27.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ugt i32 Ty.bool rfl,
                args := (Arg.imm 31, Arg.var p_30.fst, ()) } fun p_31 =>
    Expr.jnz (Arg.var p_31.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var rsn, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pAr, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var p_27.fst, Arg.imm 134217727, ()) } fun p_32 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                args := (Arg.imm 31, Arg.imm 27, ()) } fun p_33 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var p_32.fst, Arg.var p_33.fst, ()) } fun p_34 =>
    Expr.store (Arg.var p_34.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 520, ()) } fun p_28 =>
    Expr.load i64 (Arg.var p_28.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool rfl,
                args := (Arg.var ld, Arg.imm 0, ()) } fun p_29 =>
    Expr.jnz (Arg.var p_29.fst)
    (Expr.call (as := [i64, i64]) (bs := []) "kissat_record_glue_used"
    (Arg.var hp, Arg.var p_27.snd.fst, ()) fun _ => Expr.jump Js.fst ())
    (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                args := (Arg.var p_26.fst, Arg.imm 1, ()) } fun p_27 =>
    Expr.jnz (Arg.var p_27.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 80, ()) } fun p_28 =>
    Expr.load i64 (Arg.var p_28.fst) fun ld_5 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 832, ()) } fun p_29 =>
    Expr.load i64 (Arg.var p_29.fst) fun ld_6 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 240, ()) } fun p_30 =>
    Expr.load i64 (Arg.var p_30.fst) fun ld_7 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 776, ()) } fun p_31 =>
    Expr.load i64 (Arg.var p_31.fst) fun ld_8 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 160, ()) } fun p_32 =>
    Expr.load i64 (Arg.var p_32.fst) fun ld_9 =>
    rsnGlueLoopsAst pAr ld_5 ld_6 ld_7 ld_8 ld_9 p_26.fst rsn hdr0 szv Js)
    (Expr.jump Js.fst (Arg.var hdr0, Arg.var p_26.fst, ())))
    (Expr.jump Js.fst (Arg.var hdr0, ()))

private theorem rsn_red_block_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {rsn : BitVec 32} {m : Mem 64} {J : Cont [i32]}
    (hRec : Γ.Has "kissat_record_glue_used" Spec.Tiers.recordGlueUsedSpec)
    (hm6 : M6Geom hp ext) (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      RsnArrsMem h vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
        vs.work_stk1 ⋆ R) m)
    (hJ : ∀ st m1, RsnRedInv F0 F_cur cut hp h ext vs R st m1 → J (st.2.2.2, ()) m1) :
    let hdr0 := arenaHdr vs.arena rsn.toNat
    let szv := BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat)
    wp Γ Q X (rsnRedBlockAst hp h.arena rsn hdr0 szv (J, ())) m := by
  intro hdr0 szv
  have hal_arr := hok.arena_len_arr; have hal_le := hok.arena_len_le
  have hwf := hw.arena.refs_wf rsn.toNat href
  have h0_lt : rsn.toNat < vs.arena.length := by omega
  have hhdr_eq0 : vs.arena[rsn.toNat]'h0_lt = hdr0 := by
    dsimp only [hdr0]; unfold arenaHdr; rw [List.getElem?_eq_getElem h0_lt, Option.getD_some]
  unfold rsnRedBlockAst
  by_cases hred : (hdr0 &&& 4194304#32) ≠ 0#32
  · sym =>
    fsteps_nogrp
    ftactic =>
        refine wp_join_state (ts := [i32, i64]) (fun st => (st.2.2.1, st.2.2.2, ()))
          (RsnGlueInv F0 F_cur cut hp h ext vs rsn R) ?_ ?_
        · intro J1 ⟨ar_g, mclr_g, hdr_g, glue_g⟩ m_g hgl_i
          rcases hgl_i with ⟨hhdr_eq, _, har_g, hmclr_g, hw_g, hrefs_g, hcl_g, hm_g⟩
          rw [Blocks.get_here]
          have hr_g : rsn.toNat ∈ arenaClauseRefs h ar_g := by rw [hrefs_g]; exact href
          have hwf_g := hw_g.arena.refs_wf rsn.toNat hr_g
          have hr0_g : rsn.toNat < ar_g.length := by omega
          have h_ar_hdr : ar_g[rsn.toNat]'hr0_g = arenaHdr ar_g rsn.toNat := by
            unfold arenaHdr; rw [List.getElem?_eq_getElem hr0_g, Option.getD_some]
          dsimp only [RsnArrsMem] at hm_g
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state0 (α := List (BitVec 64))
                (RsnProbeInv hp h ext vs ar_g mclr_g R) ?_ ?_
              · intro J2 ext1 m_p ⟨hm6_1, hwb1, hm_p⟩
                clear hm_g
                rw [Blocks.get_here]
                dsimp only [RsnArrsMem] at hm_p
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join0 (fun m_u => RsnRedInv F0 F_cur cut hp h ext vs R
                      (ext1, ar_g, mclr_g, hdr_g) m_u ∨
                      ∃ hdr_u, RsnRedInv F0 F_cur cut hp h ext vs R
                        (ext1, ar_g.set rsn.toNat hdr_u, mclr_g, hdr_g) m_u)
                      (fun _ m_u hm_u => by
                        rw [Blocks.get_here]
                        rcases hm_u with h0 | ⟨hdr_u, h1⟩
                        · sym => fsteps_nogrp; ftactic => exact hJ _ m_u h0
                        · sym => fsteps_nogrp; ftactic => exact hJ _ m_u h1)
                      (fun J3 hJ3 => by
                        by_cases hold_u : ((hdr_g >>> 27#32) &&& 31#32).toNat < 31
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hupd := rsn_arena_upd_usage hw_g har_g hal_le hr_g
                              dsimp only at hupd; rw [← hhdr_eq] at hupd
                              let hdr_u := (hdr_g &&& 0x07FFFFFF#32) ||| (31#32 <<< 27)
                              refine Or.inr ⟨hdr_u, hm6_1, hwb1, hupd.1, hmclr_g,
                                rsn_cutCore_min_clr hupd.2.1, hupd.2.2.1.trans hrefs_g,
                                fun r hr => ?_, ?_⟩
                              · have hr' := hrefs_g ▸ hr
                                have ⟨hs, hg, hl⟩ := hupd.2.2.2 r hr'
                                have ⟨hs0, hg0, hl0⟩ := hcl_g r hr
                                exact ⟨hs.trans hs0, hg.trans hg0, hl.trans hl0⟩
                              · rename_i hm_s; fold_pk at hm_s
                                dsimp only [RsnArrsMem, hdr_u]; fperm hm_s
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact Or.inl ⟨hm6_1, hwb1, har_g, hmclr_g, hw_g,
                                hrefs_g, hcl_g, hm_p⟩)
              · intro J2 hJ2
                by_cases hpr : h.probing = 0#64
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec
                      dsimp only [LeanQbe.T.vals, Arg.val]
                      apply hRec
                      refine ⟨h, ext, _, hm6, by fperm, ?_⟩
                      intro ext1 m1 hm6_1 hi1 hwb1 hm1
                      refine hJ2 ext1 m1 ⟨hm6_1, fun h0 => ⟨hi1, hwb1 h0⟩, ?_⟩
                      dsimp only [RsnArrsMem]; fperm
                · sym =>
                  fsteps_nogrp; ftactic => exact hJ2 ext m_g ⟨hm6, M6ExtW2aRel.refl ext, hm_g⟩
        · intro J1 hJ1
          have hgl_lt : ((hdr0 &&& phGlueMask).setWidth 64).toNat < 2 ^ 19 := by
            rw [bv32_setWidth64_toNat]; exact bv32_and_glue19_lt hdr0
          by_cases hgl1 : 1 < ((hdr0 &&& 524287#32).setWidth 64).toNat
          · sym =>
            fsteps_nogrp
            ftactic =>
                exact rsn_glue_loops_wp hok hw href hm
                  (by change 1 < ((hdr0 &&& 524287#32).setWidth 64).toNat; exact hgl1) hJ1
          · sym =>
            fsteps_nogrp
            ftactic =>
                exact hJ1 (vs.arena, vs.min_clr, hdr0, (hdr0 &&& 524287#32).setWidth 64) m
                  ⟨rfl, hgl_lt, hal_arr, hok.min_clr_len_arr, hw, rfl,
                    fun _ _ => ⟨rfl, rfl, rfl⟩, hm⟩
  · sym =>
    fsteps_nogrp
    ftactic =>
        exact hJ (ext, vs.arena, vs.min_clr, hdr0) m
          ⟨hm6, M6ExtW2aRel.refl ext, hal_arr, hok.min_clr_len_arr, hw, rfl,
            fun _ _ => ⟨rfl, rfl, rfl⟩, hm⟩

private noncomputable def rsnLitLoopAst {V : Ty → Type} {L : List Ty → Type}
  (hp pAr : V i64) (rsn skip_var szv : V i32) : Expr V L [.bool] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 72, ()) }
    fun p_24 => Expr.load i64 (Arg.var p_24.fst) fun ld_5 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 80, ()) }
    fun p_25 => Expr.load i64 (Arg.var p_25.fst) fun ld_6 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 136, ()) }
    fun p_26 => Expr.load i64 (Arg.var p_26.fst) fun ld_7 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 848, ()) }
    fun p_27 => Expr.load i64 (Arg.var p_27.fst) fun ld_8 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 776, ()) }
    fun p_28 => Expr.load i64 (Arg.var p_28.fst) fun ld_9 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 160, ()) }
    fun p_29 => Expr.load i64 (Arg.var p_29.fst) fun ld_10 =>
    Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ld_10, ()) } fun p_30 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1136, ()) }
    fun p_31 => Expr.load i64 (Arg.var p_31.fst) fun ld_11 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1144, ()) }
    fun p_32 => Expr.load i64 (Arg.var p_32.fst) fun ld_12 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 272, ()) }
    fun p_33 => Expr.load i64 (Arg.var p_33.fst) fun ld_13 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 184, ()) }
    fun p_34 => Expr.load i64 (Arg.var p_34.fst) fun ld_14 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 192, ()) }
    fun p_35 => Expr.load i64 (Arg.var p_35.fst) fun ld_15 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var rsn, ()) } fun p_36 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_36.fst, Arg.imm 3, ()) }
    fun p_37 =>
    Expr.group (sig := [[i64, i64, i64, i64, i64, i32]]) (fun Js => Blocks.cons (fun p_38 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
                args := (Arg.var p_38.snd.snd.snd.snd.snd.fst, Arg.var szv, ()) } fun p_39 =>
    Expr.jnz (Arg.var p_39.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var p_38.snd.snd.snd.snd.snd.fst, ()) } fun p_40 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_37.fst, Arg.var p_40.fst, ()) } fun p_41 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_41.fst, Arg.imm 4, ()) } fun p_42 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pAr, Arg.var p_42.fst, ()) } fun p_43 =>
    Expr.load i32 (Arg.var p_43.fst) fun ld =>
    Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32, args := (Arg.var ld, Arg.imm 1, ()) }
    fun p_44 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_44.fst, ()) }
    fun p_45 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                args := (Arg.var p_45.fst, Arg.var ld_9, ()) } fun p_46 =>
    Expr.jnz (Arg.var p_46.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1136, ()) } fun p_47 =>
    Expr.store (Arg.var p_38.fst) (Arg.var p_47.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1144, ()) } fun p_48 =>
    Expr.store (Arg.var p_38.snd.fst) (Arg.var p_48.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 272, ()) } fun p_49 =>
    Expr.store (Arg.var p_38.snd.snd.fst) (Arg.var p_49.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 184, ()) } fun p_50 =>
    Expr.store (Arg.var p_38.snd.snd.snd.fst) (Arg.var p_50.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 192, ()) } fun p =>
    Expr.store (Arg.var p_38.snd.snd.snd.snd.fst) (Arg.var p.fst) (
    Expr.ret (Arg.imm false, ())))))))
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_44.fst, ()) }
    fun p_47 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_47.fst, Arg.imm 4, ()) } fun p_48 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld_6, Arg.var p_48.fst, ()) } fun p_49 =>
    Expr.load i32 (Arg.var p_49.fst) fun ld_16 =>
    Expr.group (sig := [[i64, i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_38.snd.snd.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_50 =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
    Arg.var p.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst,
    Arg.var p_50.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var ld_16, Arg.imm 0, ()) } fun p_50 =>
    Expr.jnz (Arg.var p_50.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ugt i32 Ty.bool rfl,
                 args := (Arg.var ld_16, Arg.var p_30.fst, ()) } fun p_51 =>
    Expr.jnz (Arg.var p_51.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1136, ()) } fun p_52 =>
    Expr.store (Arg.var p_38.fst) (Arg.var p_52.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1144, ()) } fun p_53 =>
    Expr.store (Arg.var p_38.snd.fst) (Arg.var p_53.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 272, ()) } fun p_54 =>
    Expr.store (Arg.var p_38.snd.snd.fst) (Arg.var p_54.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 184, ()) } fun p_55 =>
    Expr.store (Arg.var p_38.snd.snd.snd.fst) (Arg.var p_55.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 192, ()) } fun p =>
    Expr.store (Arg.var p_38.snd.snd.snd.snd.fst) (Arg.var p.fst) (
    Expr.ret (Arg.imm false, ())))))))
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p_38.fst, Arg.imm 1, ()) } fun p_52 =>
    Expr.group (sig := [[i64, i64, i64, i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p_52.fst, Arg.var p.fst, Arg.var p.snd.fst,
    Arg.var p.snd.snd.fst, Arg.var p.snd.snd.snd.fst, ())) Blocks.nil)
    fun Js =>
    rsnLitCheckMarkAst hp ld_5 ld_7 ld_8 ld_9 p_52.fst p_38.snd.fst
    p_38.snd.snd.fst p_38.snd.snd.snd.fst p_38.snd.snd.snd.snd.fst
    p_30.fst ld ld_16 p_44.fst skip_var Js.fst))
    (Expr.jump Js.fst (Arg.var p_38.fst, Arg.var p_38.snd.fst, Arg.var p_38.snd.snd.fst,
    Arg.var p_38.snd.snd.snd.fst, Arg.var p_38.snd.snd.snd.snd.fst, ()))))
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1136, ()) } fun p_40 =>
    Expr.store (Arg.var p_38.fst) (Arg.var p_40.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1144, ()) } fun p_41 =>
    Expr.store (Arg.var p_38.snd.fst) (Arg.var p_41.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 272, ()) } fun p_42 =>
    Expr.store (Arg.var p_38.snd.snd.fst) (Arg.var p_42.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 184, ()) } fun p_43 =>
    Expr.store (Arg.var p_38.snd.snd.snd.fst) (Arg.var p_43.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 192, ()) } fun p =>
    Expr.store (Arg.var p_38.snd.snd.snd.snd.fst) (Arg.var p.fst) (
    Expr.ret (Arg.imm true, ())))))))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var ld_11, Arg.var ld_12, Arg.var ld_13, Arg.var ld_14, Arg.var ld_15,
    Arg.imm 0, ())

private abbrev RsnLoopSt :=
  Nat × List (BitVec 8) × List (BitVec 32) × List (BitVec 32) ×
    Nat × Nat × Nat × BitVec 64 × BitVec 64

private abbrev rsnLoopProj : RsnLoopSt → Tup Val [i64, i64, i64, i64, i64, i32] :=
  fun (i, _, _, _, mcl, tc, tl, ant, res) =>
    (ant, res, BitVec.ofNat 64 mcl, BitVec.ofNat 64 tc, BitVec.ofNat 64 tl, BitVec.ofNat 32 i, ())

private def RsnLitTail (hp : BitVec 64) (h : FullHdr) (ext1 : List (BitVec 64))
    (vs : ArrVals) (mclr1 : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
    array (t := i32) h.frame_trail vs.frame_trail ⋆ array (t := i32) h.min_clr mclr1 ⋆ R

private abbrev RsnLitInv (h : FullHdr) (vs : ArrVals) (hp : BitVec 64) (ext1 : List (BitVec 64))
    (ar1 mclr1 : List (BitVec 32)) (R : Mem 64 → Prop) (rsn skip_var : BitVec 32)
    (szNat : Nat) (st : RsnLoopSt) (m : Mem 64) : Prop :=
  let (i, mrkF, tmpF, ws1F, mclF, tcF, tlF, antF, resF) := st
  RsnLitLoopInv h vs rsn skip_var szNat i mrkF tmpF ws1F mclF tcF tlF antF resF ∧
  (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.level vs.level ⋆
    array (t := i8) h.mark mrkF ⋆ array (t := i32) h.tmp_lits tmpF ⋆
    array (t := i32) h.work_stk1 ws1F ⋆ RsnLitTail hp h ext1 vs mclr1 R) m

private abbrev RsnContASt :=
  List (BitVec 8) × List (BitVec 32) × List (BitVec 32) × Nat × Nat × Nat × BitVec 64 × BitVec 64

private abbrev RsnContRSt :=
  List (BitVec 8) × List (BitVec 32) × List (BitVec 32) × Nat × Nat × Nat × BitVec 64

private abbrev RsnContTSt := List (BitVec 32) × Nat × Nat

private theorem rsn_lit_unmarked_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext ext1 : List (BitVec 64)} {vs : ArrVals}
    {ar1 mclr1 : List (BitVec 32)} {R : Mem 64 → Prop} {rsn skip_var : BitVec 32}
    {szNat i : Nat} {mrkF mrk_new : List (BitVec 8)} {tmpF ws1F : List (BitVec 32)}
    {mclF tcF tlF : Nat} {antF resF : BitVec 64} {l_bv vlvl pVar : BitVec 32}
    {J2 : Cont [i64, i64, i64, i64]} {mF : Mem 64}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32)
    (hm6_1 : M6Geom hp ext1) (hwb1 : M6ExtW2aRel ext ext1)
    (hok : AnalyzeRsnOk h vs) (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (_href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (har1_len : ar1.length = h.arena_cap.toNat) (hmclr1_len : mclr1.length = h.max_vars.toNat)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar1, min_clr := mclr1 })
    (hrefs1 : arenaClauseRefs h ar1 = arenaClauseRefs h vs.arena)
    (hcl1 : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar1 r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar1 r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar1 r = arenaClauseLits vs.arena r)
    (hinv : RsnLitLoopInv h vs rsn skip_var szNat i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hsz_eq : szNat = arenaClauseSize vs.arena rsn.toNat)
    (hi_lt : i < szNat) (har_bd0 : rsn.toNat + 3 + szNat ≤ vs.arena.length)
    (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = szNat)
    (hcv : l_bv.toNat / 2 < h.cur_vars.toNat)
    (hpVar : pVar = BitVec.ofNat 32 (l_bv.toNat / 2))
    (hv_sk : l_bv.toNat / 2 ≠ skip_var.toNat) (hmrk0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8)
    (hv_lvl : l_bv.toNat / 2 < vs.level.length)
    (hvl_eq : vs.level[l_bv.toNat / 2]'hv_lvl = vlvl)
    (hvl_pos : 0 < vlvl.toNat) (hvl_le : vlvl.toNat ≤ h.cur_level.toNat)
    (hm2 : (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i8) h.mark mrk_new ⋆ array (t := i32) h.tmp_lits tmpF ⋆
      array (t := i32) h.work_stk1 ws1F ⋆ RsnLitTail hp h ext1 vs mclr1 R) mF)
    (hmrk_new : mrk_new = mrkF.set (l_bv.toNat / 2) 1#8)
    (hJ2 : ∀ (st : RsnContRSt) m',
      RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
        (i + 1, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
          st.2.2.2.2.2.1, antF + 1#64, st.2.2.2.2.2.2) m' →
      J2 (st.2.2.2.2.2.2, BitVec.ofNat 64 st.2.2.2.1,
        BitVec.ofNat 64 st.2.2.2.2.1, BitVec.ofNat 64 st.2.2.2.2.2.1, ()) m')
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    wp Γ Q X (rsnLitUnmarkedAst hp h.tmp_lits h.work_stk1 h.cur_vars (antF + 1#64) resF
      (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
      (h.cur_level.truncate 32) l_bv vlvl pVar J2) mF := by
  subst hsz_eq
  subst hmrk_new
  have hmv_lt := hok.max_vars_lt; have hcv_le := hok.cur_vars_le
  have hcl32 : h.cur_level.toNat < 2 ^ 32 := by
    have := hw1.cur_level_le; have := hok.trail_end_le
    unfold dimacsBound at hmv_lt; omega
  have hcv_le := hok.cur_vars_le
  have hv_eq_mrk : l_bv.toNat / 2 < mrkF.length := by rw [hinv.mrk_len]; omega
  let mrk2 := mrkF.set (l_bv.toNat / 2) 1#8
  let ws1_2 := ws1F.set mclF (BitVec.ofNat 32 (l_bv.toNat / 2))
  have hpush := anaMarksCov_push
    (h := anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) antF resF)
    hmv_lt hcv_le hinv.mrk_len hinv.ws1_len hinv.cov hcv hmrk0
    (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hmcl_lt : mclF < h.cur_vars.toNat := by
    have h1 := hpush.1
    rw [anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64, anaLitHdr_cur_vars] at h1
    exact h1
  have hmcl_bv : BitVec.ofNat 64 mclF < h.cur_vars := by
    rw [BitVec.lt_def, bv64_ofNat_toNat hinv.mcl_lt64]; exact hmcl_lt
  have hmcl64 : mclF + 1 < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have hmcl1_eq : BitVec.ofNat 64 mclF + (1 : BitVec 64) = BitVec.ofNat 64 (mclF + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1 : BitVec 64) = 1#64 from rfl,
      bv64_add1_toNat (by rw [bv64_ofNat_toNat hinv.mcl_lt64]; exact hmcl64),
      bv64_ofNat_toNat hinv.mcl_lt64, bv64_ofNat_toNat hmcl64]
  have hws1_mcl : mclF < ws1F.length := by rw [hinv.ws1_len]; omega
  have hm_eq : mrkF.set (l_bv.toNat / 2) 1#8 = mrk2 := rfl
  unfold rsnLitUnmarkedAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (t := i64) (α := List (BitVec 32))
        (fun _ => BitVec.ofNat 64 (mclF + 1))
        (fun w m' => w = ws1_2 ∧
          (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.level vs.level ⋆
            array (t := i8) h.mark mrk2 ⋆ array (t := i32) h.tmp_lits tmpF ⋆
            array (t := i32) h.work_stk1 w ⋆ RsnLitTail hp h ext1 vs mclr1 R) m')
        ?_ ?_
      · intro J3 ws_k mk ⟨hws_eq, hmk⟩
        subst hws_eq
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state (ts := [i64, i64]) (α := RsnContTSt)
              (fun st => (BitVec.ofNat 64 st.2.1, BitVec.ofNat 64 st.2.2, ()))
              (fun (t', tc', tl') mt =>
                RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var (arenaClauseSize vs.arena rsn.toNat)
                  (i + 1, mrk2, t', ws1_2, mclF + 1, tc', tl',
                    antF + 1#64, resF + 1#64) mt)
              (fun J4 ⟨t', tc', tl'⟩ mt hst4 => by
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hJ2 (mrk2, t', ws1_2, mclF + 1, tc', tl', resF + 1#64) mt hst4)
              (fun J4 hJ4 => by
                have hvl_pos' : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat := by
                  rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]
                  exact hvl_pos
                by_cases hcur : vlvl.toNat = h.cur_level.toNat
                · have hcur_bv : vlvl = h.cur_level.truncate 32 := by
                    apply BitVec.eq_of_toNat_eq
                    change vlvl.toNat = h.cur_level.toNat % 2 ^ 32
                    rw [Nat.mod_eq_of_lt hcl32]; exact hcur
                  have hvl_eq' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat =
                      h.cur_level.toNat := by
                    rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hcur
                  have hsc := rsn_lit_loop_step_cur_lvl hok htc_fit hinv hi_lt hl_src rfl
                    har_bd0 hcv hv_sk hmrk0 hvl_eq' hvl_pos'
                  have htc1 : BitVec.ofNat 64 tcF + (1 : BitVec 64) =
                      BitVec.ofNat 64 (tcF + 1) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [show (1 : BitVec 64) = 1#64 from rfl,
                      bv64_add1_toNat (by
                        rw [bv64_ofNat_toNat hinv.tc_lt64]; exact hsc.2.2.2.1),
                      bv64_ofNat_toNat hinv.tc_lt64, bv64_ofNat_toNat hsc.2.2.2.1]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [htc1]
                      refine hJ4 (tmpF, tcF + 1, tlF) _ ⟨hsc.2.2.2.2.2, ?_⟩
                      fperm
                · have hcur_nbv : vlvl ≠ h.cur_level.truncate 32 := fun heq => hcur (by
                    have hto := congrArg BitVec.toNat heq
                    change vlvl.toNat = h.cur_level.toNat % 2 ^ 32 at hto
                    rw [Nat.mod_eq_of_lt hcl32] at hto; exact hto)
                  have hvl_lt' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat <
                      h.cur_level.toNat := by
                    rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]
                    exact Nat.lt_of_le_of_ne hvl_le hcur
                  by_cases htl_lt : tlF < h.cur_vars.toNat
                  · have htl_bv : BitVec.ofNat 64 tlF < h.cur_vars := by
                      rw [BitVec.lt_def, bv64_ofNat_toNat hinv.tl_lt64]; exact htl_lt
                    have hlow := rsn_lit_loop_step_low_lvl hok hinv hi_lt hl_src rfl har_bd0
                      hcv hv_sk hmrk0 hvl_pos' hvl_lt' htl_lt
                    have htl1 : BitVec.ofNat 64 tlF + (1 : BitVec 64) =
                        BitVec.ofNat 64 (tlF + 1) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [show (1 : BitVec 64) = 1#64 from rfl,
                        bv64_add1_toNat (by
                          rw [bv64_ofNat_toNat hinv.tl_lt64]; exact hlow.2.2.2.2.2.1),
                        bv64_ofNat_toNat hinv.tl_lt64, bv64_ofNat_toNat hlow.2.2.2.2.2.1]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [htl1]
                        rename_i hm_s; fold_pk at hm_s
                        refine hJ4 (tmpF.set tlF l_bv, tcF, tlF + 1) _
                          ⟨hlow.2.2.2.2.2.2, fperm% hm_s⟩
                  · have htl_ge_bv : h.cur_vars ≤ BitVec.ofNat 64 tlF := by
                      rw [BitVec.le_def, bv64_ofNat_toNat hinv.tl_lt64]
                      exact Nat.le_of_not_gt htl_lt
                    unfold RsnLitTail at hmk
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hcov2 : AnaMarksCov (anaLitHdr h (BitVec.ofNat 64 (mclF + 1))
                            (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
                            (antF + 1#64) (resF + 1#64)) mrk2 ws1_2 := by
                          have h2 := hpush.2
                          rw [anaLitHdr_set_min_clr_len, anaLitHdr_min_clr_len,
                            bv64_ofNat_toNat hinv.mcl_lt64, ← BitVec.ofNat_add] at h2
                          exact anaMarksCov_anaLitHdr_frame h2
                        have hmk_v : mrk2[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                          rw [List.getElem?_set_self hv_eq_mrk, Option.getD_some]; decide
                        have hl_mem : l_bv.toNat ∈ arenaClauseLits vs.arena rsn.toNat :=
                          (mem_arenaClauseLits_iff har_bd0).mpr ⟨i, hi_lt, by rw [hl_src]; rfl⟩
                        have hpre2 : RsnStepPre h vs (arenaClauseLits vs.arena rsn.toNat)
                            skip_var mrk2 tmpF tcF tlF (resF + 1#64) := by
                          refine rsn_comb_step hinv.tl_ge (Nat.le_refl _) (by omega)
                            hinv.tc_ge hl_mem hinv.pre
                            (fun w _ hnz => by
                              rw [List.getElem?_set_ne (fun heq => by
                                subst heq; exact absurd hmrk0 hnz)])
                            (fun _ _ => rfl) (fun w _ hm1 hmnz => ?_)
                            (fun _ hj1 hj2 => by omega) ?_ ?_
                          · by_cases hvw : l_bv.toNat / 2 = w
                            · subst hvw; exact ⟨rfl, hv_sk, hvl_pos', Nat.le_of_lt hvl_lt'⟩
                            · rw [List.getElem?_set_ne hvw] at hmnz; exact absurd hm1 hmnz
                          · rw [ite_eq_left ⟨hcv, hmrk0, hmk_v⟩]
                          · rw [ite_eq_right (fun hC => absurd hC.2.2.2 (Nat.ne_of_lt hvl_lt')),
                              Nat.add_zero]
                        refine rsn_ret_post (i := 0) hne hlarge hok hcov0 hm6_1 hwb1 hw1
                          har1_len hmclr1_len hrefs1 hcl1
                          (by rw [List.length_set]; exact hinv.mrk_len) hinv.tmp_len
                          (by rw [List.length_set]; exact hinv.ws1_len) (by omega)
                          hinv.tl_ge hinv.tl_le hinv.tc_ge hinv.tc_lt64 hmcl64 hinv.tl_lt64
                          hcov2 hpre2 (fun hf => by cases hf) ?_ hQ
                        rw [← anaLitHdr_eq_stores, arrSet_unpack_analyzeRsn]; fperm)
      · intro J3 hJ3
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hmcl1_eq]
            refine hJ3 ws1_2 _ ⟨rfl, ?_⟩
            rename_i hm_s; (iterate 2 fold_pk at hm_s)
            dsimp only [ws1_2, mrk2]; rw [← hpVar]; fperm hm_s

private theorem rsn_lit_skip_or_mark_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext ext1 : List (BitVec 64)} {vs : ArrVals}
    {ar1 mclr1 : List (BitVec 32)} {R : Mem 64 → Prop} {rsn skip_var : BitVec 32}
    {szNat i : Nat} {mrkF : List (BitVec 8)} {tmpF ws1F : List (BitVec 32)}
    {mclF tcF tlF : Nat} {antF resF : BitVec 64} {l_bv vlvl pVar : BitVec 32}
    {J2 : Cont [i64, i64, i64, i64]} {mF : Mem 64}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32)
    (hm6_1 : M6Geom hp ext1) (hwb1 : M6ExtW2aRel ext ext1)
    (hok : AnalyzeRsnOk h vs) (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (har1_len : ar1.length = h.arena_cap.toNat) (hmclr1_len : mclr1.length = h.max_vars.toNat)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar1, min_clr := mclr1 })
    (hrefs1 : arenaClauseRefs h ar1 = arenaClauseRefs h vs.arena)
    (hcl1 : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar1 r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar1 r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar1 r = arenaClauseLits vs.arena r)
    (hinv : RsnLitLoopInv h vs rsn skip_var szNat i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hsz_eq : szNat = arenaClauseSize vs.arena rsn.toNat)
    (hi_lt : i < szNat) (har_bd0 : rsn.toNat + 3 + szNat ≤ vs.arena.length)
    (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = szNat)
    (hcv : l_bv.toNat / 2 < h.cur_vars.toNat)
    (hpVar : pVar = BitVec.ofNat 32 (l_bv.toNat / 2))
    (hv_lvl : l_bv.toNat / 2 < vs.level.length)
    (hvl_eq : vs.level[l_bv.toNat / 2]'hv_lvl = vlvl)
    (hvl_pos : 0 < vlvl.toNat) (hvl_le : vlvl.toNat ≤ h.cur_level.toNat)
    (hmF : (array (t := i32) h.arena ar1 ⋆ array (t := i32) h.level vs.level ⋆
      array (t := i8) h.mark mrkF ⋆ array (t := i32) h.tmp_lits tmpF ⋆
      array (t := i32) h.work_stk1 ws1F ⋆ RsnLitTail hp h ext1 vs mclr1 R) mF)
    (hJ2 : ∀ (st : RsnContRSt) m',
      RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
        (i + 1, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
          st.2.2.2.2.2.1, antF + 1#64, st.2.2.2.2.2.2) m' →
      J2 (st.2.2.2.2.2.2, BitVec.ofNat 64 st.2.2.2.1,
        BitVec.ofNat 64 st.2.2.2.2.1, BitVec.ofNat 64 st.2.2.2.2.2.1, ()) m')
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    wp Γ Q X (rsnLitCheckMarkAst hp h.mark h.tmp_lits h.work_stk1 h.cur_vars (antF + 1#64) resF
      (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
      (h.cur_level.truncate 32) l_bv vlvl pVar skip_var J2) mF := by
  have hcv_le := hok.cur_vars_le
  have hv_eq_mrk : l_bv.toNat / 2 < mrkF.length := by rw [hinv.mrk_len]; omega
  have hmrk_eq : mrkF[l_bv.toNat / 2]'hv_eq_mrk = mrkF[l_bv.toNat / 2]?.getD 0#8 := by
    rw [List.getElem?_eq_getElem hv_eq_mrk, Option.getD_some]
  have hvl_pos' : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat := by
    rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hvl_pos
  have hvl_le' : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := by
    rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some, hvl_eq]; exact hvl_le
  have hpVar_toNat : pVar.toNat = l_bv.toNat / 2 := by
    rw [hpVar, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := l_bv.isLt; omega)]
  have hm_idx_eq : (pVar.setWidth 64).toNat = l_bv.toNat / 2 := by
    rw [bv32_setWidth64_toNat, hpVar_toNat]
  have hm_idx_bv : (pVar.setWidth 64).toNat < mrkF.length := by rw [hm_idx_eq]; exact hv_eq_mrk
  unfold rsnLitCheckMarkAst
  by_cases hv_sk : l_bv.toNat / 2 = skip_var.toNat
  · have hveq_bv : pVar = skip_var := by
      apply BitVec.eq_of_toNat_eq; rw [hpVar_toNat]; exact hv_sk
    clear hok hw1 hrefs1 hcl1 hQ hm6_1 hwb1 hcov0
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ2 (mrkF, tmpF, ws1F, mclF, tcF, tlF, resF) _
          ⟨rsn_lit_loop_step_skip_or_marked hinv hi_lt hl_src hfl_len
            har_bd0 hcv hvl_pos' hvl_le' (Or.inl hv_sk), hmF⟩
  · have hne_bv : pVar ≠ skip_var := fun heq => hv_sk (by rw [← hpVar_toNat, heq])
    by_cases hmrk0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8
    · have hm_byte0 : (mrkF[(pVar.setWidth 64).toNat]'hm_idx_bv).setWidth 32 = (0 : BitVec 32) := by
        rw [show mrkF[(pVar.setWidth 64).toNat]'hm_idx_bv = mrkF[l_bv.toNat / 2]'hv_eq_mrk by
              congr 1, hmrk_eq, hmrk0]; rfl
      let mrk_s := mrkF.set (pVar.setWidth 64).toNat (BitVec.truncate 8 (1 : BitVec 32))
      sym =>
        fsteps_nogrp
        ftactic =>
          refine rsn_lit_unmarked_wp (mrk_new := mrk_s) hne hlarge hm6_1 hwb1 hok hcov0 htc_fit
            href har1_len hmclr1_len hw1 hrefs1 hcl1 hinv hsz_eq hi_lt har_bd0 hl_src hfl_len
            hcv hpVar hv_sk hmrk0 hv_lvl hvl_eq hvl_pos hvl_le ?_ ?_ hJ2 hQ
          · rename_i hm_s; fold_pk at hm_s; dsimp only [mrk_s]; fperm hm_s
          · dsimp only [mrk_s]; rw [hm_idx_eq]; rfl
    · have hmrk_b0 : (mrkF[(pVar.setWidth 64).toNat]'hm_idx_bv).setWidth 32 ≠ (0 : BitVec 32) := by
        rw [show mrkF[(pVar.setWidth 64).toNat]'hm_idx_bv = mrkF[l_bv.toNat / 2]'hv_eq_mrk by
              congr 1, hmrk_eq]
        intro heq; apply hmrk0; apply BitVec.eq_of_toNat_eq
        have hto := congrArg BitVec.toNat heq
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
              have := (mrkF[l_bv.toNat / 2]?.getD 0#8).isLt; omega),
          show (0 : BitVec 32).toNat = 0 from rfl] at hto
        exact hto
      clear hok hw1 hrefs1 hcl1 hQ hm6_1 hwb1 hcov0
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hJ2 (mrkF, tmpF, ws1F, mclF, tcF, tlF, resF) _
            ⟨rsn_lit_loop_step_skip_or_marked hinv hi_lt hl_src hfl_len har_bd0 hcv
              hvl_pos' hvl_le' (Or.inr hmrk0), hmF⟩

private theorem rsn_lit_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext ext1 : List (BitVec 64)} {vs : ArrVals}
    {ar1 mclr1 : List (BitVec 32)} {R : Mem 64 → Prop} {rsn skip_var : BitVec 32} {m1 : Mem 64}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32)
    (hm6_1 : M6Geom hp ext1) (hwb1 : M6ExtW2aRel ext ext1)
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (har1_len : ar1.length = h.arena_cap.toNat) (hmclr1_len : mclr1.length = h.max_vars.toNat)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar1, min_clr := mclr1 })
    (hrefs1 : arenaClauseRefs h ar1 = arenaClauseRefs h vs.arena)
    (hcl1 : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar1 r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar1 r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar1 r = arenaClauseLits vs.arena r)
    (hm1 : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
      RsnArrsMem h ar1 vs.level vs.frame_trail mclr1 vs.mark vs.tmp_lits vs.work_stk1 ⋆ R) m1)
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    let szv := BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat)
    wp Γ Q X (rsnLitLoopAst hp h.arena rsn skip_var szv) m1 := by
  intro szv
  have hwf := hw.arena.refs_wf rsn.toNat href
  have hac_lt := hok.arena_cap_lt; have hal_arr := hok.arena_len_arr
  have hal_le := hok.arena_len_le; have hlvl_len := hok.level_len
  have hmv_lt := hok.max_vars_lt; have hcv_le := hok.cur_vars_le
  have hcl32 : h.cur_level.toNat < 2 ^ 32 := by
    have := hw.cur_level_le; have := hok.trail_end_le
    unfold dimacsBound at hmv_lt; omega
  have hcl_trunc : h.cur_level.truncate 32 = BitVec.ofNat 32 h.cur_level.toNat := by
    apply BitVec.eq_of_toNat_eq
    change (h.cur_level.setWidth 32).toNat = (BitVec.ofNat 32 h.cur_level.toNat).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl32]
  let szNat := arenaClauseSize vs.arena rsn.toNat
  have hszv_nat : szv.toNat = szNat := by
    dsimp only [szv, szNat]; unfold dimacsBound at hac_lt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have har_bd0 : rsn.toNat + 3 + szNat ≤ vs.arena.length := by omega
  have har_bd1 : rsn.toNat + 3 + szNat ≤ ar1.length := by omega
  have hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = szNat :=
    arenaClauseLits_length har_bd0
  have hcl_r := hcl1 rsn.toNat href
  have hlits_eq : ∀ k < szNat, ar1[rsn.toNat + 3 + k]? = vs.arena[rsn.toNat + 3 + k]? :=
    rsn_arena_lit_eq hcl_r.2.2 hcl_r.1 rfl har_bd1 har_bd0
  unfold rsnLitLoopAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_state (α := RsnLoopSt) rsnLoopProj (fun st => szNat - st.1)
        (RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat) ?_ ?_
      · intro J hL
        have hmcl_b : BitVec.ofNat 64 h.min_clr_len.toNat = h.min_clr_len := by simp
        have htc_b : BitVec.ofNat 64 h.tmp_cnt.toNat = h.tmp_cnt := by simp
        have htl_b : BitVec.ofNat 64 h.tmp_len.toNat = h.tmp_len := by simp
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [← hmcl_b, ← htc_b, ← htl_b]
            exact hL (0, vs.mark, vs.tmp_lits, vs.work_stk1,
              h.min_clr_len.toNat, h.tmp_cnt.toNat, h.tmp_len.toNat, h.ant_sz, h.res_sz) m1
              ⟨rsn_lit_loop_init hok hcov0,
                by dsimp only [RsnArrsMem] at hm1; unfold RsnLitTail; fperm hm1⟩
      · intro J ⟨i, mrkF, tmpF, ws1F, mclF, tcF, tlF, antF, resF⟩ mF ⟨hinv, hmF⟩ ih
        clear hm1
        dsimp only [RsnLitLoopInv, rsnLoopProj] at hinv hmF ⊢
        rw [Blocks.get_here]
        have hi_32 : (BitVec.ofNat 32 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
          have := hinv.i_le; unfold dimacsBound at hac_lt; omega
        by_cases hi_lt : i < szNat
        · have hi_sv : (BitVec.ofNat 32 i) < szv := by
            rw [BitVec.lt_def, hi_32, hszv_nat]; exact hi_lt
          have hk_bd1 : rsn.toNat + 3 + i < ar1.length := by omega
          have hk_bd0 : rsn.toNat + 3 + i < vs.arena.length := by omega
          let l_bv := ar1[rsn.toNat + 3 + i]'hk_bd1
          have hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv := by
            rw [← hlits_eq i hi_lt, List.getElem?_eq_getElem hk_bd1]
          have hi1_32 : (BitVec.ofNat 32 i + 1#32).toNat = i + 1 := by
            rw [BitVec.toNat_add, hi_32, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt]; unfold dimacsBound at hac_lt; omega
          have hadd1_eq : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
            apply BitVec.eq_of_toNat_eq; rw [hi1_32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
            unfold dimacsBound at hac_lt; omega
          have hadd1_step : BitVec.ofNat 32 i + (1 : BitVec 32) = BitVec.ofNat 32 (i + 1) :=
            hadd1_eq
          have hk_comm_step : rsn.toNat + i % 2 ^ 32 + 3 = rsn.toNat + 3 + i := by
            rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by unfold dimacsBound at hac_lt; omega)]; omega
          have hl_step_bd : rsn.toNat + i % 2 ^ 32 + 3 < ar1.length := by omega
          have hl_step_eq : ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd = l_bv := by
            dsimp only [l_bv]; simp only [hk_comm_step]
          have hsh_step : ((ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
              (1 : BitVec 32)).setWidth 64) = (l_bv >>> (1 : BitVec 32)).setWidth 64 := by
            simp only [hl_step_eq]
          by_cases hcv : l_bv.toNat / 2 < h.cur_vars.toNat
          · have hv_nlt : ¬ h.cur_vars ≤ (ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                (1 : BitVec 32)).setWidth 64 := by
              rw [hsh_step, BitVec.le_def, bv32_setWidth64_toNat, bv32_ushr1_toNat]
              exact Nat.not_le_of_gt hcv
            have hv_lvl : l_bv.toNat / 2 < vs.level.length := by rw [hlvl_len]; omega
            have hv_lvl_step : (ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                (1 : BitVec 32)).toNat < vs.level.length := by
              simp only [hl_step_eq, bv32_ushr1_toNat]; exact hv_lvl
            let vlvl := vs.level[l_bv.toNat / 2]'hv_lvl
            have hvl_step_eq : vs.level[(ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                (1 : BitVec 32)).toNat]'hv_lvl_step = vlvl := by
              dsimp only [vlvl]; simp only [hl_step_eq, bv32_ushr1_toNat]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := RsnContASt)
                  (fun st => (st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2, BitVec.ofNat 64 st.2.2.2.1,
                    BitVec.ofNat 64 st.2.2.2.2.1, BitVec.ofNat 64 st.2.2.2.2.2.1, ()))
                  (fun st m' =>
                    RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
                      (i + 1, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
                        st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2) m')
                  (fun J1 st1 m' hst1 => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [hadd1_step]
                        exact ih (i + 1, st1.1, st1.2.1, st1.2.2.1, st1.2.2.2.1,
                          st1.2.2.2.2.1, st1.2.2.2.2.2.1, st1.2.2.2.2.2.2.1, st1.2.2.2.2.2.2.2)
                          m' (by dsimp only; omega) hst1)
                  (fun J1 hJ1 => by
                    by_cases hvl0 : vlvl.toNat = 0
                    · have hvl0_step : vs.level[(ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                          (1 : BitVec 32)).toNat]'hv_lvl_step = (0 : BitVec 32) := by
                        rw [hvl_step_eq]; exact BitVec.eq_of_toNat_eq hvl0
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hvl_z : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat = 0 := by
                            rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]; exact hvl0
                          exact hJ1 (mrkF, tmpF, ws1F, mclF, tcF, tlF, antF, resF) _
                            ⟨rsn_lit_loop_step_zero hinv hi_lt hl_src hfl_len har_bd0 hcv hvl_z,
                              hmF⟩
                    · have hvl_pos : 0 < vlvl.toNat := Nat.pos_of_ne_zero hvl0
                      have hvl_nz_step : vs.level[(ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                          (1 : BitVec 32)).toNat]'hv_lvl_step ≠ (0 : BitVec 32) := by
                        rw [hvl_step_eq]; exact fun h0 => hvl0 (congrArg BitVec.toNat h0)
                      by_cases hvl_gt : h.cur_level.toNat < vlvl.toNat
                      · have hgt_bv : h.cur_level.truncate 32 <
                            vs.level[(ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                              (1 : BitVec 32)).toNat]'hv_lvl_step := by
                          rw [hvl_step_eq, BitVec.lt_def]
                          change h.cur_level.toNat % 2 ^ 32 < vlvl.toNat
                          rw [Nat.mod_eq_of_lt hcl32]; exact hvl_gt
                        unfold RsnLitTail at hmF
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine rsn_lit_loop_fail_post hne hlarge hok hcov0 hm6_1 hwb1 hw1
                              har1_len hmclr1_len hrefs1 hcl1 hinv ?_ hQ
                            rw [← anaLitHdr_eq_stores, arrSet_unpack_analyzeRsn]; fperm
                      · have hvl_le : vlvl.toNat ≤ h.cur_level.toNat := Nat.le_of_not_gt hvl_gt
                        have hng_bv : ¬ h.cur_level.truncate 32 <
                            vs.level[(ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                              (1 : BitVec 32)).toNat]'hv_lvl_step := by
                          rw [hvl_step_eq, BitVec.lt_def]
                          change ¬ h.cur_level.toNat % 2 ^ 32 < vlvl.toNat
                          rw [Nat.mod_eq_of_lt hcl32]; exact hvl_gt
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state (ts := [i64, i64, i64, i64]) (α := RsnContRSt)
                              (fun st => (st.2.2.2.2.2.2, BitVec.ofNat 64 st.2.2.2.1,
                                BitVec.ofNat 64 st.2.2.2.2.1, BitVec.ofNat 64 st.2.2.2.2.2.1, ()))
                              (fun st m' =>
                                RsnLitInv h vs hp ext1 ar1 mclr1 R rsn skip_var szNat
                                  (i + 1, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
                                    st.2.2.2.2.2.1, antF + 1#64, st.2.2.2.2.2.2) m')
                              (fun J2 st2 m' hst2 => by
                                rw [Blocks.get_here]
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hJ1 (st2.1, st2.2.1, st2.2.2.1, st2.2.2.2.1,
                                      st2.2.2.2.2.1, st2.2.2.2.2.2.1, antF + 1#64,
                                      st2.2.2.2.2.2.2) m' hst2)
                              (fun J2 hJ2 => by
                                have hk_bv_comm :
                                    rsn.toNat + i + 3 =
                                    rsn.toNat + 3 + i := by omega
                                have hl_bv_bd :
                                    rsn.toNat + i + 3 < ar1.length := by
                                  omega
                                have hl_bv_eq :
                                    ar1[rsn.toNat + i + 3]'hl_bv_bd =
                                      l_bv := by dsimp only [l_bv]; simp only [hk_bv_comm]
                                have hpVar_eq : l_bv >>> (1 : BitVec 32) =
                                    BitVec.ofNat 32 (l_bv.toNat / 2) := by
                                  apply BitVec.eq_of_toNat_eq; have := l_bv.isLt
                                  rw [bv32_ushr1_toNat, BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega)]
                                dsimp only
                                simp only [hl_bv_eq]
                                exact rsn_lit_skip_or_mark_wp hne hlarge hm6_1 hwb1 hok hcov0
                                  htc_fit href har1_len hmclr1_len hw1 hrefs1 hcl1 hinv rfl hi_lt
                                  har_bd0 hl_src hfl_len hcv hpVar_eq hv_lvl
                                  (by congr 1) hvl_pos hvl_le hmF hJ2 hQ))
          · have hv_ge : h.cur_vars ≤ (ar1[rsn.toNat + i % 2 ^ 32 + 3]'hl_step_bd >>>
                (1 : BitVec 32)).setWidth 64 := by
              rw [hsh_step, BitVec.le_def, bv32_setWidth64_toNat, bv32_ushr1_toNat]
              exact Nat.le_of_not_gt hcv
            unfold RsnLitTail at hmF
            sym =>
              fsteps_nogrp
              ftactic =>
                refine rsn_lit_loop_fail_post hne hlarge hok hcov0 hm6_1 hwb1 hw1
                  har1_len hmclr1_len hrefs1 hcl1 hinv ?_ hQ
                rw [← anaLitHdr_eq_stores, arrSet_unpack_analyzeRsn]; fperm
        · have hi_eq : i = szNat :=
            Nat.le_antisymm hinv.i_le (Nat.not_lt.mp hi_lt)
          have hi_nsv : ¬ BitVec.ofNat 32 i < szv := by
            rw [BitVec.lt_def, hi_32, hszv_nat]; exact hi_lt
          unfold RsnLitTail at hmF
          sym =>
            fsteps_nogrp
            ftactic =>
              refine rsn_lit_loop_done_post hne hlarge hok hcov0 hm6_1 hwb1 hw1
                har1_len hmclr1_len hrefs1 hcl1 hinv hi_eq har_bd0 ?_ hQ
              rw [← anaLitHdr_eq_stores, arrSet_unpack_analyzeRsn]; fperm

private theorem rsn_large_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {rsn skip_var : BitVec 32} {m : Mem 64}
    (hRec : Γ.Has "kissat_record_glue_used" Spec.Tiers.recordGlueUsedSpec)
    (hrsn_none : rsn ≠ 0xFFFFFFFF#32) (hbin0 : (rsn &&& pwBinFlag) = 0#32)
    (hm6 : M6Geom hp ext) (hok_ars : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      RsnArrsMem h vs.arena vs.level vs.frame_trail vs.min_clr vs.mark vs.tmp_lits
        vs.work_stk1 ⋆ R) m)
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    let h0 := h.arena
    let hdr0 := vs.arena[rsn.toNat]?.getD 0#32
    let szv := vs.arena[rsn.toNat + 2]?.getD 0#32
    wp Γ Q X (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun _ =>
        rsnLitLoopAst hp h0 rsn skip_var szv) Blocks.nil) fun Js =>
      rsnRedBlockAst hp h0 rsn hdr0 szv Js) m := by
  intro h0 hdr0 szv
  have hwf := hw.arena.refs_wf rsn.toNat href
  have hbd := hwf.2.2.2; have hsz_ge3 := hwf.2.2.1
  have hal_arr := hok_ars.arena_len_arr; have hal_le := hok_ars.arena_len_le
  have h2_lt : rsn.toNat + 2 < vs.arena.length := by omega
  have h0_lt : rsn.toNat < vs.arena.length := by omega
  have har_sz : szv = BitVec.ofNat 32 (arenaClauseSize vs.arena rsn.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_ofNat_toNat (by have := hok_ars.arena_cap_lt; unfold dimacsBound at *; omega)]
    rfl
  have hhdr_eq0 : hdr0 = arenaHdr vs.arena rsn.toNat := rfl
  refine wp_join_state (ts := [i32]) (fun st => (st.2.2.2, ()))
    (RsnRedInv F0 F_cur cut hp h ext vs R)
    (fun _ ⟨ext1, ar1, mclr1, _⟩ m1 hred => by
      rcases hred with ⟨hm6_1, hwb1, har1_len, hmclr1_len, hw1, hrefs1, hcl1, hm1⟩
      rw [Blocks.get_here, har_sz]
      exact rsn_lit_loop_wp hrsn_none hbin0 hm6_1 hwb1 hok_ars hw hcov0 htc_fit
        href har1_len hmclr1_len hw1 hrefs1 hcl1 hm1 hQ)
    (fun J hJ => by
      rw [hhdr_eq0, har_sz]
      exact rsn_red_block_wp hRec hm6 hok_ars hw href hm hJ)

public theorem kissat_analyze_reason_wp (Γ : Env)
    (hLit : Γ.Has "kissat_analyze_literal" analyzeLiteralSpec)
    (hRec : Γ.Has "kissat_record_glue_used" Spec.Tiers.recordGlueUsedSpec) :
    ∀ a m Q X, analyzeReasonSpec a m Q X → Func.wp Γ kissat_analyze_reason_body a m Q X := by
  rintro ⟨hp, rsn, skip_var, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, cut, h, ext, vs, R, hm6, hok_ars, hw, hcov0, htc_fit, hrs_in, hm, hQ⟩
  unfold Func.wp kissat_analyze_reason_body
  by_cases hrsn_none : rsn = 0xFFFFFFFF#32
  · sym => fsteps_nogrp; ftactic => exact rsn_ret_false hm6 hok_ars hw hcov0 hm hQ
  · by_cases hbin : (rsn &&& pwBinFlag) ≠ 0#32
    · have hcl32 : h.cur_level.toNat < 2 ^ 32 := by
        have := hw.cur_level_le; have := hok_ars.trail_end_le
        have := hok_ars.cur_vars_le; have hmv := hok_ars.max_vars_lt
        unfold dimacsBound at hmv; omega
      have hal_ok := analyzeRsnOk_to_anaLitOk hok_ars hcl32
      have htc_lt1 : h.tmp_cnt.toNat + 1 < 2 ^ 64 := by omega
      have hbin' : (rsn &&& 2147483648#32) ≠ 0#32 := hbin
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [arrSet_carve_sub analyzeRsnArrs_nodup anaLitArrs_sub_analyzeRsn
            anaLitArrs_nodup] at hm
          apply wp_call_of_spec
          dsimp only [LeanQbe.T.vals, Arg.val]
          apply hLit
          refine ⟨h, vs, array64 (hp - 2304#64) ext ⋆
            ArrSet h (analyzeRsnArrs.filter (· ∉ anaLitArrs)) vs ⋆ R,
            hal_ok, hcov0, htc_lt1, by fperm, ?_⟩
          intro ok mrk' tmp' ws1' tc' tl' mcl' ant' res' m' h' vs' hal' hcov' htl_ge htl_le1
            htl_cv' htc_ge hant' hres' htc_eq hmpres htpres hnewm hnewt hok hm'
          have hfr : DeduceHdrFrame h h' := deduceHdrFrame_of_anaLitHdr h mcl' tc' tl' ant' res'
          have hrest_eq : ArrSet h (analyzeRsnArrs.filter (· ∉ anaLitArrs)) vs =
              ArrSet h' (analyzeRsnArrs.filter (· ∉ anaLitArrs)) vs' := by
            rw [ArrSet.congr_hdr hfr.cfg]
            exact (arrSet_congr_filter (h := h') (as := anaLitArrs) (bs := analyzeRsnArrs)
              (vs := vs) (vs' := vs') fun a _ ha => by
                rcases a with _ | _ | _ | _ <;> first | rfl | exact absurd (by decide) ha).symm
          have hm'' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
              ArrSet h' analyzeRsnArrs vs' ⋆ R) m' := by
            rw [arrSet_carve_sub analyzeRsnArrs_nodup anaLitArrs_sub_analyzeRsn anaLitArrs_nodup,
              ← hrest_eq]
            fperm
          dsimp only
          exact rsn_bin_post hrsn_none hbin hm6 hok_ars hw htc_fit ok mrk' tmp' ws1' tc' tl'
            mcl' ant' res' m' hal' hcov' htl_ge htl_le1 htl_cv' htc_ge hant' hres' htc_eq
            hmpres htpres hnewm hnewt hok hm'' hQ
    · have hbin0 : (rsn &&& pwBinFlag) = 0#32 := Classical.not_not.mp hbin
      have href := hrs_in hrsn_none hbin0
      have hwf := hw.arena.refs_wf rsn.toNat href
      have hal_arr := hok_ars.arena_len_arr; have hal_le := hok_ars.arena_len_le
      have hbd := hwf.2.2.2; have hsz_ge3 := hwf.2.2.1
      have h2_lt : rsn.toNat + 2 < vs.arena.length := by omega
      have h0_lt : rsn.toNat < vs.arena.length := by omega
      have har_sz : vs.arena[rsn.toNat + 2]'h2_lt = vs.arena[rsn.toNat + 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem h2_lt, Option.getD_some]
      have hhar0 : vs.arena[rsn.toNat]'h0_lt = vs.arena[rsn.toNat]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem h0_lt, Option.getD_some]
      have hrsn_bd : rsn.toNat + 3 + (vs.arena[rsn.toNat + 2]'h2_lt).toNat ≤ h.arena_len.toNat := by
        rw [har_sz]; exact Nat.le_trans hsz_ge3 hbd.1
      have hsz3 : 3 ≤ (vs.arena[rsn.toNat + 2]'h2_lt).toNat := by rw [har_sz]; exact hwf.2.1
      have hbin0' : (rsn &&& 2147483648#32) = 0#32 := hbin0
      rw [arrSet_unpack_analyzeRsn] at hm
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [hhar0, har_sz]
          exact rsn_large_wp hRec hrsn_none hbin0 hm6 hok_ars hw hcov0 htc_fit href hm hQ

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
