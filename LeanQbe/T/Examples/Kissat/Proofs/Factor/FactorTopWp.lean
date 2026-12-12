/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_steps_cap
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_factor_flush_large
public import LeanQbe.T.Examples.Kissat.Spec.Heap.kissat_bubble_down
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_update_literal
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.FactorTopHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Phase WP Helpers for `kissat_factor` (`Proofs.Factor.FactorTopWp`)

Exit-cleanup and touched-literal re-evaluation phase WP proofs for `kissat_factor`
(`set_option framecalc.check true`, `0` `public section`, `0` `FullMem`, `0` `Proof.*`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open scoped LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

@[expose] public noncomputable def facUnbumpFreshLoopExpr {rs : List Ty}
    (hp initCv scPtr fi0 : BitVec 64)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun (p1 : Tup Val [i64]) =>
    cLet (OpCode.cmp CmpOp.ugt i64) (Arg.var p1.fst, Arg.var initCv, PUnit.unit) fun pc =>
    Expr.jnz (Arg.var pc.fst)
      (cLet (OpCode.sub i64) (Arg.var p1.fst, Arg.imm 1, PUnit.unit) fun p2 =>
       Expr.group (sig := [[]]) (fun Jif => Blocks.cons (fun _ =>
         Expr.jump Js.fst (Arg.var p2.fst, PUnit.unit)) Blocks.nil) fun Jif =>
       cLet (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 8, PUnit.unit) fun m1 =>
       cLet (OpCode.add i64) (Arg.var scPtr, Arg.var m1.fst, PUnit.unit) fun a1 =>
       cLd i64 (Arg.var a1.fst) fun ld =>
       cLet (OpCode.cmp CmpOp.ne i64) (Arg.var ld, Arg.imm 0, PUnit.unit) fun pne =>
       Expr.jnz (Arg.var pne.fst)
         (cLet (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 8, PUnit.unit) fun m2 =>
          cLet (OpCode.add i64) (Arg.var scPtr, Arg.var m2.fst, PUnit.unit) fun a2 =>
          cSt i64 (Arg.imm (t := i64) 0) (Arg.var a2.fst)
          (cLet (OpCode.trunc 64 32) (Arg.var p2.fst, PUnit.unit) fun p3 =>
           Expr.call (as := [i64, i32]) (bs := []) "kissat_bubble_down"
             (Arg.var hp, Arg.var p3.fst, PUnit.unit) fun _ =>
           Expr.jump Jif.fst PUnit.unit))
         (Expr.jump Jif.fst PUnit.unit))
      cont)
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var fi0, PUnit.unit)

@[expose] public noncomputable def facUnbumpFreshExpr {rs : List Ty} (hp initCv : BitVec 64)
    (cont : Expr Val Cont rs) : Expr Val Cont rs :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 216, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun scPtr =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun fi0 =>
  facUnbumpFreshLoopExpr hp initCv scPtr fi0 cont

private theorem fac_unbump_fresh_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    {hp initCv : BitVec 64} {h_e : FullHdr} {vs_e : ArrVals} {R : Mem 64 → Prop}
    {m_e : Mem 64} {cont : Expr Val Cont rs}
    (hb_e : FactorHdrBounds h_e) (hlen_e : ArrLensOk h_e factorAllArrs vs_e)
    (hm_e : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_e ⋆ R) m_e)
    (hcont : ∀ (hp' ps' : List (BitVec 32)) (sc' : List (BitVec 64)) (m' : Mem 64),
      hp'.length = h_e.max_vars.toNat → ps'.length = h_e.max_vars.toNat →
      sc'.length = h_e.max_vars.toNat →
      (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs (facSetHeap vs_e hp' ps' sc') ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (facUnbumpFreshLoopExpr hp initCv h_e.score h_e.cur_vars cont) m_e := by
  dsimp only [facUnbumpFreshLoopExpr, cLet, cLd, cSt]
  have hmv_lt := hb_e.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hcv_mv := hb_e.cur_vars_le
  have hcv32 : h_e.cur_vars.toNat < 2 ^ 32 := by omega
  have hhp_l : vs_e.heap.length = h_e.max_vars.toNat := hlen_e .heap (by decide)
  have hps_l : vs_e.pos.length = h_e.max_vars.toNat := hlen_e .pos (by decide)
  have hsc_l : vs_e.score.length = h_e.max_vars.toNat := hlen_e .score (by decide)
  have hm_h := arrSet_carve_sep facHeapArrs_sub factorAllArrs_nodup facHeapArrs_nodup hm_e
  generalize hRh : ArrSet h_e (factorAllArrs.filter fun x =>
    decide ¬x ∈ facHeapArrs) vs_e ⋆ R = Rh
  have hm_h' : (Eq (h_e.At hp) ⋆ array (t := i32) h_e.heap vs_e.heap ⋆
      array (t := i32) h_e.pos vs_e.pos ⋆ array64 h_e.score vs_e.score ⋆ Rh) m_e := by
    rw [← hRh]
    simpa only [facHeapArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
      using hm_h
  clear hm_h hm_e
  apply wp_while_state1 (fun x : BitVec 64 => x)
    (fun fi => fi.toNat)
    (fun fi mx => fi.toNat ≤ h_e.cur_vars.toNat ∧
      ∃ hp_c ps_c sc_c,
        hp_c.length = h_e.max_vars.toNat ∧
        ps_c.length = h_e.max_vars.toNat ∧
        sc_c.length = h_e.max_vars.toNat ∧
        (Eq (h_e.At hp) ⋆ array (t := i32) h_e.heap hp_c ⋆
          array (t := i32) h_e.pos ps_c ⋆ array64 h_e.score sc_c ⋆ Rh) mx)
  · intro Js hJs
    exact hJs h_e.cur_vars m_e ⟨Nat.le_refl _, vs_e.heap, vs_e.pos, vs_e.score,
      hhp_l, hps_l, hsc_l, hm_h'⟩
  · rintro Js fi mx ⟨hfi_le, hp_c, ps_c, sc_c, hhp_c, hps_c, hsc_c, hmx⟩ hrec
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hfi_gt : initCv.toNat < fi.toNat := hc
          have hfi1 : (fi - 1#64).toNat = fi.toNat - 1 := by
            rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
          have hfi1_lt : (fi - 1#64).toNat < sc_c.length := by omega
          apply wp_join_state (α := PUnit) (fun x => x)
            (fun _ m1 => ∃ hp1 ps1 sc1,
              hp1.length = h_e.max_vars.toNat ∧
              ps1.length = h_e.max_vars.toNat ∧
              sc1.length = h_e.max_vars.toNat ∧
              (Eq (h_e.At hp) ⋆ array (t := i32) h_e.heap hp1 ⋆
                array (t := i32) h_e.pos ps1 ⋆ array64 h_e.score sc1 ⋆ Rh) m1)
          · rintro Jif ⟨⟩ m1 ⟨hp1, ps1, sc1, lhp1, lps1, lsc1, hm1⟩
            rw [Blocks.get_here, wp_jump]
            exact hrec (fi - 1#64) m1 (by change (fi - 1#64).toNat < fi.toNat; omega)
              ⟨by omega, hp1, ps1, sc1, lhp1, lps1, lsc1, hm1⟩
          · intro Jif hJif
            dsimp only
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i m1 pk_sc hpk_sc _ hm1
                  have lsc1 : pk_sc.length = h_e.max_vars.toNat := by
                    rw [hpk_sc]; simp [hsc_c]
                  refine wp_call_of_spec _ _ (hBubbleDown
                    (hp, BitVec.setWidth 32 (fi - 1#64), ()) m1 _ _
                    ⟨h_e, hp_c, ps_c, pk_sc, Rh,
                      ⟨hcv32, by omega, by omega, by omega⟩,
                      by dsimp only [Heap.HeapMem]; simpa only [sep_assoc] using hm1, ?_⟩)
                  intro hp1 ps1 m2 lhp1 lps1 hm2
                  rw [wp_jump]
                  exact hJif () m2 ⟨hp1, ps1, pk_sc, lhp1.trans hhp_c, lps1.trans hps_c,
                    lsc1, by dsimp only [Heap.HeapMem] at hm2; simpa only [sep_assoc] using hm2⟩
              · ftactic =>
                  exact ⟨hp_c, ps_c, sc_c, hhp_c, hps_c, hsc_c, hmx⟩
      · ftactic =>
          clear hrec
          let vs_u := facSetHeap vs_e hp_c ps_c sc_c
          have hm_u1 : (Eq (h_e.At hp) ⋆ ArrSet h_e facHeapArrs vs_u ⋆ Rh) mx := by
            simpa only [facHeapArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
              sep_assoc, vs_u, facSetHeap] using hmx
          rw [← hRh] at hm_u1
          have hm_u := arrSet_uncarve_sep facHeapArrs_sub factorAllArrs_nodup
            facHeapArrs_nodup (FullHdr.CfgEq.refl h_e)
            (fun a ha hna => facSetHeap_out a ha hna)
            (by simpa only [sep_assoc] using hm_u1)
          exact hcont hp_c ps_c sc_c mx hhp_c hps_c hsc_c
            (by simpa only [sep_assoc] using hm_u)

@[expose] public noncomputable def facStampAndFlushExpr (hp : BitVec 64) (hsz : BitVec 32) :
    Expr Val Cont [i64] :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun cv3 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 376, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun qn =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 384, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun qs =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 608, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun qf =>
  Expr.group (sig := [[i64, i64]]) (fun Js1 => Blocks.cons
    (fun (p : Tup Val [i64, i64]) =>
    Expr.group (sig := [[]]) (fun Js2 => Blocks.cons (fun _ =>
      cLet (OpCode.add i64) (Arg.var hp, Arg.imm 640, PUnit.unit) fun p3 =>
      cSt i64 (Arg.var p.snd.fst) (Arg.var p3.fst)
      (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 616, PUnit.unit) fun p4 =>
       cLd i64 (Arg.var p4.fst) fun ql =>
       cLet (OpCode.add i64) (Arg.var hp, Arg.imm 624, PUnit.unit) fun p5 =>
       cSt i64 (Arg.var ql) (Arg.var p5.fst)
       (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 632, PUnit.unit) fun p6 =>
        cSt i64 (Arg.var p.snd.fst) (Arg.var p6.fst)
        (Expr.group (sig := [[]]) (fun Js3 => Blocks.cons (fun _ =>
          Expr.call (as := [i64]) (bs := []) "kissat_factor_flush_large"
            (Arg.var hp, PUnit.unit) fun _ => Expr.ret (Arg.imm (t := i64) 1, PUnit.unit))
          Blocks.nil) fun Js3 =>
         cLet (OpCode.cmp CmpOp.eq i32) (Arg.var hsz, Arg.imm 0, PUnit.unit) fun pz =>
         Expr.jnz (Arg.var pz.fst)
           (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 760, PUnit.unit) fun po =>
            cLd i64 (Arg.var po.fst) fun oom =>
            cLet (OpCode.cmp CmpOp.eq i64) (Arg.var oom, Arg.imm 0, PUnit.unit) fun po0 =>
            Expr.jnz (Arg.var po0.fst)
              (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024, PUnit.unit) fun pi =>
               cLd i64 (Arg.var pi.fst) fun inc =>
               cLet (OpCode.cmp CmpOp.eq i64) (Arg.var inc, Arg.imm 0, PUnit.unit)
                 fun pi0 =>
               Expr.jnz (Arg.var pi0.fst)
                 (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_ext_get64"
                   (Arg.var hp, Arg.imm 24, PUnit.unit) fun v66 =>
                  Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_ext_set64"
                   (Arg.var hp, Arg.imm 26, Arg.var v66.fst, PUnit.unit) fun _ =>
                  Expr.jump Js3.fst PUnit.unit)
                 (Expr.jump Js3.fst PUnit.unit))
              (Expr.jump Js3.fst PUnit.unit))
           (Expr.jump Js3.fst PUnit.unit)))))
      Blocks.nil) fun Js2 =>
    cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p.fst, Arg.var cv3, PUnit.unit) fun p2 =>
    Expr.jnz (Arg.var p2.fst)
      (cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p.snd.fst, Arg.var cv3, PUnit.unit)
        fun p3 =>
       Expr.jnz (Arg.var p3.fst)
         (cLet (OpCode.add i64) (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) fun p4 =>
          cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p5 =>
          cLet (OpCode.add i64) (Arg.var qs, Arg.var p5.fst, PUnit.unit) fun p6 =>
          cLet (OpCode.trunc 64 32) (Arg.var p4.fst, PUnit.unit) fun p7 =>
          cSt i32 (Arg.var p7.fst) (Arg.var p6.fst)
          (cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p8 =>
           cLet (OpCode.add i64) (Arg.var qn, Arg.var p8.fst, PUnit.unit) fun p9 =>
           cLd i32 (Arg.var p9.fst) fun nx =>
           cLet (OpCode.zext 32 64) (Arg.var nx, PUnit.unit) fun p10 =>
           Expr.jump Js1.fst (Arg.var p10.fst, Arg.var p4.fst, PUnit.unit)))
         (Expr.jump Js2.fst PUnit.unit))
      (Expr.jump Js2.fst PUnit.unit))
    Blocks.nil) fun Js1 =>
  Expr.jump Js1.fst (Arg.var qf, Arg.imm (t := i64) 0, PUnit.unit)

@[expose] public noncomputable def facEndExitExpr (hp initCv tmPtr trPtr : BitVec 64)
    (hsz : BitVec 32) :
    Expr Val Cont [i64] :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p =>
  cLd i64 (Arg.var p.fst) fun cv1 =>
  cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, PUnit.unit) fun sh =>
  cLet (OpCode.shl i64) (Arg.var cv1, Arg.var sh.fst, PUnit.unit) fun nl =>
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun (p1 : Tup Val [i64]) =>
    cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p1.fst, Arg.var nl.fst, PUnit.unit) fun pc =>
    Expr.jnz (Arg.var pc.fst)
      (cLet (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, PUnit.unit) fun m1 =>
       cLet (OpCode.add i64) (Arg.var tmPtr, Arg.var m1.fst, PUnit.unit) fun a1 =>
       cSt i32 (Arg.imm (t := i32) 0) (Arg.var a1.fst)
       (cLet (OpCode.mul i64) (Arg.var p1.fst, Arg.imm 4, PUnit.unit) fun m2 =>
        cLet (OpCode.add i64) (Arg.var trPtr, Arg.var m2.fst, PUnit.unit) fun a2 =>
        cSt i32 (Arg.imm (t := i32) 0) (Arg.var a2.fst)
        (cLet (OpCode.add i64) (Arg.var p1.fst, Arg.imm 1, PUnit.unit) fun p2 =>
         Expr.jump Js.fst (Arg.var p2.fst, PUnit.unit))))
      (facUnbumpFreshExpr hp initCv (facStampAndFlushExpr hp hsz)))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, PUnit.unit)

private theorem fac_end_ext_save_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h hf : FullHdr} {vs vs_f : ArrVals} {R : Mem 64 → Prop}
    {hp : BitVec 64} {hsz : BitVec 32} {m'f : Mem 64}
    {Js3 : Cont []}
    (hlenf : ArrLensOk hf factorAllArrs vs_f)
    (hwf : FactorWitnessInv F0 F_cur hf vs_f)
    (hnod_e : ArenaVarsNodup hf.arena_len.toNat vs_f.arena)
    (hmrkf : MrkZero hf vs_f) (hlmf : LmZero hf vs_f)
    (h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs_f.arena hf.arena_len.toNat)
    (hgu23_ez : vs_f.glue_used[23]? = vs.glue_used[23]?)
    (hm_all : (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_f ⋆ R) m'f)
    (hJs3 : ∀ st m',
      ArrLensOk hf factorAllArrs st ∧
      FactorWitnessInv F0 F_cur hf st ∧
      ArenaVarsNodup hf.arena_len.toNat st.arena ∧
      MrkZero hf st ∧ LmZero hf st ∧
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        r ∈ arenaClauseRefs st.arena hf.arena_len.toNat) ∧
      st.glue_used[23]? = vs.glue_used[23]? ∧
      (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs st ⋆ R) m' →
      Js3 () m') :
    wp Γ Q X
      (cLet (OpCode.cmp CmpOp.eq i32) (Arg.var hsz, Arg.imm 0, PUnit.unit) fun pz =>
       Expr.jnz (Arg.var pz.fst)
         (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 760, PUnit.unit) fun po =>
          cLd i64 (Arg.var po.fst) fun oom =>
          cLet (OpCode.cmp CmpOp.eq i64) (Arg.var oom, Arg.imm 0, PUnit.unit) fun po0 =>
          Expr.jnz (Arg.var po0.fst)
            (cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1024, PUnit.unit) fun pi =>
             cLd i64 (Arg.var pi.fst) fun inc =>
             cLet (OpCode.cmp CmpOp.eq i64) (Arg.var inc, Arg.imm 0, PUnit.unit) fun pi0 =>
             Expr.jnz (Arg.var pi0.fst)
               (Expr.call (as := [i64, i64]) (bs := [i64]) "kissat_ext_get64"
                 (Arg.var hp, Arg.imm 24, PUnit.unit) fun v66 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "kissat_ext_set64"
                 (Arg.var hp, Arg.imm 26, Arg.var v66.fst, PUnit.unit) fun _ =>
                Expr.jump Js3 PUnit.unit)
               (Expr.jump Js3 PUnit.unit))
            (Expr.jump Js3 PUnit.unit))
         (Expr.jump Js3 PUnit.unit)) m'f := by
  dsimp only [cLet, cLd]
  have hpkg_orig : ArrLensOk hf factorAllArrs vs_f ∧
      FactorWitnessInv F0 F_cur hf vs_f ∧
      ArenaVarsNodup hf.arena_len.toNat vs_f.arena ∧
      MrkZero hf vs_f ∧ LmZero hf vs_f ∧
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        r ∈ arenaClauseRefs vs_f.arena hf.arena_len.toNat) ∧
      vs_f.glue_used[23]? = vs.glue_used[23]? ∧
      (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_f ⋆ R) m'f :=
    ⟨hlenf, hwf, hnod_e, hmrkf, hlmf, h_refs, hgu23_ez, hm_all⟩
  have hgu_len : vs_f.glue_used.length = 64 := hlenf .glue_used (by decide)
  have hm_gu := arrSet_carve_sep (sub := [.glue_used]) (parent := factorAllArrs)
    (by decide) factorAllArrs_nodup (by decide) hm_all
  generalize hRgu : ArrSet hf (factorAllArrs.filter fun x =>
    decide ¬x ∈ ([.glue_used] : List ArrayFieldTag)) vs_f ⋆ R = Rgu
  have hm_gu' : (Eq (hf.At hp) ⋆ array (t := i32) hf.glue_used vs_f.glue_used ⋆ Rgu) m'f := by
    rw [← hRgu]
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm_gu
  clear hm_gu hm_all
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_call_of_spec _ _ (hExtGet (hp, 24#64, ()) m'f _ _
          ⟨hf, vs_f.glue_used, Rgu, hgu_len, by framecalc using hm_gu', ?_⟩)
        refine wp_call_of_spec _ _ (hExtSet (hp, 26#64, _, ()) m'f _ _
          ⟨hf, vs_f.glue_used, Rgu, hgu_len, by framecalc using hm_gu', ?_⟩)
        intro m_set; dsimp only; intro hm_set
        let gu' := if (26#64 : BitVec 64).toNat < 63 then
          Limits.extSet64List vs_f.glue_used 26
            (if (24#64 : BitVec 64).toNat < 63 then
              Limits.extGet64Val vs_f.glue_used 24 else 0#64)
          else vs_f.glue_used
        let vs_s := vs_f.set .glue_used gu'
        have hgu_len' : gu'.length = vs_f.glue_used.length := by
          dsimp only [gu']
          rw [ite_eq_left (by decide)]
          simp only [Limits.extSet64List, List.length_set, hgu_len]
        have hgu23_s : vs_s.glue_used[23]? = vs.glue_used[23]? := by
          have h1 : gu'[23]? = vs_f.glue_used[23]? := by
            dsimp only [gu']
            rw [ite_eq_left (by decide)]
            simp only [Limits.extSet64List]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact h1.trans hgu23_ez
        have hm_s1 : (Eq (hf.At hp) ⋆ ArrSet hf [.glue_used] vs_s ⋆ Rgu) m_set := by
          simp only [ArrSet.cons, ArrSet.nil, sep_emp, arrset_simp, vs_s, gu',
            FullHdr.At]
          rw [show (26#64 : BitVec 64).toNat = 26 from rfl,
            show (24#64 : BitVec 64).toNat = 24 from rfl] at hm_set ⊢
          exact hm_set
        rw [← hRgu] at hm_s1
        have hm_set' : (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_s ⋆ R) m_set := by
          simpa only [sep_assoc] using arrSet_uncarve_sep (sub := [.glue_used])
            (parent := factorAllArrs) (by decide) factorAllArrs_nodup (by decide)
            (FullHdr.CfgEq.refl hf) (fun a _ hna =>
              ArrVals.get_set_ne vs_f (fun heq => hna (by simp [heq])) _) hm_s1
        have hlen_s : ArrLensOk hf factorAllArrs vs_s :=
          arrLensOk_set hlenf .glue_used gu' (hgu_len'.trans hgu_len)
        have hw_s : FactorWitnessInv F0 F_cur hf vs_s :=
          fac_witnessInv_arrs hwf rfl rfl rfl rfl rfl rfl rfl rfl
        sym => fsteps_nogrp; ftactic =>
          exact hJs3 vs_s m_set ⟨hlen_s, hw_s, hnod_e,
            mrkZero_of_eq hmrkf rfl (fun _ _ => rfl),
            lmZero_of_eq hlmf rfl (fun _ _ => rfl),
            h_refs, hgu23_s, hm_set'⟩
    · ftactic => exact hJs3 vs_f m'f hpkg_orig
    · ftactic => exact hJs3 vs_f m'f hpkg_orig
    · ftactic => exact hJs3 vs_f m'f hpkg_orig

private theorem fac_stamp_and_flush_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_e : FullHdr} {vs vs_ez : ArrVals} {R : Mem 64 → Prop}
    {hp : BitVec 64} {hsz : BitVec 32} {mz : Mem 64}
    (hb_e : FactorHdrBounds h_e) (hlen_ez : ArrLensOk h_e factorAllArrs vs_ez)
    (hw_ez : FactorWitnessInv F0 F_cur h_e vs_ez)
    (hnod_e : ArenaVarsNodup h_e.arena_len.toNat vs_ez.arena)
    (hmrk_ez : MrkZero h_e vs_ez) (hlm_ez : LmZero h_e vs_ez) (hdm_e : h_e.dense_mode ≠ 0#64)
    (h_cv_le : h.cur_vars.toNat ≤ h_e.cur_vars.toNat)
    (h_al_le : h.arena_len.toNat ≤ h_e.arena_len.toNat)
    (h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs_ez.arena h_e.arena_len.toNat)
    (h_te_le : h.trail_end.toNat ≤ h_e.trail_end.toNat)
    (hgu23_ez : vs_ez.glue_used[23]? = vs.glue_used[23]?)
    (hlw0_e : h_e.cur_level = 0#64)
    (h_is_all : h_e = factorAllHdr h h_e.cur_vars h_e.arena_len h_e.arena_garbage h_e.wlen
      h_e.wusable h_e.trail_end h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
      h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom h_e.bva_cnt h_e.q_cur_stamp
      h_e.q_search_idx h_e.q_search_stamp h_e.ant_sz h_e.res_sz)
    (hm_ez_un : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_ez ⋆ R) mz)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        qcs' qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? → res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (facStampAndFlushExpr hp hsz) mz := by
  dsimp only [facStampAndFlushExpr, cLet, cLd, cSt]
  have hmv_lt := hb_e.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hcv_mv := hb_e.cur_vars_le
  have hm_st := arrSet_carve_sep facStampArrs_sub factorAllArrs_nodup facStampArrs_nodup hm_ez_un
  generalize hRst : ArrSet h_e (factorAllArrs.filter fun x =>
    decide ¬x ∈ facStampArrs) vs_ez ⋆ R = Rst
  have hm_st' : (Eq (h_e.At hp) ⋆ array (t := i32) h_e.q_next vs_ez.q_next ⋆
      array (t := i32) h_e.q_stamp vs_ez.q_stamp ⋆ Rst) mz := by
    rw [← hRst]
    simpa only [facStampArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
      sep_emp, sep_assoc] using hm_st
  clear hm_st hm_ez_un
  have hqn_l : vs_ez.q_next.length = h_e.max_vars.toNat := hlen_ez .q_next (by decide)
  have hqs_l : vs_ez.q_stamp.length = h_e.max_vars.toNat := hlen_ez .q_stamp (by decide)
  sym => fsteps_nogrp; ftactic =>
    apply wp_while_state (α := BitVec 64 × BitVec 64)
      (fun (p, s) => (p, s, ()))
      (fun (_, s) => h_e.cur_vars.toNat - s.toNat)
      (fun (_, s) mx => s.toNat ≤ h_e.cur_vars.toNat ∧
        ∃ qs, qs.length = h_e.max_vars.toNat ∧
          (Eq (h_e.At hp) ⋆ array (t := i32) h_e.q_next vs_ez.q_next ⋆
            array (t := i32) h_e.q_stamp qs ⋆ Rst) mx)
    · intro Js hJs
      exact hJs (h_e.q_first, 0#64) mz
        ⟨Nat.zero_le _, vs_ez.q_stamp, hqs_l, hm_st'⟩
    · rintro Js ⟨p, s⟩ ms ⟨hs_le, qs_c, hqs_c, hms⟩ hrecs
      rw [Blocks.get_here]; dsimp only
      apply wp_join_state0 (α := List (BitVec 32))
        (fun qs' mx =>
          qs'.length = h_e.max_vars.toNat ∧
          (Eq (h_e.At hp) ⋆ array (t := i32) h_e.q_next vs_ez.q_next ⋆
            array (t := i32) h_e.q_stamp qs' ⋆ Rst) mx)
      · rintro Jexit qs_e m_ex ⟨hqse, hm_ex⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m'f hm'f
              let hf := ((h_e.set_q_cur_stamp s).set_q_search_idx
                h_e.q_last).set_q_search_stamp s
              have hcfg_f : h_e.CfgEq hf := rfl
              let vs_f := vs_ez.set .q_stamp qs_e
              have hbf : FactorHdrBounds hf :=
                { toDenseHdrBounds :=
                    { max_vars_lt := hb_e.max_vars_lt
                      arena_cap_lt := hb_e.arena_cap_lt
                      wcap_lt := hb_e.wcap_lt
                      cur_vars_le := hb_e.cur_vars_le
                      arena_len_le := hb_e.arena_len_le
                      wlen_le := hb_e.wlen_le
                      trail_end_le := hb_e.trail_end_le
                      propagated_le := hb_e.propagated_le }
                  scratch_cap_lt := hb_e.scratch_cap_lt }
              have hlenf : ArrLensOk hf factorAllArrs vs_f :=
                facSetQStamp_arrLensOk hcfg_f hlen_ez hqse
              have hwf : FactorWitnessInv F0 F_cur hf vs_f :=
                fac_witnessInv_arrs
                  (fac_witnessInv_hdr hw_ez hlw0_e rfl rfl rfl rfl rfl)
                  rfl rfl rfl rfl rfl rfl rfl rfl
              have hmrkf : MrkZero hf vs_f := mrkZero_of_eq hmrk_ez rfl (fun _ _ => rfl)
              have hlmf : LmZero hf vs_f := lmZero_of_eq hlm_ez rfl (fun _ _ => rfl)
              have hhf_all : hf = factorAllHdr h h_e.cur_vars h_e.arena_len
                  h_e.arena_garbage h_e.wlen h_e.wusable h_e.trail_end
                  h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
                  h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom
                  h_e.bva_cnt s h_e.q_last s h_e.ant_sz h_e.res_sz := by
                change ((h_e.set_q_cur_stamp s).set_q_search_idx
                  h_e.q_last).set_q_search_stamp s = _
                rw [h_is_all]; cases h; rfl
              have hmf_1 : (Eq (hf.At hp) ⋆ ArrSet hf facStampArrs vs_f ⋆ Rst)
                  m'f := by
                have hqnh : hf.q_next = h_e.q_next := rfl
                have hqsh : hf.q_stamp = h_e.q_stamp := rfl
                have hqn : vs_f.q_next = vs_ez.q_next := rfl
                have hqs : vs_f.q_stamp = qs_e := rfl
                simpa only [facStampArrs, ArrSet, ArrSet.sepL, arrset_simp,
                  List.map, sep_emp, sep_assoc, hqnh, hqsh, hqn, hqs]
                  using hm'f
              rw [← hRst] at hmf_1
              have hmf_un := arrSet_uncarve_sep facStampArrs_sub
                factorAllArrs_nodup facStampArrs_nodup hcfg_f
                (fun a ha hna => facSetQStamp_out a ha hna)
                (by simpa only [sep_assoc] using hmf_1)
              have hm_all : (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vs_f ⋆ R)
                  m'f := by simpa only [sep_assoc] using hmf_un
              apply wp_join_state0 (α := ArrVals) (fun vf mx =>
                ArrLensOk hf factorAllArrs vf ∧
                FactorWitnessInv F0 F_cur hf vf ∧
                ArenaVarsNodup hf.arena_len.toNat vf.arena ∧
                MrkZero hf vf ∧ LmZero hf vf ∧
                (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
                  r ∈ arenaClauseRefs vf.arena hf.arena_len.toNat) ∧
                vf.glue_used[23]? = vs.glue_used[23]? ∧
                (Eq (hf.At hp) ⋆ ArrSet hf factorAllArrs vf ⋆ R) mx)
              · rintro Js3 vf m_f ⟨hlen_f, hw_f, hnod_f, hmrk_f, hlm_f, hreff,
                    hgu23_f, hm_f⟩
                rw [Blocks.get_here]
                have hfl_arr := factorFlushLargeArr_of_spec factorAllArrs hFlush
                refine wp_call_of_spec _ _ (hfl_arr (hp, ()) m_f _ _
                  ⟨hf, F_cur, vf, R, watchPushArrs_sub_all, factorAllArrs_nodup,
                    factorHdrBounds_toWatch hbf, hlen_f,
                    factorWatchesInv_toBinFlush hw_f.watches, hm_f, ?_⟩)
                intro wvec' wstk' ws' wlen' wu' m' h' vs' hb' hlen' hinv' hm'
                have hflush_eq : h' = factorAllHdr h hf.cur_vars hf.arena_len
                    hf.arena_garbage wlen' wu' hf.trail_end hf.unassigned
                    hf.unflushed hf.num_irred hf.num_binary hf.heap_len hf.q_first
                    hf.q_last hf.inconsistent hf.oom hf.bva_cnt hf.q_cur_stamp
                    hf.q_search_idx hf.q_search_stamp hf.ant_sz hf.res_sz := by
                  change factorFlushHdr hf wlen' wu' = _
                  rw [hhf_all]; rfl
                have hb'' : FactorHdrBounds h' := factorHdrBounds_ofWatch hbf hb'
                have hlw' : Level0WitnessInv F0 F_cur h' vs' :=
                  fac_witnessInv_of_flush_exit hw_f hlw0_e rfl rfl rfl rfl hdm_e
                    rfl rfl rfl rfl rfl rfl (hinv' h'.arena_len.toNat vs'.arena).1
                sym =>
                  fsteps_nogrp
                  exact hQ 1#64 hf.cur_vars hf.arena_len hf.arena_garbage wlen' wu'
                    hf.trail_end hf.unassigned hf.unflushed hf.num_irred hf.num_binary
                    hf.heap_len hf.q_first hf.q_last hf.inconsistent hf.oom hf.bva_cnt
                    hf.q_cur_stamp hf.q_search_idx hf.q_search_stamp hf.ant_sz
                    hf.res_sz vs' m'
                    (hflush_eq ▸ hb'') (hflush_eq ▸ hlen') ⟨F_cur, hflush_eq ▸ hlw'⟩
                    (hflush_eq ▸ hnod_f)
                    (hflush_eq ▸ mrkZero_of_eq hmrk_f rfl (fun _ _ => rfl))
                    (hflush_eq ▸ lmZero_of_eq hlm_f rfl (fun _ _ => rfl))
                    (hflush_eq ▸ hdm_e) h_cv_le h_al_le (hflush_eq ▸ hreff)
                    h_te_le hgu23_f rfl
                    (by simpa only [hflush_eq, sep_assoc] using hm')
              · intro Js3 hJs3
                dsimp only
                exact fac_end_ext_save_wp hExtGet hExtSet hlenf hwf hnod_e hmrkf
                  hlmf h_refs hgu23_ez hm_all hJs3
      · intro Jexit hJexit
        dsimp only
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m's pk_qs _ hpk_qs hm_qs
              have hp_lt : p.toNat < h_e.cur_vars.toNat :=
                ‹p.toNat < h_e.cur_vars.toNat›
              have hs_lt : s.toNat < h_e.cur_vars.toNat :=
                ‹s.toNat < h_e.cur_vars.toNat›
              have hs1 : (s + 1).toNat = s.toNat + 1 := by
                rw [BitVec.toNat_add,
                  show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine hrecs (BitVec.setWidth 64 vs_ez.q_next[p.toNat], s + 1)
                m's ?_ ?_
              · dsimp only; rw [hs1]; omega
              · exact ⟨by rw [hs1]; omega, pk_qs, by rw [hpk_qs]; exact hqs_c,
                  by simpa only [sep_assoc] using hm_qs⟩
          · ftactic =>
              exact hJexit qs_c ms ⟨hqs_c, by simpa only [sep_assoc] using hms⟩
          · ftactic =>
              exact hJexit qs_c ms ⟨hqs_c, by simpa only [sep_assoc] using hms⟩

public theorem fac_end_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExtGet : Γ.Has "kissat_ext_get64" Limits.extGet64Spec)
    (hExtSet : Γ.Has "kissat_ext_set64" Limits.extSet64Spec)
    (hFlush : Γ.Has "kissat_factor_flush_large" factorFlushLargeSpec)
    (hBubbleDown : Γ.Has "kissat_bubble_down" Heap.bubbleDownSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h_e : FullHdr} {vs vs_e : ArrVals} {R : Mem 64 → Prop}
    {hp initCv tmPtr trPtr : BitVec 64} {hsz : BitVec 32} {m_e : Mem 64}
    (htm_p : tmPtr = h_e.tarjan_mark) (htr_p : trPtr = h_e.tarjan_reach)
    (hb_e : FactorHdrBounds h_e) (hlen_e : ArrLensOk h_e factorAllArrs vs_e)
    (hw_e : FactorWitnessInv F0 F_cur h_e vs_e)
    (hnod_e : ArenaVarsNodup h_e.arena_len.toNat vs_e.arena)
    (hmrk_e : MrkZero h_e vs_e) (hlm_e : LmZero h_e vs_e) (hdm_e : h_e.dense_mode ≠ 0#64)
    (h_cv_le : h.cur_vars.toNat ≤ h_e.cur_vars.toNat)
    (h_al_le : h.arena_len.toNat ≤ h_e.arena_len.toNat)
    (h_refs : ∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
      r ∈ arenaClauseRefs vs_e.arena h_e.arena_len.toNat)
    (h_te_le : h.trail_end.toNat ≤ h_e.trail_end.toNat)
    (h_gu23 : vs_e.glue_used[23]? = vs.glue_used[23]?)
    (hlw0_e : h_e.cur_level = 0#64)
    (h_is_all : h_e = factorAllHdr h h_e.cur_vars h_e.arena_len h_e.arena_garbage h_e.wlen
      h_e.wusable h_e.trail_end h_e.unassigned h_e.unflushed h_e.num_irred h_e.num_binary
      h_e.heap_len h_e.q_first h_e.q_last h_e.inconsistent h_e.oom h_e.bva_cnt h_e.q_cur_stamp
      h_e.q_search_idx h_e.q_search_stamp h_e.ant_sz h_e.res_sz)
    (hm_e : (Eq (h_e.At hp) ⋆ ArrSet h_e factorAllArrs vs_e ⋆ R) m_e)
    (hQ : ∀ (res cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        qcs' qsi' qss' asz' rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      have h' := factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc'
        oom' bva' qcs' qsi' qss' asz' rsz'
      FactorHdrBounds h' → ArrLensOk h' factorAllArrs vs' →
        (∃ F_cur', Level0WitnessInv F0 F_cur' h' vs') →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena → MrkZero h' vs' → LmZero h' vs' →
        h'.dense_mode ≠ 0#64 → h.cur_vars.toNat ≤ h'.cur_vars.toNat →
        h.arena_len.toNat ≤ h'.arena_len.toNat →
        (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
          r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
        h.trail_end.toNat ≤ h'.trail_end.toNat →
        vs'.glue_used[23]? = vs.glue_used[23]? → res = 1#64 →
        (Eq (h'.At hp) ⋆ ArrSet h' factorAllArrs vs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (facEndExitExpr hp initCv tmPtr trPtr hsz) m_e := by
  rw [htm_p, htr_p]
  dsimp only [facEndExitExpr, facUnbumpFreshExpr, cLet, cLd, cSt]
  have hmv_lt := hb_e.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hcv_lt : h_e.cur_vars.toNat < 2 ^ 30 := by
    have := hb_e.cur_vars_le; omega
  have hnl : (h_e.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h_e.cur_vars.toNat :=
    fac_bv64_shl1_toNat (by omega)
  have hm_ez := arrSet_carve_sep facEndZeroArrs_sub factorAllArrs_nodup facEndZeroArrs_nodup hm_e
  generalize hRez : ArrSet h_e (factorAllArrs.filter fun x =>
    decide ¬x ∈ facEndZeroArrs) vs_e ⋆ R = Rez
  have hm_ez' : (Eq (h_e.At hp) ⋆ array (t := i32) h_e.tarjan_mark vs_e.tarjan_mark ⋆
      array (t := i32) h_e.tarjan_reach vs_e.tarjan_reach ⋆ Rez) m_e := by
    rw [← hRez]
    simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
      using hm_ez
  clear hm_ez hm_e
  have htm_l : vs_e.tarjan_mark.length = 2 * h_e.max_vars.toNat := hlen_e .tarjan_mark (by decide)
  have htr_l : vs_e.tarjan_reach.length = 2 * h_e.max_vars.toNat := hlen_e .tarjan_reach (by decide)
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_while_state1 (fun x : BitVec 64 => x)
          (fun zi => 2 * h_e.cur_vars.toNat - zi.toNat)
          (fun zi mx => zi.toNat ≤ 2 * h_e.cur_vars.toNat ∧
            ∃ tm tr, tm.length = 2 * h_e.max_vars.toNat ∧ tr.length = 2 * h_e.max_vars.toNat ∧
              (Eq (h_e.At hp) ⋆ array (t := i32) h_e.tarjan_mark tm ⋆
                array (t := i32) h_e.tarjan_reach tr ⋆ Rez) mx)
        · intro Jz hJz
          exact hJz 0#64 m_e ⟨Nat.zero_le _, vs_e.tarjan_mark, vs_e.tarjan_reach,
            htm_l, htr_l, hm_ez'⟩
        · rintro Jz zi mz ⟨hzi_le, tm_z, tr_z, htmz, htrz, hmz⟩ hrecz
          rw [Blocks.get_here]; dsimp only
          have hcv_mv := hb_e.cur_vars_le
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hzi_lt : zi.toNat < 2 * h_e.cur_vars.toNat := hc
                have hzi1 : (zi + 1).toNat = zi.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                change 2 * h_e.cur_vars.toNat - (zi + 1).toNat < 2 * h_e.cur_vars.toNat - zi.toNat
                rw [hzi1]; omega
            · ftactic =>
                have hzi_lt : zi.toNat < 2 * h_e.cur_vars.toNat := hc
                rename_i pk_tm _ hpk_tm _ _ pk_tr _ hpk_tr hm_tr
                have hzi1 : (zi + 1).toNat = zi.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                exact ⟨by rw [hzi1]; omega, pk_tm, pk_tr,
                  by rw [hpk_tm]; simp [htmz], by rw [hpk_tr]; simp [htrz],
                  by simpa only [sep_assoc] using hm_tr⟩
            · ftactic =>
                clear hrecz
                let vs_ez0 := facSetTmTr vs_e tm_z tr_z
                have hm_ez0 := arrSet_uncarve_sep facEndZeroArrs_sub factorAllArrs_nodup
                  facEndZeroArrs_nodup (FullHdr.CfgEq.refl h_e)
                  (fun a ha hna => facSetTmTr_out a ha hna) (by
                    rw [← hRez] at hmz
                    simpa only [facEndZeroArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
                      sep_emp, sep_assoc, vs_ez0, facSetTmTr] using hmz)
                clear hmz hm_ez' hRez Rez
                have hlen_ez0 : ArrLensOk h_e factorAllArrs vs_ez0 :=
                  facSetTmTr_arrLensOk hlen_e htmz htrz
                refine fac_unbump_fresh_wp hBubbleDown hb_e hlen_ez0
                  (by simpa only [sep_assoc] using hm_ez0) ?_
                intro hp_u ps_u sc_u mz lhp_u lps_u lsc_u hm_ez_un
                let vs_ez := facSetHeap vs_ez0 hp_u ps_u sc_u
                have hlen_ez : ArrLensOk h_e factorAllArrs vs_ez :=
                  facSetHeap_arrLensOk hlen_ez0 lhp_u lps_u lsc_u
                have hw_ez0 : FactorWitnessInv F0 F_cur h_e vs_ez0 :=
                  fac_witnessInv_arrs hw_e rfl rfl rfl rfl rfl rfl rfl rfl
                have hw_ez : FactorWitnessInv F0 F_cur h_e vs_ez :=
                  fac_witnessInv_arrs hw_ez0 rfl rfl rfl rfl rfl rfl rfl rfl
                have hmrk_ez0 : MrkZero h_e vs_ez0 := mrkZero_of_eq hmrk_e rfl (fun _ _ => rfl)
                have hmrk_ez : MrkZero h_e vs_ez := mrkZero_of_eq hmrk_ez0 rfl (fun _ _ => rfl)
                have hlm_ez0 : LmZero h_e vs_ez0 := lmZero_of_eq hlm_e rfl (fun _ _ => rfl)
                have hlm_ez : LmZero h_e vs_ez := lmZero_of_eq hlm_ez0 rfl (fun _ _ => rfl)
                have hgu23_ez : vs_ez.glue_used[23]? = vs.glue_used[23]? := h_gu23
                exact fac_stamp_and_flush_wp hExtGet hExtSet hFlush hb_e hlen_ez hw_ez hnod_e
                  hmrk_ez hlm_ez hdm_e h_cv_le h_al_le h_refs h_te_le hgu23_ez hlw0_e h_is_all
                  hm_ez_un hQ

@[expose] public noncomputable def facTouchPushExpr {rs : List Ty} (cap lmPtr ws2Ptr : BitVec 64)
    (candLit : BitVec 32) (nt : BitVec 64) (J : Cont [i64]) : Expr Val Cont rs :=
  cLet (OpCode.zext 32 64) (Arg.var candLit, PUnit.unit) fun p67 =>
  cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p67.fst, Arg.var cap, PUnit.unit) fun p68 =>
  Expr.jnz (Arg.var p68.fst)
    (cLet (OpCode.zext 32 64) (Arg.var candLit, PUnit.unit) fun p69 =>
     cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p69.fst, PUnit.unit) fun p70 =>
     cLd (Ty.bits 8) (Arg.var p70.fst) fun ld =>
     cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, PUnit.unit) fun p71 =>
     cLet (OpCode.zext 8 32) (Arg.var ld, PUnit.unit) fun p72 =>
     cLet (OpCode.zext 8 32) (Arg.var p71.fst, PUnit.unit) fun p73 =>
     cLet (OpCode.cmp CmpOp.eq i32) (Arg.var p72.fst, Arg.var p73.fst, PUnit.unit) fun p74 =>
     Expr.jnz (Arg.var p74.fst)
       (cLet (OpCode.cmp CmpOp.ult i64) (Arg.var nt, Arg.var cap, PUnit.unit) fun p75 =>
        Expr.jnz (Arg.var p75.fst)
          (cLet (OpCode.zext 32 64) (Arg.var candLit, PUnit.unit) fun p76 =>
           cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p76.fst, PUnit.unit) fun p77 =>
           cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 1, PUnit.unit) fun p78 =>
           cSt (Ty.bits 8) (Arg.var p78.fst) (Arg.var p77.fst)
           (cLet (OpCode.mul i64) (Arg.var nt, Arg.imm 4, PUnit.unit) fun p79 =>
            cLet (OpCode.add i64) (Arg.var ws2Ptr, Arg.var p79.fst, PUnit.unit) fun p80 =>
            cSt i32 (Arg.var candLit) (Arg.var p80.fst)
            (cLet (OpCode.add i64) (Arg.var nt, Arg.imm 1, PUnit.unit) fun p =>
             Expr.jump J (Arg.var p.fst, PUnit.unit))))
          (Expr.jump J (Arg.var nt, PUnit.unit)))
       (Expr.jump J (Arg.var nt, PUnit.unit)))
    (Expr.jump J (Arg.var nt, PUnit.unit))

private theorem fac_touch_push_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cap lmPtr ws2Ptr : BitVec 64} {candLit : BitVec 32} {nt : BitVec 64}
    {J : Cont [i64]} {m : Mem 64} {mv : Nat} {tmk : List (BitVec 8)}
    {tlits : List (BitVec 32)} {R : Mem 64 → Prop}
    (hmv : mv < 2 * dimacsBound) (hcap_le : cap.toNat ≤ 2 * mv)
    (htmk_l : tmk.length = 2 * mv) (htlits_l : tlits.length = 2 * mv)
    (hnt_le : nt.toNat ≤ cap.toNat)
    (htinv : FactorTouchInv cap.toNat mv nt.toNat tmk tlits)
    (hm : (array (t := Ty.bits 8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆ R) m)
    (hJ : ∀ (nt' : BitVec 64) (tmk' : List (BitVec 8)) (tlits' : List (BitVec 32)) (m' : Mem 64),
      nt'.toNat ≤ cap.toNat →
      tmk'.length = 2 * mv → tlits'.length = 2 * mv →
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' →
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆ R) m' →
      J (nt', PUnit.unit) m') :
    wp Γ Q X (facTouchPushExpr cap lmPtr ws2Ptr candLit nt J) m := by
  dsimp only [facTouchPushExpr, cLet, cLd, cSt]
  unfold dimacsBound at hmv
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i pk_tm pk_tm_h _ _ m's pk_ws2 pk_ws2_h hpk_ws2 hm_ws2
        have hcand_lt : candLit.toNat < cap.toNat := by omega
        have hnt_lt : nt.toNat < cap.toNat := ‹nt.toNat < cap.toNat›
        have hnt1 : (nt + 1#64).toNat = nt.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine hJ (nt + 1#64) pk_tm pk_ws2 m's (by rw [hnt1]; omega)
          (by rw [pk_tm_h]; simp [htmk_l]) (by rw [hpk_ws2]; simp [htlits_l]) ?_
          (by simpa only [sep_assoc] using hm_ws2)
        rw [hnt1, pk_tm_h, pk_ws2_h]
        exact factorTouchInv_push htinv hcap_le hcand_lt hnt_lt
    · ftactic =>
        exact hJ nt tmk tlits m hnt_le htmk_l htlits_l htinv
          (by simpa only [sep_assoc] using hm)
    · ftactic =>
        exact hJ nt tmk tlits m hnt_le htmk_l htlits_l htinv
          (by simpa only [sep_assoc] using hm)
    · ftactic =>
        exact hJ nt tmk tlits m hnt_le htmk_l htlits_l htinv
          (by simpa only [sep_assoc] using hm)

@[expose] public noncomputable def facClearUpdExpr {rs : List Ty}
    (hp tmPtr trPtr rpPtr cap lmPtr ws2Ptr : BitVec 64)
    (hsz : BitVec 32) (nt : BitVec 64) (J : Cont [i32]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun (p50 : Tup Val [i64]) =>
    cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p50.fst, Arg.var nt, PUnit.unit) fun p51 =>
    Expr.jnz (Arg.var p51.fst)
      (cLet (OpCode.mul i64) (Arg.var p50.fst, Arg.imm 4, PUnit.unit) fun p =>
       cLet (OpCode.add i64) (Arg.var ws2Ptr, Arg.var p.fst, PUnit.unit) fun p =>
       cLd i32 (Arg.var p.fst) fun ld =>
       cLet (OpCode.zext 32 64) (Arg.var ld, PUnit.unit) fun p =>
       cLet (OpCode.add i64) (Arg.var lmPtr, Arg.var p.fst, PUnit.unit) fun p =>
       cLet (OpCode.trunc 32 8) (Arg.imm (t := i32) 0, PUnit.unit) fun p52 =>
       cSt (Ty.bits 8) (Arg.var p52.fst) (Arg.var p.fst)
       (cLet (OpCode.add i64) (Arg.var p50.fst, Arg.imm 1, PUnit.unit) fun p =>
        Expr.jump Js2.fst (Arg.var p.fst, PUnit.unit)))
      (Expr.group (sig := [[i32, i64]]) (fun Js3 => Blocks.cons (fun (p : Tup Val [i32, i64]) =>
         cLet (OpCode.cmp CmpOp.ult i64) (Arg.var p.snd.fst, Arg.var nt, PUnit.unit) fun p52 =>
         Expr.jnz (Arg.var p52.fst)
           (cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p53 =>
            cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 32, PUnit.unit) fun p54 =>
            cLet (OpCode.shl i64) (Arg.var p53.fst, Arg.var p54.fst, PUnit.unit) fun p55 =>
            cLet (OpCode.mul i64) (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit) fun p56 =>
            cLet (OpCode.add i64) (Arg.var ws2Ptr, Arg.var p56.fst, PUnit.unit) fun p57 =>
            cLd i32 (Arg.var p57.fst) fun ld =>
            cLet (OpCode.zext 32 64) (Arg.var ld, PUnit.unit) fun p58 =>
            cLet (OpCode.or i64) (Arg.var p55.fst, Arg.var p58.fst, PUnit.unit) fun p59 =>
            Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i32])
              "kissat_factor_update_literal"
              (Arg.var hp, Arg.var tmPtr, Arg.var trPtr, Arg.var rpPtr,
               Arg.var cap, Arg.var p59.fst, PUnit.unit) fun p60 =>
            cLet (OpCode.add i64) (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) fun p =>
            Expr.jump Js3.fst (Arg.var p60.fst, Arg.var p.fst, PUnit.unit))
           (Expr.jump J (Arg.var p.fst, PUnit.unit)))
         Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var hsz, Arg.imm (t := i64) 0, PUnit.unit)))
    Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm (t := i64) 0, PUnit.unit)

private theorem fac_clear_upd_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {hp tmPtr trPtr rpPtr cap lmPtr ws2Ptr : BitVec 64} {hsz : BitVec 32} {nt : BitVec 64}
    {J : Cont [i32]} {m : Mem 64} {h_t : FullHdr} {vs_t : ArrVals} {R : Mem 64 → Prop}
    {tmk : List (BitVec 8)} {tlits : List (BitVec 32)}
    (htm_p : tmPtr = h_t.tarjan_mark) (htr_p : trPtr = h_t.tarjan_reach)
    (hrp_p : rpPtr = h_t.repr) (hcap_p : cap = h_t.cur_vars <<< 1#64)
    (hlm_p : lmPtr = h_t.lit_mark) (hws2_p : ws2Ptr = h_t.work_stk2)
    (hb_t : FactorHdrBounds h_t) (hlen_t : ArrLensOk h_t factorAllArrs vs_t)
    (hhsz_le : hsz.toNat ≤ 2 * h_t.cur_vars.toNat)
    (htm_lt : ∀ i < hsz.toNat, (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat)
    (htmk_l : tmk.length = 2 * h_t.max_vars.toNat)
    (htlits_l : tlits.length = 2 * h_t.max_vars.toNat)
    (hnt_le : nt.toNat ≤ 2 * h_t.cur_vars.toNat)
    (htinv : FactorTouchInv (2 * h_t.cur_vars.toNat) h_t.max_vars.toNat nt.toNat tmk tlits)
    (hm : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs (facSetClear vs_t tmk tlits) ⋆ R) m)
    (hJ : ∀ (hsz' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      hsz'.toNat ≤ 2 * h_t.cur_vars.toNat →
      ArrLensOk h_t factorAllArrs vs' →
      LmZero h_t vs' →
      (∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs → a ≠ .lit_mark →
        vs'.get a = vs_t.get a) →
      vs'.watch_vec = vs_t.watch_vec →
      (∀ i < hsz'.toNat, (vs'.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat) →
      (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs' ⋆ R) m' →
      J (hsz', PUnit.unit) m') :
    wp Γ Q X (facClearUpdExpr hp tmPtr trPtr rpPtr cap lmPtr ws2Ptr hsz nt J) m := by
  dsimp only [facClearUpdExpr, cLet, cLd, cSt]
  have hmv_lt := hb_t.max_vars_lt
  unfold dimacsBound at hmv_lt
  have hcv_mv := hb_t.cur_vars_le
  have hcap_val : cap.toNat = 2 * h_t.cur_vars.toNat := by
    rw [hcap_p]; exact fac_bv64_shl1_toNat (by omega)
  have hm_cl := arrSet_carve_sep facClearArrs_sub factorAllArrs_nodup facClearArrs_nodup hm
  generalize hRcl : ArrSet h_t (factorAllArrs.filter fun x =>
    decide ¬x ∈ facClearArrs) (facSetClear vs_t tmk tlits) ⋆ R = Rcl
  have hm_cl' : (Eq (h_t.At hp) ⋆ array (t := Ty.bits 8) lmPtr tmk ⋆
      array (t := i32) ws2Ptr tlits ⋆ Rcl) m := by
    rw [← hRcl, hlm_p, hws2_p]
    have hcl1 : (facSetClear vs_t tmk tlits).lit_mark = tmk := rfl
    have hcl2 : (facSetClear vs_t tmk tlits).work_stk2 = tlits := rfl
    simpa only [facClearArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc,
      hcl1, hcl2] using hm_cl
  clear hm_cl hm
  apply wp_while_state1 (fun ui : BitVec 64 => ui)
    (fun ui => nt.toNat - ui.toNat)
    (fun ui mx => ui.toNat ≤ nt.toNat ∧
      ∃ tmk_c, tmk_c.length = 2 * h_t.max_vars.toNat ∧
        FactorTouchClearInv h_t.max_vars.toNat ui.toNat nt.toNat tmk_c tlits ∧
        (Eq (h_t.At hp) ⋆ array (t := Ty.bits 8) lmPtr tmk_c ⋆
          array (t := i32) ws2Ptr tlits ⋆ Rcl) mx)
  · intro Jc hJc
    exact hJc 0#64 m ⟨Nat.zero_le _, tmk, htmk_l,
      factorTouchInv_to_clear htinv (by omega), hm_cl'⟩
  · rintro Jc ui mc ⟨hui_le, tmk_c, htmk_c, hcinv, hmc⟩ hrecc
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · tactic =>
          have hui_lt : ui.toNat < nt.toNat := ‹ui.toNat < nt.toNat›
          have hlit_lt : (tlits[ui.toNat]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat :=
            htinv.2.2.2.1 ui.toNat hui_lt
          have hlit_at : tlits[ui.toNat] = tlits[ui.toNat]?.getD 0#32 := by
            simp [List.getElem?_eq_getElem (by omega : ui.toNat < tlits.length)]
          have hlit_raw_lt : tlits[ui.toNat].toNat < tmk_c.length := by
            rw [htmk_c, hlit_at]; omega
          have hlit_lm : (BitVec.setWidth 64 tlits[ui.toNat]).toNat < tmk_c.length := by
            rw [htmk_c, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hlit_at]; omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hui1 : (ui + 1#64).toNat = ui.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                change nt.toNat - (ui + 1#64).toNat < nt.toNat - ui.toNat
                rw [hui1]; omega
            · ftactic =>
                rename_i pk_c pk_c_h hpk_c hm_c
                have hui1 : (ui + 1).toNat = ui.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine ⟨by rw [hui1]; omega, pk_c, by rw [hpk_c]; simp [htmk_c], ?_,
                  by simpa only [sep_assoc] using hm_c⟩
                rw [hui1, pk_c_h, hlit_at]
                exact factorTouchClearInv_step hcinv hui_lt
      · ftactic =>
          have hui_eq : ui.toNat = nt.toNat := by
            have : ¬ui.toNat < nt.toNat := ‹¬ui.toNat < nt.toNat›
            omega
          clear hrecc
          let vs_cl := facSetClear vs_t tmk_c tlits
          have hm_lm : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_cl ⋆ R) mc := by
            rw [← hRcl] at hmc
            have hcl1 : vs_cl.lit_mark = tmk_c := rfl
            have hcl2 : vs_cl.work_stk2 = tlits := rfl
            have h1 := arrSet_uncarve_sep facClearArrs_sub factorAllArrs_nodup
              facClearArrs_nodup (FullHdr.CfgEq.refl h_t)
              (fun a ha hna => by
                rw [facSetClear_clear_out a ha hna, facSetClear_clear_out a ha hna])
              (vs := facSetClear vs_t tmk tlits) (vs' := vs_cl)
              (by
                rw [hlm_p, hws2_p] at hmc
                simpa only [facClearArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                  sep_assoc, hcl1, hcl2] using hmc)
            simpa only [sep_assoc] using h1
          have hlen_cl : ArrLensOk h_t factorAllArrs vs_cl :=
            facSetClear_arrLensOk hlen_t htmk_c htlits_l
          have hlm_z : LmZero h_t vs_cl := factorTouchClearInv_done (hui_eq ▸ hcinv) rfl
          clear hmc hRcl Rcl hm_cl' hcinv
          have hm_u := arrSet_carve_sep facUpdLoopArrs_sub factorAllArrs_nodup
            facUpdLoopArrs_nodup hm_lm
          generalize hRu : ArrSet h_t (factorAllArrs.filter fun x =>
            decide ¬x ∈ facUpdLoopArrs) vs_cl ⋆ R = Ru
          have hm_u' : (Eq (h_t.At hp) ⋆ ArrSet h_t factorUpdLitArrs vs_cl ⋆
              (array (t := i32) ws2Ptr tlits ⋆ Ru)) mc := by
            rw [← hRu, hws2_p]
            have hws_eq : vs_cl.work_stk2 = tlits := rfl
            simpa only [facUpdLoopArrs, factorUpdLitArrs, ArrSet, ArrSet.sepL, arrset_simp,
              List.map, sep_emp, sep_assoc, hws_eq] using hm_u
          clear hm_u hm_lm
          have hrp_l : vs_cl.repr.length = 2 * h_t.max_vars.toNat := hlen_cl .repr (by decide)
          have htm_l : vs_cl.tarjan_mark.length = 2 * h_t.max_vars.toNat :=
            hlen_cl .tarjan_mark (by decide)
          have htr_l : vs_cl.tarjan_reach.length = 2 * h_t.max_vars.toNat :=
            hlen_cl .tarjan_reach (by decide)
          have htm_cl : ∀ i < hsz.toNat,
              (vs_cl.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat := htm_lt
          apply wp_while_state (α := BitVec 32 × BitVec 64)
            (fun (hu, ui) => (hu, ui, ()))
            (fun (_, ui) => nt.toNat - ui.toNat)
            (fun (hu, ui) mx =>
              ui.toNat ≤ nt.toNat ∧ hu.toNat ≤ 2 * h_t.cur_vars.toNat ∧
              ∃ rp_u tm_u tr_u,
                rp_u.length = 2 * h_t.max_vars.toNat ∧
                tm_u.length = 2 * h_t.max_vars.toNat ∧
                tr_u.length = 2 * h_t.max_vars.toNat ∧
                (∀ i < hu.toNat, (tm_u[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat) ∧
                (Eq (h_t.At hp) ⋆ ArrSet h_t factorUpdLitArrs (facSetUpd vs_cl rp_u tm_u tr_u) ⋆
                  (array (t := i32) ws2Ptr tlits ⋆ Ru)) mx)
          · intro Ju hJu
            exact hJu (hsz, 0#64) mc ⟨Nat.zero_le _, hhsz_le, vs_cl.repr, vs_cl.tarjan_mark,
              vs_cl.tarjan_reach, hrp_l, htm_l, htr_l, htm_cl, by
                have hsame : facSetUpd vs_cl vs_cl.repr vs_cl.tarjan_mark vs_cl.tarjan_reach =
                    vs_cl := by cases vs_cl; rfl
                rw [hsame]; exact hm_u'⟩
          · rintro Ju ⟨hu, ui_u⟩ mu ⟨hui_u_le, hhu_le, rp_u, tm_u, tr_u, hrpu, htmu, htru,
                htm_u, hmu⟩ hrecu
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hui_lt : ui_u.toNat < nt.toNat := ‹ui_u.toNat < nt.toNat›
                  have hlit_lt : (tlits[ui_u.toNat]?.getD 0#32).toNat <
                      2 * h_t.cur_vars.toNat := htinv.2.2.2.1 ui_u.toNat hui_lt
                  have hlit_at : tlits[ui_u.toNat] = tlits[ui_u.toNat]?.getD 0#32 := by
                    simp [List.getElem?_eq_getElem (by omega : ui_u.toNat < tlits.length)]
                  have hlit_nat : tlits[ui_u.toNat].toNat < 2 * h_t.cur_vars.toNat := by
                    rw [hlit_at]; exact hlit_lt
                  let vs_u := facSetUpd vs_cl rp_u tm_u tr_u
                  have hlen_u : ArrLensOk h_t factorUpdLitArrs vs_u :=
                    arrLensOk_mono (by decide : factorUpdLitArrs ⊆ factorAllArrs)
                      (facSetUpd_arrLensOk hlen_cl hrpu htmu htru)
                  refine wp_call_of_spec _ _ (hUpd (hp, tmPtr, trPtr, rpPtr, cap, _, PUnit.unit)
                    mu _ _ ⟨h_t, vs_u, array (t := i32) ws2Ptr tlits ⋆ Ru,
                      (by unfold dimacsBound; exact hmv_lt), hcv_mv,
                      hlen_u, htm_p, htr_p, hrp_p, hcap_val, ?_, ?_, ?_, ?_, ?_⟩)
                  · change (BitVec.setWidth 32 ((BitVec.setWidth 64 hu <<< 32#64) |||
                      BitVec.setWidth 64 tlits[ui_u.toNat])).toNat < 2 * h_t.cur_vars.toNat
                    rw [fac_bv64_pack_lo]; exact hlit_nat
                  · change (BitVec.setWidth 32 (((BitVec.setWidth 64 hu <<< 32#64) |||
                      BitVec.setWidth 64 tlits[ui_u.toNat]) >>> 32#64)).toNat ≤
                      2 * h_t.cur_vars.toNat
                    rw [fac_bv64_pack_hi]; exact hhu_le
                  · change ∀ i < (BitVec.setWidth 32 (((BitVec.setWidth 64 hu <<< 32#64) |||
                      BitVec.setWidth 64 tlits[ui_u.toNat]) >>> 32#64)).toNat,
                      (vs_u.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat
                    rw [fac_bv64_pack_hi]; exact htm_u
                  · simpa only [Arg.val, sep_assoc] using hmu
                  · intro hsz' rp' tm' tr' m' vs' hlen' hhsz' htm' hm'
                    clear hmu
                    have hui1 : (ui_u + 1).toNat = ui_u.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine hrecu (hsz', ui_u + 1) m' (by dsimp only; rw [hui1]; omega) ?_
                          have hrp' : rp'.length = 2 * h_t.max_vars.toNat :=
                            hlen' .repr (by decide)
                          have htm'' : tm'.length = 2 * h_t.max_vars.toNat :=
                            hlen' .tarjan_mark (by decide)
                          have htr' : tr'.length = 2 * h_t.max_vars.toNat :=
                            hlen' .tarjan_reach (by decide)
                          have hsame' : vs' = facSetUpd vs_cl rp' tm' tr' := by
                            dsimp only [vs', vs_u, facSetUpd]
                            cases vs_cl; rfl
                          exact ⟨by rw [hui1]; omega, hhsz', rp', tm', tr', hrp', htm'', htr',
                            htm', by rw [hsame'] at hm'; simpa only [sep_assoc] using hm'⟩
              · ftactic =>
                  clear hrecu
                  let vs_u := facSetUpd vs_cl rp_u tm_u tr_u
                  have hm_1 : (Eq (h_t.At hp) ⋆ ArrSet h_t facUpdLoopArrs vs_u ⋆ Ru) mu := by
                    have hwv : vs_u.watch_vec = (facSetUpd vs_cl rp_u tm_u tr_u).watch_vec := rfl
                    have hrp : vs_u.repr = rp_u := rfl
                    have htm : vs_u.tarjan_mark = tm_u := rfl
                    have htr : vs_u.tarjan_reach = tr_u := rfl
                    have hws : vs_u.work_stk2 = tlits := rfl
                    rw [hws2_p] at hmu
                    simpa only [facUpdLoopArrs, factorUpdLitArrs, ArrSet, ArrSet.sepL, arrset_simp,
                      List.map, sep_emp, sep_assoc, vs_u, hws] using hmu
                  rw [← hRu] at hm_1
                  have hm_fin := arrSet_uncarve_sep facUpdLoopArrs_sub factorAllArrs_nodup
                    facUpdLoopArrs_nodup (FullHdr.CfgEq.refl h_t)
                    (fun a ha hna => facSetUpd_out a ha hna)
                    (vs := vs_cl) (vs' := vs_u)
                    (by simpa only [sep_assoc] using hm_1)
                  have hlen_u : ArrLensOk h_t factorAllArrs vs_u :=
                    facSetUpd_arrLensOk hlen_cl hrpu htmu htru
                  have hlm_u : LmZero h_t vs_u := lmZero_of_eq hlm_z rfl (fun _ _ => rfl)
                  have hout_u : ∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs → a ≠ .lit_mark →
                      vs_u.get a = vs_t.get a := fun a ha hna hnl => by
                    change (facSetUpd vs_cl rp_u tm_u tr_u).get a = vs_t.get a
                    rw [facSetUpd_out a ha hna]
                    have hna_cl : a ∉ facClearArrs := by
                      simp only [facClearArrs, List.mem_cons, List.not_mem_nil, or_false]
                      rintro (rfl | rfl)
                      · exact hnl rfl
                      · exact hna (by decide)
                    exact facSetClear_clear_out a ha hna_cl
                  exact hJ hu vs_u mu hhu_le hlen_u hlm_u hout_u rfl htm_u hm_fin

@[expose] public noncomputable def facTouchWordExpr {rs : List Ty}
    (cap lmPtr ws2Ptr arPtr : BitVec 64) (qLit ldw : BitVec 32)
    (nt : BitVec 64) (J : Cont [i64]) : Expr Val Cont rs :=
  cLet (OpCode.and i32) (Arg.var ldw, Arg.imm 2147483648, PUnit.unit) fun p =>
  cLet (OpCode.cmp CmpOp.ne i32) (Arg.var p.fst, Arg.imm 0, PUnit.unit) fun p =>
  Expr.jnz (Arg.var p.fst)
    (cLet (OpCode.and i32) (Arg.var ldw, Arg.imm 2147483647, PUnit.unit) fun p =>
     Expr.group (sig := [[i64]]) (fun Jsi => Blocks.cons (fun (pi : Tup Val [i64]) =>
       Expr.jump J (Arg.var pi.fst, PUnit.unit))
       Blocks.nil) fun Jsi =>
     facTouchPushExpr cap lmPtr ws2Ptr p.fst nt Jsi.fst)
    (cLet (OpCode.zext 32 64) (Arg.var ldw, PUnit.unit) fun p =>
     cLet (OpCode.add i64) (Arg.var p.fst, Arg.imm 2, PUnit.unit) fun p =>
     cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p =>
     cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p.fst, PUnit.unit) fun p =>
     cLd i32 (Arg.var p.fst) fun ld16 =>
     Expr.group (sig := [[i64, i32]]) (fun Jsc => Blocks.cons
       (fun (pc : Tup Val [i64, i32]) =>
       cLet (OpCode.cmp CmpOp.ult i32) (Arg.var pc.snd.fst, Arg.var ld16, PUnit.unit) fun p67 =>
       Expr.jnz (Arg.var p67.fst)
         (cLet (OpCode.zext 32 64) (Arg.var ldw, PUnit.unit) fun p68 =>
          cLet (OpCode.add i64) (Arg.var p68.fst, Arg.imm 3, PUnit.unit) fun p69 =>
          cLet (OpCode.zext 32 64) (Arg.var pc.snd.fst, PUnit.unit) fun p70 =>
          cLet (OpCode.add i64) (Arg.var p69.fst, Arg.var p70.fst, PUnit.unit) fun p71 =>
          cLet (OpCode.mul i64) (Arg.var p71.fst, Arg.imm 4, PUnit.unit) fun p72 =>
          cLet (OpCode.add i64) (Arg.var arPtr, Arg.var p72.fst, PUnit.unit) fun p73 =>
          cLd i32 (Arg.var p73.fst) fun ldc =>
          Expr.group (sig := [[i64]]) (fun Jscl => Blocks.cons
            (fun (p74 : Tup Val [i64]) =>
            cLet (OpCode.add i32) (Arg.var pc.snd.fst, Arg.imm 1, PUnit.unit) fun pnext =>
            Expr.jump Jsc.fst (Arg.var p74.fst, Arg.var pnext.fst, PUnit.unit))
            Blocks.nil) fun Jscl =>
          cLet (OpCode.cmp CmpOp.ne i32) (Arg.var ldc, Arg.var qLit, PUnit.unit) fun p74 =>
          Expr.jnz (Arg.var p74.fst)
            (facTouchPushExpr cap lmPtr ws2Ptr ldc pc.fst Jscl.fst)
            (Expr.jump Jscl.fst (Arg.var pc.fst, PUnit.unit)))
         (Expr.jump J (Arg.var pc.fst, PUnit.unit)))
       Blocks.nil) fun Jsc =>
     Expr.jump Jsc.fst (Arg.var nt, Arg.imm (t := i32) 0, PUnit.unit))

private theorem fac_touch_word_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {cap lmPtr ws2Ptr arPtr : BitVec 64} {qLit ldw : BitVec 32} {nt : BitVec 64}
    {J : Cont [i64]} {m : Mem 64} {cur_cv mv al : Nat}
    {tmk : List (BitVec 8)} {tlits ar : List (BitVec 32)} {R : Mem 64 → Prop}
    (hmv : mv < 2 * dimacsBound) (_hcap_v : cap.toNat = 2 * cur_cv)
    (hcap_le : cap.toNat ≤ 2 * mv)
    (htmk_l : tmk.length = 2 * mv) (htlits_l : tlits.length = 2 * mv)
    (hal_lt : al < 2 * dimacsBound) (hal_le : al ≤ ar.length)
    (hnt_le : nt.toNat ≤ cap.toNat)
    (htinv : FactorTouchInv cap.toNat mv nt.toNat tmk tlits)
    (hrow : FactorRowRefOk cur_cv mv al ar ldw)
    (hwf_ref : ldw.toNat ∈ arenaClauseRefs ar al →
      ldw.toNat + 3 + arenaClauseSize ar ldw.toNat ≤ al)
    (hm : (array (t := Ty.bits 8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆
      array (t := i32) arPtr ar ⋆ R) m)
    (hJ : ∀ (nt' : BitVec 64) (tmk' : List (BitVec 8)) (tlits' : List (BitVec 32))
        (m' : Mem 64),
      nt'.toNat ≤ cap.toNat → tmk'.length = 2 * mv → tlits'.length = 2 * mv →
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' →
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        array (t := i32) arPtr ar ⋆ R) m' →
      J (nt', PUnit.unit) m') :
    wp Γ Q X (facTouchWordExpr cap lmPtr ws2Ptr arPtr qLit ldw nt J) m := by
  dsimp only [facTouchWordExpr, cLet, cLd]
  unfold dimacsBound at hmv hal_lt
  let WState : BitVec 64 → Mem 64 → Prop := fun nt' mx =>
    nt'.toNat ≤ cap.toNat ∧
    ∃ tmk' tlits',
      tmk'.length = 2 * mv ∧ tlits'.length = 2 * mv ∧
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' ∧
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        (array (t := i32) arPtr ar ⋆ R)) mx
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun x : BitVec 64 => x) WState
        · rintro Jsi nti mi ⟨hnti_le, tmk_i, tlits_i, htmk_i, htlits_i, htinv_i, hmi⟩
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hJ nti tmk_i tlits_i mi hnti_le htmk_i htlits_i htinv_i
                  (by simpa only [sep_assoc] using hmi)
        · intro Jsi hJsi
          dsimp only
          exact fac_touch_push_wp hmv hcap_le htmk_l htlits_l hnt_le htinv
            (by simpa only [sep_assoc] using hm)
            (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
              hJsi nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv', hm'⟩)
    · tactic =>
        have hw_zero : ldw &&& 2147483648#32 = 0#32 := by assumption
        have hhref : ldw.toNat ∈ arenaClauseRefs ar al := by
          unfold FactorRowRefOk at hrow
          rw [ite_eq_right (fun h => absurd hw_zero h)] at hrow
          exact hrow.1
        have hcs_next := hwf_ref hhref
        let clen := arenaClauseSize ar ldw.toNat
        have hw2_ar : (BitVec.setWidth 64 ldw + 2).toNat < ar.length := by
          rw [BitVec.toNat_add, BitVec.toNat_setWidth,
            show (2 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hclen_at : ar[ldw.toNat + 2] = ar[ldw.toNat + 2]?.getD 0#32 := by
          simp [List.getElem?_eq_getElem (by omega : ldw.toNat + 2 < ar.length)]
        have hclen_nat : ar[ldw.toNat + 2].toNat = clen := by rw [hclen_at]; rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              apply wp_while_state (α := BitVec 64 × BitVec 32)
                (fun (ntc, li) => (ntc, li, ()))
                (fun (_, li) => clen - li.toNat)
                (fun (ntc, li) mx => li.toNat ≤ clen ∧ WState ntc mx)
              · intro Jc hJc
                exact hJc (nt, 0#32) m ⟨Nat.zero_le _, hnt_le, tmk, tlits, htmk_l, htlits_l,
                  htinv, by simpa only [sep_assoc] using hm⟩
              · rintro Jc ⟨ntc, li⟩ mc ⟨hli_le, hntc_le, tmk_c, tlits_c, htmk_c, htlits_c,
                    htinv_c, hmc⟩ hrecc
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hli_lt : li.toNat < clen := by
                        simpa [hclen_nat] using ‹li.toNat < ar[ldw.toNat + 2].toNat›
                      have hli1 : (li + 1).toNat = li.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hw3li_ar : (BitVec.setWidth 64 ldw + 3 +
                          BitVec.setWidth 64 li).toNat < ar.length := by
                        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
                          BitVec.toNat_setWidth, show (3 : BitVec 64).toNat = 3 from rfl,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                        omega
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            apply wp_join_state1 (fun x : BitVec 64 => x) WState
                            · rintro Jscl ntcl mcl ⟨hntcl_le, tmk_cl, tlits_cl, htmk_cl,
                                  htlits_cl, htinv_cl, hmcl⟩
                              rw [Blocks.get_here]; dsimp only
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine hrecc (ntcl, li + 1) mcl
                                      (by dsimp only; rw [hli1]; omega)
                                      ⟨by rw [hli1]; omega, hntcl_le, tmk_cl, tlits_cl, htmk_cl,
                                        htlits_cl, htinv_cl, hmcl⟩
                            · intro Jscl hJscl
                              dsimp only
                              sym =>
                                fstep
                                fstep
                                · ftactic =>
                                    exact fac_touch_push_wp hmv hcap_le htmk_c htlits_c hntc_le
                                      htinv_c (by simpa only [sep_assoc] using hmc)
                                      (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
                                        hJscl nt' m' ⟨hnt', tmk', tlits', htmk', htlits',
                                          htinv', hm'⟩)
                                · ftactic =>
                                    rw [wp_jump]
                                    exact hJscl ntc mc ⟨hntc_le, tmk_c, tlits_c, htmk_c, htlits_c,
                                      htinv_c, hmc⟩
                  · ftactic =>
                      exact hJ ntc tmk_c tlits_c mc hntc_le htmk_c htlits_c htinv_c
                        (by simpa only [sep_assoc] using hmc)

@[expose] public noncomputable def facTouchRowExpr {rs : List Ty}
    (sbPtr arPtr cap lmPtr ws2Ptr : BitVec 64) (scBv qIdx : BitVec 32)
    (nt : BitVec 64) (Js1 : Cont [i64, i32]) : Expr Val Cont rs :=
  cLet (OpCode.zext 32 64) (Arg.var qIdx, PUnit.unit) fun p50 =>
  cLet (OpCode.mul i64) (Arg.var p50.fst, Arg.imm 4, PUnit.unit) fun p51 =>
  cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p51.fst, PUnit.unit) fun p52 =>
  cLd i32 (Arg.var p52.fst) fun ld13 =>
  cLet (OpCode.xor i32) (Arg.var ld13, Arg.imm 1, PUnit.unit) fun p53 =>
  Expr.group (sig := [[i64]]) (fun Jsq => Blocks.cons (fun (p54 : Tup Val [i64]) =>
    Expr.group (sig := [[i64]]) (fun Jsnq => Blocks.cons (fun (p55 : Tup Val [i64]) =>
      cLet (OpCode.add i32) (Arg.var scBv, Arg.var qIdx, PUnit.unit) fun p56 =>
      cLet (OpCode.zext 32 64) (Arg.var p56.fst, PUnit.unit) fun p57 =>
      cLet (OpCode.mul i64) (Arg.var p57.fst, Arg.imm 4, PUnit.unit) fun p58 =>
      cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p58.fst, PUnit.unit) fun p59 =>
      cLd i32 (Arg.var p59.fst) fun ld14 =>
      cLet (OpCode.mul i32) (Arg.imm 2, Arg.var scBv, PUnit.unit) fun p60 =>
      cLet (OpCode.add i32) (Arg.var p60.fst, Arg.var qIdx, PUnit.unit) fun p61 =>
      cLet (OpCode.zext 32 64) (Arg.var p61.fst, PUnit.unit) fun p62 =>
      cLet (OpCode.mul i64) (Arg.var p62.fst, Arg.imm 4, PUnit.unit) fun p63 =>
      cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p63.fst, PUnit.unit) fun p64 =>
      cLd i32 (Arg.var p64.fst) fun ld15 =>
      Expr.group (sig := [[i64, i32]]) (fun Jsr => Blocks.cons
        (fun (p65 : Tup Val [i64, i32]) =>
        cLet (OpCode.cmp CmpOp.ult i32) (Arg.var p65.snd.fst, Arg.var ld15, PUnit.unit) fun p66 =>
        Expr.jnz (Arg.var p66.fst)
          (cLet (OpCode.add i32) (Arg.var ld14, Arg.var p65.snd.fst, PUnit.unit) fun p =>
           cLet (OpCode.zext 32 64) (Arg.var p.fst, PUnit.unit) fun p =>
           cLet (OpCode.mul i64) (Arg.var p.fst, Arg.imm 4, PUnit.unit) fun p =>
           cLet (OpCode.add i64) (Arg.var sbPtr, Arg.var p.fst, PUnit.unit) fun p =>
           cLd i32 (Arg.var p.fst) fun ldw =>
           Expr.group (sig := [[i64]]) (fun Jsw => Blocks.cons (fun (pw : Tup Val [i64]) =>
             cLet (OpCode.add i32) (Arg.var p65.snd.fst, Arg.imm 1, PUnit.unit) fun p67 =>
             Expr.jump Jsr.fst (Arg.var pw.fst, Arg.var p67.fst, PUnit.unit))
             Blocks.nil) fun Jsw =>
           facTouchWordExpr cap lmPtr ws2Ptr arPtr ld13 ldw p65.fst Jsw.fst)
          (Expr.jump Js1 (Arg.var p65.fst, Arg.var qIdx, PUnit.unit)))
        Blocks.nil) fun Jsr =>
      Expr.jump Jsr.fst (Arg.var p55.fst, Arg.imm (t := i32) 0, PUnit.unit))
      Blocks.nil) fun Jsnq =>
    facTouchPushExpr cap lmPtr ws2Ptr p53.fst p54.fst Jsnq.fst)
    Blocks.nil) fun Jsq =>
  facTouchPushExpr cap lmPtr ws2Ptr ld13 nt Jsq.fst

private theorem fac_touch_row_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sbPtr arPtr cap lmPtr ws2Ptr : BitVec 64} {scBv qIdx : BitVec 32} {nt : BitVec 64}
    {Js1 : Cont [i64, i32]} {m : Mem 64} {cur_cv mv al scCap : Nat}
    {tmk : List (BitVec 8)} {tlits ar sb : List (BitVec 32)} {R : Mem 64 → Prop}
    (hmv : mv < 2 * dimacsBound) (hcap_v : cap.toNat = 2 * cur_cv)
    (hcap_le : cap.toNat ≤ 2 * mv)
    (htmk_l : tmk.length = 2 * mv) (htlits_l : tlits.length = 2 * mv)
    (hal_lt : al < 2 * dimacsBound) (hal_le : al ≤ ar.length)
    (hsc_lt : scCap < 2 * dimacsBound) (hsb_l : sb.length = scCap)
    (hsc_val : scBv.toNat = factorStepsCap scCap)
    (hq_lt : qIdx.toNat < factorStepsCap scCap)
    (hnt_le : nt.toNat ≤ cap.toNat)
    (htinv : FactorTouchInv cap.toNat mv nt.toNat tmk tlits)
    (hro_qn : (sb[factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat +
      (sb[2 * factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat ≤ scCap)
    (hrow : ∀ qi < (sb[2 * factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat,
      FactorRowRefOk cur_cv mv al ar
        (sb[(sb[factorStepsCap scCap + qIdx.toNat]?.getD 0#32).toNat + qi]?.getD 0#32))
    (hwf_ref : ∀ r ∈ arenaClauseRefs ar al, r + 3 + arenaClauseSize ar r ≤ al)
    (hm : (array (t := Ty.bits 8) lmPtr tmk ⋆ array (t := i32) ws2Ptr tlits ⋆
      array (t := i32) arPtr ar ⋆ array (t := i32) sbPtr sb ⋆ R) m)
    (hJs1 : ∀ (nt' : BitVec 64) (tmk' : List (BitVec 8)) (tlits' : List (BitVec 32))
        (m' : Mem 64),
      nt'.toNat ≤ cap.toNat → tmk'.length = 2 * mv → tlits'.length = 2 * mv →
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' →
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        array (t := i32) arPtr ar ⋆ array (t := i32) sbPtr sb ⋆ R) m' →
      Js1 (nt', qIdx, PUnit.unit) m') :
    wp Γ Q X (facTouchRowExpr sbPtr arPtr cap lmPtr ws2Ptr scBv qIdx nt Js1) m := by
  dsimp only [facTouchRowExpr, cLet, cLd]
  unfold dimacsBound at hmv hal_lt hsc_lt
  have h3sc := fac_steps_cap_le_div3 scCap
  let sc := factorStepsCap scCap
  have hq_sb : (BitVec.setWidth 64 qIdx).toNat < sb.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; omega
  let RState : BitVec 64 → Mem 64 → Prop := fun nt' mx =>
    nt'.toNat ≤ cap.toNat ∧
    ∃ tmk' tlits',
      tmk'.length = 2 * mv ∧ tlits'.length = 2 * mv ∧
      FactorTouchInv cap.toNat mv nt'.toNat tmk' tlits' ∧
      (array (t := Ty.bits 8) lmPtr tmk' ⋆ array (t := i32) ws2Ptr tlits' ⋆
        (array (t := i32) arPtr ar ⋆ (array (t := i32) sbPtr sb ⋆ R))) mx
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply wp_join_state1 (fun x : BitVec 64 => x) RState
        · rintro Jsq nt2 m2 ⟨hnt2_le, tmk_2, tlits_2, htmk_2, htlits_2, htinv_2, hm2⟩
          rw [Blocks.get_here]; dsimp only
          apply wp_join_state1 (fun x : BitVec 64 => x) RState
          · rintro Jsnq nt3 m3 ⟨hnt3_le, tmk_3, tlits_3, htmk_3, htlits_3, htinv_3, hm3⟩
            rw [Blocks.get_here]; dsimp only
            have hsc_q : (scBv + qIdx).toNat = sc + qIdx.toNat := by
              rw [BitVec.toNat_add, hsc_val, Nat.mod_eq_of_lt (by omega)]
            have h2sc_q : ((2 : BitVec 32) * scBv + qIdx).toNat = 2 * sc + qIdx.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_mul, hsc_val,
                show (2 : BitVec 32).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hro_sb : (BitVec.setWidth 64 (scBv + qIdx)).toNat < sb.length := by
              rw [BitVec.toNat_setWidth, hsc_q, Nat.mod_eq_of_lt (by omega)]; omega
            have hqn_sb : (BitVec.setWidth 64 ((2 : BitVec 32) * scBv + qIdx)).toNat <
                sb.length := by
              rw [BitVec.toNat_setWidth, h2sc_q, Nat.mod_eq_of_lt (by omega)]; omega
            let ro := (sb[sc + qIdx.toNat]?.getD 0#32).toNat
            let qn := (sb[2 * sc + qIdx.toNat]?.getD 0#32).toNat
            sym =>
              fsteps_nogrp
              · ftactic =>
                  apply wp_while_state (α := BitVec 64 × BitVec 32)
                    (fun (ntr, qi) => (ntr, qi, ()))
                    (fun (_, qi) => qn - qi.toNat)
                    (fun (ntr, qi) mx => qi.toNat ≤ qn ∧ RState ntr mx)
                  · intro Jr hJr
                    exact hJr (nt3, 0#32) m3 ⟨Nat.zero_le _, hnt3_le, tmk_3, tlits_3,
                      htmk_3, htlits_3, htinv_3, hm3⟩
                  · rintro Jr ⟨ntr, qi⟩ mr ⟨hqi_le, hntr_le, tmk_r, tlits_r, htmk_r, htlits_r,
                        htinv_r, hmr⟩ hrecr
                    rw [Blocks.get_here]; dsimp only
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          have hsb_idx {i j : Nat} (hi : i < sb.length) (h : i = j) :
                              sb[i] = sb[j]?.getD 0#32 := by
                            subst h; simp [List.getElem?_eq_getElem hi]
                          have hro_qn' : (sb[sc + qIdx.toNat]?.getD 0#32).toNat + qn ≤ scCap :=
                            hro_qn
                          have h2sc_nat : 2 * scBv.toNat + qIdx.toNat =
                              2 * factorStepsCap scCap + qIdx.toNat := by omega
                          have hsc_nat : scBv.toNat + qIdx.toNat =
                              factorStepsCap scCap + qIdx.toNat := by omega
                          have hqn_eq : sb[2 * scBv.toNat + qIdx.toNat] =
                              sb[2 * sc + qIdx.toNat]?.getD 0#32 := hsb_idx (by omega) h2sc_nat
                          have hro_eq : sb[scBv.toNat + qIdx.toNat] =
                              sb[sc + qIdx.toNat]?.getD 0#32 := hsb_idx (by omega) hsc_nat
                          have hro_eq' : sb[(scBv + qIdx).toNat] =
                              sb[sc + qIdx.toNat]?.getD 0#32 :=
                            hsb_idx (by omega) (by rw [hsc_q])
                          have hqi_lt : qi.toNat < qn := by
                            have hc' := ‹qi.toNat < sb[2 * scBv.toNat + qIdx.toNat].toNat›
                            rw [hqn_eq] at hc'; exact hc'
                          have hro_qi_sum : sb[scBv.toNat + qIdx.toNat].toNat + qi.toNat =
                              ro + qi.toNat := by rw [hro_eq]
                          have hro_qi : (sb[(scBv + qIdx).toNat] + qi).toNat = ro + qi.toNat := by
                            rw [BitVec.toNat_add, hro_eq']
                            dsimp only [ro, qn, sc] at hro_qn' hqi_lt ⊢
                            exact Nat.mod_eq_of_lt (by omega)
                          have hro_qi_sb : (BitVec.setWidth 64
                              (sb[(scBv + qIdx).toNat] + qi)).toNat < sb.length := by
                            rw [BitVec.toNat_setWidth, hro_qi]
                            dsimp only [ro, qn, sc] at hro_qn' hqi_lt ⊢
                            rw [Nat.mod_eq_of_lt (by omega)]; omega
                          have hqi1 : (qi + 1).toNat = qi.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
                            dsimp only [ro, qn, sc] at hro_qn' hqi_lt ⊢
                            exact Nat.mod_eq_of_lt (by omega)
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                apply wp_join_state1 (fun x : BitVec 64 => x) RState
                                · rintro Jsw ntw mw ⟨hntw_le, tmk_w, tlits_w, htmk_w, htlits_w,
                                      htinv_w, hmw⟩
                                  rw [Blocks.get_here]; dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        refine hrecr (ntw, qi + 1) mw
                                          (by dsimp only; rw [hqi1]; omega)
                                          ⟨by rw [hqi1]; omega, hntw_le, tmk_w, tlits_w,
                                            htmk_w, htlits_w, htinv_w, hmw⟩
                                · intro Jsw hJsw
                                  dsimp only
                                  have hro_qi_lt : sb[scBv.toNat + qIdx.toNat].toNat + qi.toNat <
                                      sb.length := by
                                    rw [hro_qi_sum]
                                    dsimp only [ro, qn, sc] at hro_qn' hqi_lt ⊢
                                    omega
                                  have hw_eq : sb[sb[scBv.toNat + qIdx.toNat].toNat + qi.toNat] =
                                      sb[ro + qi.toNat]?.getD 0#32 :=
                                    hsb_idx hro_qi_lt hro_qi_sum
                                  have hrow_qi : FactorRowRefOk cur_cv mv al ar
                                      sb[sb[scBv.toNat + qIdx.toNat].toNat + qi.toNat] := by
                                    rw [hw_eq]; exact hrow qi.toNat hqi_lt
                                  exact fac_touch_word_wp (cur_cv := cur_cv) (mv := mv) (al := al)
                                    (by unfold dimacsBound; exact hmv)
                                    hcap_v hcap_le htmk_r htlits_r
                                    (by unfold dimacsBound; exact hal_lt) hal_le hntr_le htinv_r
                                    hrow_qi (fun hr => hwf_ref _ hr)
                                    (by simpa only [sep_assoc] using hmr)
                                    (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
                                      hJsw nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv',
                                        by simpa only [sep_assoc] using hm'⟩)
                      · ftactic =>
                          exact hJs1 ntr tmk_r tlits_r mr hntr_le htmk_r htlits_r htinv_r
                            (by simpa only [sep_assoc] using hmr)
          · intro Jsnq hJsnq
            dsimp only
            exact fac_touch_push_wp (by unfold dimacsBound; exact hmv) hcap_le htmk_2 htlits_2
              hnt2_le htinv_2 (by simpa only [sep_assoc] using hm2)
              (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
                hJsnq nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv',
                  by simpa only [sep_assoc] using hm'⟩)
        · intro Jsq hJsq
          dsimp only
          exact fac_touch_push_wp (by unfold dimacsBound; exact hmv) hcap_le htmk_l htlits_l
            hnt_le htinv (by simpa only [sep_assoc] using hm)
            (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
              hJsq nt' m' ⟨hnt', tmk', tlits', htmk', htlits', htinv',
                by simpa only [sep_assoc] using hm'⟩)

@[expose] public noncomputable def facTouchScanExpr {rs : List Ty}
    (hp tmPtr trPtr rpPtr : BitVec 64) (hsz : BitVec 32)
    (J : Cont [i32]) : Expr Val Cont rs :=
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 920, PUnit.unit) fun p36 =>
  cLd i64 (Arg.var p36.fst) fun ld =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 112, PUnit.unit) fun p37 =>
  cLd i64 (Arg.var p37.fst) fun ld7 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 928, PUnit.unit) fun p38 =>
  cLd i64 (Arg.var p38.fst) fun ld8 =>
  Expr.call (as := [i64]) (bs := [i32]) "kissat_factor_steps_cap"
    (Arg.var ld8, PUnit.unit) fun p39 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 1144, PUnit.unit) fun p40 =>
  cLd i64 (Arg.var p40.fst) fun ld9 =>
  cLet (OpCode.trunc 64 32) (Arg.var ld9, PUnit.unit) fun p41 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 776, PUnit.unit) fun p42 =>
  cLd i64 (Arg.var p42.fst) fun ld10 =>
  cLet (OpCode.sext 32 64) (Arg.imm (t := i32) 1, PUnit.unit) fun p43 =>
  cLet (OpCode.shl i64) (Arg.var ld10, Arg.var p43.fst, PUnit.unit) fun p44 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 808, PUnit.unit) fun p45 =>
  cLd i64 (Arg.var p45.fst) fun ld11 =>
  cLet (OpCode.add i64) (Arg.var hp, Arg.imm 856, PUnit.unit) fun p46 =>
  cLd i64 (Arg.var p46.fst) fun ld12 =>
  cLet (OpCode.add i32) (Arg.var p41.fst, Arg.imm 1, PUnit.unit) fun p47 =>
  Expr.group (sig := [[i64, i32]]) (fun Js1 => Blocks.cons (fun (p48 : Tup Val [i64, i32]) =>
    cLet (OpCode.cmp CmpOp.ugt i32) (Arg.var p48.snd.fst, Arg.imm 0, PUnit.unit) fun p49 =>
    Expr.jnz (Arg.var p49.fst)
      (cLet (OpCode.sub i32) (Arg.var p48.snd.fst, Arg.imm 1, PUnit.unit) fun p =>
       facTouchRowExpr ld ld7 p44.fst ld11 ld12 p39.fst p.fst p48.fst Js1.fst)
      (facClearUpdExpr hp tmPtr trPtr rpPtr p44.fst ld11 ld12 hsz p48.fst J))
    Blocks.nil) fun Js1 =>
  Expr.jump Js1.fst (Arg.imm (t := i64) 0, Arg.var p47.fst, PUnit.unit)

public theorem fac_touch_scan_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCap : Γ.Has "kissat_factor_steps_cap" factorStepsCapSpec)
    (hUpd : Γ.Has "kissat_factor_update_literal" factorUpdateLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp tmPtr trPtr rpPtr : BitVec 64} {hsz : BitVec 32} {J : Cont [i32]} {m : Mem 64}
    {h_t : FullHdr} {vs_t : ArrVals} {R : Mem 64 → Prop} {bk : Nat}
    (htm_p : tmPtr = h_t.tarjan_mark) (htr_p : trPtr = h_t.tarjan_reach)
    (hrp_p : rpPtr = h_t.repr)
    (hb_t : FactorHdrBounds h_t) (hlen_t : ArrLensOk h_t factorAllArrs vs_t)
    (hw_t : FactorWitnessInv F0 F_cur h_t vs_t) (hlm_t : LmZero h_t vs_t)
    (hhsz_le : hsz.toNat ≤ 2 * h_t.cur_vars.toNat)
    (htm_lt : ∀ i < hsz.toNat, (vs_t.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat)
    (hbva : FactorBvaCommittedOk h_t vs_t bk)
    (hm : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs_t ⋆ R) m)
    (hJ : ∀ (hsz' : BitVec 32) (vs' : ArrVals) (m' : Mem 64),
      hsz'.toNat ≤ 2 * h_t.cur_vars.toNat →
      ArrLensOk h_t factorAllArrs vs' → LmZero h_t vs' →
      (∀ a ∈ factorAllArrs, a ∉ facUpdLoopArrs → a ≠ .lit_mark → vs'.get a = vs_t.get a) →
      vs'.watch_vec = vs_t.watch_vec →
      (∀ i < hsz'.toNat, (vs'.tarjan_mark[i]?.getD 0#32).toNat < 2 * h_t.cur_vars.toNat) →
      (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs vs' ⋆ R) m' →
      J (hsz', PUnit.unit) m') :
    wp Γ Q X (facTouchScanExpr hp tmPtr trPtr rpPtr hsz J) m := by
  dsimp only [facTouchScanExpr, cLet, cLd, cSt]
  have hmv_lt := hb_t.max_vars_lt
  have hsc_lt := hb_t.scratch_cap_lt
  have hal_lt := hb_t.arena_cap_lt
  unfold dimacsBound at hmv_lt hsc_lt hal_lt
  have hcv_mv := hb_t.cur_vars_le
  have hal_le := hb_t.arena_len_le
  rcases hbva with ⟨hbk_sc, hrsz_eq, hbva_q⟩
  let sc := factorStepsCap h_t.scratch_cap.toNat
  have h3sc : 3 * sc ≤ h_t.scratch_cap.toNat := fac_steps_cap_le_div3 _
  have hm_t := arrSet_carve_sep facTouchArrs_sub factorAllArrs_nodup facTouchArrs_nodup hm
  generalize hRt : ArrSet h_t (factorAllArrs.filter fun x =>
    decide ¬x ∈ facTouchArrs) vs_t ⋆ R = Rt
  have hm_t' : (Eq (h_t.At hp) ⋆ (array (t := Ty.bits 8) h_t.lit_mark vs_t.lit_mark ⋆
      (array (t := i32) h_t.arena vs_t.arena ⋆ (array (t := i32) h_t.work_stk2 vs_t.work_stk2 ⋆
        (array (t := i32) h_t.scratch_buf vs_t.scratch_buf ⋆ Rt))))) m := by
    rw [← hRt]
    simpa only [facTouchArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp, sep_assoc]
      using hm_t
  clear hm_t hm
  have har_l : vs_t.arena.length = h_t.arena_cap.toNat := hlen_t .arena (by decide)
  have hsb_l : vs_t.scratch_buf.length = h_t.scratch_cap.toNat := hlen_t .scratch_buf (by decide)
  have hlm_l : vs_t.lit_mark.length = 2 * h_t.max_vars.toNat := hlen_t .lit_mark (by decide)
  have hws2_l : vs_t.work_stk2.length = 2 * h_t.max_vars.toNat := hlen_t .work_stk2 (by decide)
  have hcap_nl : (h_t.cur_vars <<< (1 : BitVec 64)).toNat = 2 * h_t.cur_vars.toNat :=
    fac_bv64_shl1_toNat (by omega)
  have hrsz_trunc : (BitVec.setWidth 32 h_t.res_sz + 1).toNat = bk + 1 := by
    rw [hrsz_eq, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (1 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps_nogrp
    fcall hCap
    fsteps_nogrp
    · ftactic =>
        have hm_t'' := fac_touch_carve_swap hm_t'
        clear hm_t'
        apply wp_while_state (α := BitVec 64 × BitVec 32)
          (fun (nt, idx) => (nt, idx, ()))
          (fun (_, idx) => idx.toNat)
          (fun (nt, idx) mx => idx.toNat ≤ bk + 1 ∧ nt.toNat ≤ 2 * h_t.cur_vars.toNat ∧
            ∃ tmk' tlits',
              tmk'.length = 2 * h_t.max_vars.toNat ∧
              tlits'.length = 2 * h_t.max_vars.toNat ∧
              FactorTouchInv (2 * h_t.cur_vars.toNat) h_t.max_vars.toNat nt.toNat tmk' tlits' ∧
              (array (t := Ty.bits 8) h_t.lit_mark tmk' ⋆
                array (t := i32) h_t.work_stk2 tlits' ⋆
                array (t := i32) h_t.arena vs_t.arena ⋆
                array (t := i32) h_t.scratch_buf vs_t.scratch_buf ⋆
                (Eq (h_t.At hp) ⋆ Rt)) mx)
        · intro J1 hJ1
          exact hJ1 (0#64, BitVec.setWidth 32 h_t.res_sz + 1) m
            ⟨by rw [hrsz_trunc]; exact Nat.le_refl _, Nat.zero_le _, vs_t.lit_mark, vs_t.work_stk2,
              hlm_l, hws2_l, factorTouchInv_init hlm_l hws2_l hlm_t,
              by simpa only [sep_assoc] using hm_t''⟩
        · rintro J1 ⟨nt, idx⟩ ms ⟨hidx_le, hnt_le, tmk_1, tlits_1, htmk_1, htlits_1, htinv_1,
              hms⟩ hrec1
          rw [Blocks.get_here]; dsimp only
          sym =>
            fstep
            fstep
            · ftactic =>
                rw [wp_let_sub_eq]
                simp only [lift2, Arg.val_var, Arg.val_imm]
                have hidx_pos : 0 < idx.toNat := by
                  simpa using (by assumption : BitVec.toNat 0 < idx.toNat)
                have hidx1 : (idx - 1).toNat = idx.toNat - 1 := by
                  rw [BitVec.toNat_sub, show (1 : BitVec 32).toNat = 1 from rfl]; omega
                have hq_le : (idx - 1).toNat ≤ bk := by rw [hidx1]; omega
                obtain ⟨_, hro_qn, hrow⟩ := hbva_q (idx - 1).toNat hq_le
                have hsc_bv : (BitVec.ofNat 32 sc).toNat = sc := Nat.mod_eq_of_lt (by omega)
                exact fac_touch_row_wp (cur_cv := h_t.cur_vars.toNat) (mv := h_t.max_vars.toNat)
                  (al := h_t.arena_len.toNat) (scCap := h_t.scratch_cap.toNat) (nt := nt)
                  (by unfold dimacsBound; exact hmv_lt) hcap_nl
                  (by erw [hcap_nl]; omega) htmk_1 htlits_1
                  (by unfold dimacsBound; omega) (by omega)
                  (by unfold dimacsBound; exact hsc_lt) hsb_l hsc_bv
                  (by rw [hidx1]; omega) (by erw [hcap_nl]; exact hnt_le)
                  (by erw [hcap_nl]; exact htinv_1) hro_qn hrow
                  (fun r hr => Nat.le_trans (hw_t.arena.refs_wf r hr).2.2.1
                    (hw_t.arena.refs_wf r hr).2.2.2.1)
                  (by simpa only [sep_assoc] using hms)
                  (fun nt' tmk' tlits' m' hnt' htmk' htlits' htinv' hm' =>
                    hrec1 (nt', idx - 1) m' (by dsimp only; rw [hidx1]; omega)
                      ⟨by omega, by erw [hcap_nl] at hnt'; exact hnt', tmk', tlits', htmk',
                        htlits', by erw [hcap_nl] at htinv'; exact htinv', hm'⟩)
            · ftactic =>
                clear hrec1
                rw [← hRt] at hms
                have hm_cl_in : (Eq (h_t.At hp) ⋆ ArrSet h_t factorAllArrs
                    (facSetClear vs_t tmk_1 tlits_1) ⋆ R) ms := by
                  have h1 : (Eq (h_t.At hp) ⋆ ArrSet h_t facTouchArrs
                      (facSetClear vs_t tmk_1 tlits_1) ⋆
                      ArrSet h_t (factorAllArrs.filter fun x => decide ¬x ∈ facTouchArrs) vs_t ⋆
                      R) ms := by
                    have hlm_eq : (facSetClear vs_t tmk_1 tlits_1).lit_mark = tmk_1 := rfl
                    have har_eq : (facSetClear vs_t tmk_1 tlits_1).arena = vs_t.arena := rfl
                    have hws_eq : (facSetClear vs_t tmk_1 tlits_1).work_stk2 = tlits_1 := rfl
                    have hsb_eq : (facSetClear vs_t tmk_1 tlits_1).scratch_buf =
                        vs_t.scratch_buf := rfl
                    have h2 := fac_touch_uncarve_swap (by simpa only [sep_assoc] using hms)
                    simpa only [facTouchArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map, sep_emp,
                      sep_assoc, hlm_eq, har_eq, hws_eq, hsb_eq] using h2
                  have h3 := arrSet_uncarve_sep facTouchArrs_sub factorAllArrs_nodup
                    facTouchArrs_nodup (FullHdr.CfgEq.refl h_t)
                    (fun a ha hna => facSetClear_touch_out a ha hna)
                    (by simpa only [sep_assoc] using h1)
                  simpa only [sep_assoc] using h3
                exact fac_clear_upd_wp hUpd htm_p htr_p hrp_p
                  (show (h_t.cur_vars <<< BitVec.signExtend 64 1#32) = h_t.cur_vars <<< 1#64 from
                    rfl)
                  rfl rfl hb_t hlen_t hhsz_le htm_lt htmk_1 htlits_1 hnt_le htinv_1 hm_cl_in hJ

end LeanQbe.T.Examples.Kissat.Proofs.Factor
