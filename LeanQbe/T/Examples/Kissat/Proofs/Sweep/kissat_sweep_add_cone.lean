/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ConeHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_add_cone` (`Proofs.Sweep.kissat_sweep_add_cone`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.C0HeadStep LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. C0 Sub-Expressions -/

private abbrev ePtr32 (p : Val i64) (i : Arg Val i32) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.zext 32 64) (i, ())) fun z => Expr.let_ (Op.mk (.mul i64) (Arg.var z.fst,
    Arg.imm 4, ())) fun o => Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.var o.fst, ())) fun a =>
      k a.fst

private abbrev eLd32 (p : Val i64) (i : Arg Val i32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  ePtr32 p i fun a => Expr.load i32 (Arg.var a) k

private abbrev eWvecAt (pWvec : Val i64) (lit : Val i32)
    (f : Val i64 → (Val i64 → Expr Val Cont [i64]) → Expr Val Cont [i64])
    (k : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.zext 32 64) (Arg.var lit, ())) fun z =>
  Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun s => Expr.let_ (Op.mk (.shl i64)
    (Arg.var z.fst, Arg.var s.fst, ())) fun sh => f sh.fst fun idx => Expr.let_ (Op.mk (.mul i64)
    (Arg.var idx, Arg.imm 4, ())) fun o => Expr.let_ (Op.mk (.add i64) (Arg.var pWvec,
    Arg.var o.fst, ())) fun a => Expr.load i32 (Arg.var a.fst) fun v32 => Expr.let_ (Op.mk
    (.zext 32 64) (Arg.var v32, ())) fun v64 => k v64.fst
private abbrev eWvec0 (pWvec : Val i64) (lit : Val i32) := eWvecAt pWvec lit fun sh g => g sh
private abbrev eWvec1 (pWvec : Val i64) (lit : Val i32) := eWvecAt pWvec lit fun sh g =>
  Expr.let_ (Op.mk (.add i64) (Arg.var sh, Arg.imm 1, ())) fun sh1 => g sh1.fst

private abbrev eIf32 (op : CmpOp) (a b : Arg Val i32) (t e : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.cmp op i32 .bool rfl) (a, b, ())) fun p => Expr.jnz (Arg.var p.fst) t e

private abbrev eByteZ (op : CmpOp) (v : Val i8) (t e : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) fun z8 => Expr.let_ (Op.mk (.sext 8 32)
    (Arg.var v, ())) fun vs => Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8.fst, ())) fun z32 =>
      eIf32 op (Arg.var vs.fst) (Arg.var z32.fst) t e

private abbrev eJ4 (J : Cont [i32, i32, .bool, i64]) (a b : Val i32) (c : Arg Val .bool)
    (d : Val i64) : Expr Val Cont [i64] := Expr.jump J (Arg.var a, Arg.var b, c, Arg.var d, ())

private def coneOccScanExpr (pAr pVals pFl pTmk pTmp pWs : Val i64)
    (aCr aSz aPol aCv aCurTmk aLimV : Arg Val i32) (aLimW : Arg Val .bool) (aNvW : Arg Val i32)
    (k_drop k_done : Val i32 → Arg Val .bool → Val i32 → Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun Js => Blocks.cons (fun p : Tup Val [i32, i32, i32] =>
    eIf32 .ult (Arg.var p.snd.snd.fst) aSz
     (Expr.let_ (Op.mk (.zext 32 64) (aCr, ())) fun pcrz =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pcrz.fst, Arg.imm 3, ())) fun pcr3 =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.snd.snd.fst, ())) fun pidxz =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pcr3.fst, Arg.var pidxz.fst, ())) fun paid =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var paid.fst, Arg.imm 4, ())) fun paoff =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var paoff.fst, ())) fun pa =>
      Expr.load i32 (Arg.var pa.fst) fun pl =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var pl, ())) fun plz =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pVals, Arg.var plz.fst, ())) fun pv =>
      Expr.load i8 (Arg.var pv.fst) fun pval =>
      eByteZ .sgt pval (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst)
       (Expr.group (fun _ => Blocks.cons (fun q : Tup Val [i32, .bool, .bool, i32] =>
          Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.fst, Arg.imm 1, ())) fun pidx1 =>
          Expr.jump Js.fst (Arg.var q.fst, Arg.var q.snd.snd.snd.fst, Arg.var pidx1.fst, ()))
          Blocks.nil) fun Jn =>
        eByteZ .eq pval
         (Expr.let_ (Op.mk (.lshr i32) (Arg.var pl, Arg.imm 1, ())) fun plv =>
          eLd32 pFl (Arg.var plv.fst) fun pflv =>
          Expr.let_ (Op.mk (.and i32) (Arg.var pflv, Arg.imm 1, ())) fun pfla1 =>
          eIf32 .eq (Arg.var pfla1.fst) (Arg.imm 0) (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst)
           (eLd32 pTmk (Arg.var plv.fst) fun pltm =>
            Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] =>
              Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] =>
                Expr.group (fun _ => Blocks.cons (fun u : Tup Val [i32, .bool, .bool] =>
                  ePtr32 pTmp (Arg.var p.snd.fst) fun pta =>
                  eLd32 pTmk (Arg.var plv.fst) fun ptmlv =>
                  Expr.let_ (Op.mk (.sub i32) (Arg.var ptmlv, Arg.imm 1, ())) fun pt1 =>
                  Expr.let_ (Op.mk (.shl i32) (Arg.var pt1.fst, Arg.imm 1, ())) fun ptsh =>
                  Expr.let_ (Op.mk (.and i32) (Arg.var pl, Arg.imm 1, ())) fun plpol =>
                  Expr.let_ (Op.mk (.or i32) (Arg.var ptsh.fst, Arg.var plpol.fst, ())) fun pnl =>
                  Expr.store (t := i32) (Arg.var pnl.fst) (Arg.var pta) <|
                  Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.fst, Arg.imm 1, ())) fun pcnt1 =>
                  Expr.jump Jn.fst (Arg.var u.fst, Arg.var u.snd.fst, Arg.var u.snd.snd.fst,
                    Arg.var pcnt1.fst, ())) Blocks.nil) fun Ju =>
                eIf32 .eq (Arg.var pltm) (Arg.imm 0)
                 (eIf32 .uge (Arg.var p.fst) aLimV
                   (k_drop p.fst (Arg.imm true) p.snd.fst p.snd.snd.fst)
                   (ePtr32 pWs (Arg.var p.fst) fun pwsa =>
                    Expr.store (t := i32) (Arg.var plv.fst) (Arg.var pwsa) <|
                    Expr.let_ (Op.mk (.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun pnv1 =>
                    ePtr32 pTmk (Arg.var plv.fst) fun ptma4 =>
                    Expr.store (t := i32) (Arg.var pnv1.fst) (Arg.var ptma4) <|
                    Expr.jump Ju.fst (Arg.var pnv1.fst, aLimW, Arg.imm false, ())))
                 (Expr.jump Ju.fst (Arg.var p.fst, aLimW, Arg.imm false, ()))) Blocks.nil) fun Jc =>
              eIf32 .eq (Arg.var plv.fst) aCv
               (Expr.let_ (Op.mk (.and i32) (Arg.var pl, Arg.imm 1, ())) fun pl1 =>
                eIf32 .ult (Arg.var pl1.fst) aPol (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst)
                  (Expr.jump Jc.fst ())) (Expr.jump Jc.fst ())) Blocks.nil) fun Jb =>
            eIf32 .ne (Arg.var pltm) (Arg.imm 0)
             (eIf32 .ult (Arg.var pltm) aCurTmk (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst)
                (Expr.jump Jb.fst ())) (Expr.jump Jb.fst ())))
         (Expr.jump Jn.fst (Arg.var p.fst, aLimW, Arg.imm false, Arg.var p.snd.fst, ()))))
     (k_done p.fst aLimW p.snd.fst p.snd.snd.fst)) Blocks.nil) fun Jscan =>
  Expr.jump Jscan.fst (aNvW, Arg.imm 0, Arg.imm 0, ())

private def coneOccClauseExpr (pH pAr pVals pFl pTmk pTmp pWs pK : Val i64)
    (aCr aSz aPol aCv aCurTmk aLimV : Arg Val i32) (ncW : Val i32) (aLimW : Arg Val .bool)
    (aNvW : Arg Val i32) (k_drop k_add : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun p : Tup Val [i32, .bool, .bool, i32, i32] =>
    Expr.jnz (Arg.var p.snd.snd.fst)
      (coneRollbackLoopExpr pWs pTmk aNvW (Arg.var p.fst) fun nvr => k_drop nvr ncW p.snd.fst)
      (coneAddClauseBlockExpr pH pTmp pK pWs pTmk (Arg.var p.snd.snd.snd.fst) aNvW
        (Arg.var p.fst) (Arg.var ncW) aLimV (Arg.var p.snd.fst) k_add)) Blocks.nil) fun Jcl =>
  coneOccScanExpr pAr pVals pFl pTmk pTmp pWs aCr aSz aPol aCv aCurTmk aLimV aLimW aNvW
    (fun nv lim cnt idx => Expr.jump Jcl.fst (Arg.var nv, lim, Arg.imm true, Arg.var cnt,
      Arg.var idx, ()))
    (fun nv lim cnt idx => Expr.jump Jcl.fst (Arg.var nv, lim, Arg.imm false, Arg.var cnt,
      Arg.var idx, ()))

private def coneOccWatchBodyExpr (pH pAr pWstk pVals pFl pTmk pTmp pWs pK pWEnd : Val i64)
    (aPol aCv aCurTmk aLimV : Arg Val i32) (nvW ncW : Val i32) (limW : Val .bool) (p1 : Val i64)
    (k_cont k_add k_brk : Val i32 → Val i32 → Val .bool → Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var p1, Arg.var pWEnd, ())) fun hge =>
  Expr.jnz (Arg.var hge.fst) (k_brk nvW ncW limW p1)
   (Expr.let_ (Op.mk (.mul i64) (Arg.var p1, Arg.imm 4, ())) fun pw1o =>
    Expr.let_ (Op.mk (.add i64) (Arg.var pWstk, Arg.var pw1o.fst, ())) fun pw1a =>
    Expr.load i32 (Arg.var pw1a.fst) fun cr =>
    Expr.let_ (Op.mk (.add i64) (Arg.var p1, Arg.imm 1, ())) fun p2 =>
    Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun crz =>
    Expr.let_ (Op.mk (.add i64) (Arg.var crz.fst, Arg.imm 3, ())) fun cr3 =>
    Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 48, ())) fun pala =>
    Expr.load i64 (Arg.var pala.fst) fun al1 =>
    Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var cr3.fst, Arg.var al1, ())) fun hgt1 =>
    Expr.jnz (Arg.var hgt1.fst) (k_cont nvW ncW limW p2.fst)
     (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun crz2 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var crz2.fst, Arg.imm 2, ())) fun cszi =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var cszi.fst, Arg.imm 4, ())) fun cszo =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var cszo.fst, ())) fun csza =>
      Expr.load i32 (Arg.var csza.fst) fun sz =>
      eLd32 pAr (Arg.var cr) fun hdr =>
      Expr.let_ (Op.mk (.or i32) (Arg.imm 524288, Arg.imm 4194304, ())) fun gmsk =>
      Expr.let_ (Op.mk (.and i32) (Arg.var hdr, Arg.var gmsk.fst, ())) fun hg =>
      eIf32 .ne (Arg.var hg.fst) (Arg.imm 0) (k_cont nvW ncW limW p2.fst)
       (eIf32 .ult (Arg.var sz) (Arg.imm 3) (k_cont nvW ncW limW p2.fst)
         (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun crz4 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var crz4.fst, Arg.imm 3, ())) fun cr3' =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var sz, ())) fun szz =>
          Expr.let_ (Op.mk (.add i64) (Arg.var cr3'.fst, Arg.var szz.fst, ())) fun cend =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 48, ())) fun pala2 =>
          Expr.load i64 (Arg.var pala2.fst) fun al2 =>
          Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var cend.fst, Arg.var al2, ()))
            fun hgt2 =>
          Expr.jnz (Arg.var hgt2.fst) (k_cont nvW ncW limW p2.fst)
            (coneOccClauseExpr pH pAr pVals pFl pTmk pTmp pWs pK (Arg.var cr) (Arg.var sz)
              aPol aCv aCurTmk aLimV ncW (Arg.var limW) (Arg.var nvW)
              (fun nv' nc' lim' => k_cont nv' nc' lim' p2.fst)
              (fun nv' nc' lim' => k_add nv' nc' lim' p2.fst))))))

/-! ## 2. Occurrence Scan Pure Transition Helpers -/

private theorem cone_sw64 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem cone_occ_hdr_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {cr sz : BitVec 32} (hbd : cr.toNat < vs.arena.length) (hb : SweepHdrBounds h)
    (hlen : ArrLensOk h sweepConeArrs vs) (hw : SweepDenseInvW F0 F_cur h vs)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs.arena cr.toNat)
    (hgr0 : vs.arena[cr.toNat]'hbd &&& (0x00080000#32 ||| 0x00400000#32) = 0#32) :
    arenaClauseGarb vs.arena cr.toNat = false ∧ cr.toNat + 3 + sz.toNat ≤ vs.arena.length ∧
    sz.toNat ≤ h.cur_vars.toNat ∧ cr.toNat + 3 + sz.toNat ≤ h.arena_len.toNat := by
  have hwf := hw.witness.arena.refs_wf cr.toNat hcr_ref; have hal_le := cone_len_ar hlen
  have hlen_al : cr.toNat + 3 + sz.toNat ≤ h.arena_len.toNat := by
    rw [hsz_eq]; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hlen_ar : cr.toNat + 3 + sz.toNat ≤ vs.arena.length := by
    have := hb.dense.arena_len_le; omega
  have hhdr_at : arenaHdr vs.arena cr.toNat = vs.arena[cr.toNat]'hbd := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hbd, Option.getD_some]
  have hng : arenaClauseGarb vs.arena cr.toNat = false := by
    unfold arenaClauseGarb; rw [hhdr_at]
    have hbit : vs.arena[cr.toNat]'hbd &&& 0x00080000#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _; have hg := congrArg (·.getLsbD i) hgr0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hg ⊢
      by_cases hb : (0x00080000#32 : BitVec 32).getLsbD i = true <;> simp_all
    simp [hbit]
  have hnd_cl := hw.arena_nodup cr.toNat hcr_ref hng
  have hlits_eq : arenaClauseLits vs.arena cr.toNat =
      (List.range sz.toNat).map fun i => (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat := by
    rw [arenaClauseLits, ← hsz_eq]; apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro i _ h2; have hi : i < sz.toNat := by simpa using h2
      have hbi : cr.toNat + 3 + i < vs.arena.length := by omega
      simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hbi]
  have hf_lt : ∀ i < sz.toNat,
      (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2 < h.cur_vars.toNat := fun i hi => by
    have hm := hw.witness.arena.lits_lt cr.toNat hcr_ref hng _
      (by rw [hlits_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩); omega
  have hnd_vars : ((List.range sz.toNat).map fun i =>
      (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2).Nodup := by
    rw [hlits_eq, List.map_map] at hnd_cl; simpa only [Function.comp_def] using hnd_cl
  have hsz_le_cv : sz.toNat ≤ h.cur_vars.toNat := by
    simpa using cone_nodup_subset_length (n := h.cur_vars.toNat) hnd_vars fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv; exact hf_lt i (by simpa using hi)
  exact ⟨hng, hlen_ar, hsz_le_cv, hlen_al⟩

private theorem cone_occ_clause_entails_filtered {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs0 : ArrVals} {cr : BitVec 32} {ws tmp : List (BitVec 32)} {cnt : Nat}
    (hw : SweepDenseInvW F0 F_cur h vs0)
    (hcr : cr.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat) (hng : arenaClauseGarb vs0.arena
      cr.toNat = false) (hcov : ∀ l ∈ arenaClauseLits vs0.arena cr.toNat,
        vs0.values[l]?.getD 0#8 = 255#8 ∨ l ∈ (tmp.take cnt).map (coneLift ws ·.toNat)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take cnt).map (coneLift ws ·.toNat))) := by
  rw [CNF.entails_clause_def]; intro α hα; have hent := hw.witness.arena.entails cr.toNat hcr hng
  rw [CNF.entails_clause_def] at hent; have hcl := (clauseEvalVal_iff α _).mpr (hent α hα)
  rw [← clauseEvalVal_iff]; simp only [clauseEvalVal, List.any_eq_true] at hcl ⊢
  obtain ⟨l, hl_mem, hl_sat⟩ := hcl; rcases hcov l hl_mem with hf | hl_in
  · have hfent := dense_vals_false_entails (hw.witness.toLevel0 hw.cur_level_zero)
      (hw.witness.arena.lits_lt cr.toNat hcr hng l hl_mem) hf
    have hnsat := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hfent α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      show l ^^^ 1 = litNeg l from rfl, evalLitVal_litNeg] at hnsat
    cases hs : evalLitVal α l <;> simp_all
  · exact ⟨l, hl_in, hl_sat⟩

private theorem cone_occ_scan_tmp_step {F_cur : List (List Nat)} {h : FullHdr}
    {mvC cv qi_l savedNv nv_k nv_u cr sz cnt idx lit_k : BitVec 32} {vs0 vs_k vs_u : ArrVals}
    {ws0 scr0 : List (BitVec 32)} {F0 : CNF Nat} {nc_w ilv : Nat} (hb : SweepHdrBounds h)
    (_hw : SweepDenseInvW F0 F_cur h vs0)
    (hsb : ConeScanBase F_cur mvC h vs0 vs_k cv qi_l savedNv ws0 scr0 cr nv_k.toNat nc_w
      cnt.toNat idx.toNat)
    (hsu : ConeSavedBase F_cur mvC h vs0 vs_u cv qi_l savedNv ws0 scr0 nv_u.toNat nc_w)
    (htmp_eq : vs_u.tmp_lits = vs_k.tmp_lits)
    (hws_eq : ∀ j < nv_k.toNat, vs_u.work_stk1[j]? = vs_k.work_stk1[j]?)
    (hnv_le : nv_k.toNat ≤ nv_u.toNat) (hstep_new : ∀ v, nv_k.toNat ≤ v → v < nv_u.toNat → v = ilv)
    (hidx_lt : idx.toNat < sz.toNat) (hsz_cv : sz.toNat ≤ h.cur_vars.toNat)
    (hcnt_le : cnt.toNat ≤ idx.toNat)
    (hlit_at : (vs0.arena[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat)
    (hilv_lt : ilv < nv_u.toNat)
    (hilv_ws : (vs_u.work_stk1[ilv]?.getD 0#32).toNat = lit_k.toNat / 2)
    (hilv_tmk : vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = BitVec.ofNat 32 (ilv + 1))
    (hnodup : ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).Nodup)
    (har_len : cr.toNat + 3 + sz.toNat ≤ vs0.arena.length)
    (hsz_eq : sz.toNat = arenaClauseSize vs0.arena cr.toNat) :
    let new_l := (vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 - 1#32) <<< 1 ||| lit_k &&& 1#32
    let vs_u' : ArrVals := { vs_u with tmp_lits := vs_u.tmp_lits.set cnt.toNat new_l }
    (cnt + 1#32).toNat = cnt.toNat + 1 ∧ (idx + 1#32).toNat = idx.toNat + 1 ∧
      ConeScanBase F_cur mvC h vs0 vs_u' cv qi_l savedNv ws0 scr0 cr
        nv_u.toNat nc_w (cnt + 1#32).toNat (idx + 1#32).toNat := by
  intro new_l vs_u'; have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have htmp_u := cone_len_tmp hsu.hlen; have htmp_k := htmp_eq ▸ htmp_u
  unfold dimacsBound at hdb
  have hcnt_lt31 : cnt.toNat < 2 ^ 31 := by omega
  have hidx_lt31 : idx.toNat < 2 ^ 31 := by omega
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := by bv_omega
  have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 := by bv_omega
  have hm1 : BitVec.ofNat 32 (ilv + 1) - 1#32 = BitVec.ofNat 32 ilv := by bv_omega
  have hilv_lt31 : ilv < 2 ^ 31 := by have := hsu.hcone.nv_le_cv; omega
  have hnew_n : new_l.toNat = 2 * ilv + lit_k.toNat % 2 := by
    dsimp only [new_l]; rw [hilv_tmk, hm1]
    have hbv : (BitVec.ofNat 32 ilv).toNat = ilv := Nat.mod_eq_of_lt (by omega)
    simpa only [hbv, show (1#32 : BitVec 32) = 1 from rfl] using
      cone_bv32_shl1_or_and1 (BitVec.ofNat 32 ilv) lit_k (by omega)
  have hnew_lift : coneLift vs_u'.work_stk1 new_l.toNat = lit_k.toNat := by
    change coneLift vs_u.work_stk1 new_l.toNat = lit_k.toNat; unfold coneLift
    rw [hnew_n, show (2 * ilv + lit_k.toNat % 2) / 2 = ilv by omega,
      show (2 * ilv + lit_k.toNat % 2) % 2 = lit_k.toNat % 2 by omega, hilv_ws]; omega
  have htake_u' : vs_u'.tmp_lits.take (cnt + 1#32).toNat =
      vs_u.tmp_lits.take cnt.toNat ++ [new_l] := by
    have hlt : (vs_u.tmp_lits.take cnt.toNat).length = cnt.toNat := by
      rw [List.length_take, htmp_u]; omega
    rw [hcnt1]; dsimp only [vs_u']; apply List.ext_getElem; · simp [htmp_u]; omega
    intro j hj1 _; rcases Nat.lt_succ_iff_lt_or_eq.mp (by simp at hj1; omega : j < cnt.toNat + 1)
        with hlt2 | rfl
    · rw [List.getElem_take, List.getElem_set_ne (by omega : cnt.toNat ≠ j),
        List.getElem_append_left (by omega), List.getElem_take]
    · simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, hlt]
  have hcl_vlen : ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).length = sz.toNat := by
    unfold arenaClauseLits; rw [List.length_map, List.length_map, List.length_take,
      List.length_drop, ← hsz_eq]; exact Nat.min_eq_left (by omega)
  have har_map : ∀ i (_hi : i < sz.toNat)
      (hi_v : i < ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).length),
      ((arenaClauseLits vs0.arena cr.toNat).map (· / 2))[i]'hi_v =
        (vs0.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2 := fun i _ hi_v => by
    refine Option.some.inj ?_; rw [← List.getElem?_eq_getElem hi_v]; unfold arenaClauseLits
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (by omega : cr.toNat + 3 + i < _)]; simp
  have hne_prev : ∀ j < cnt.toNat, (vs_k.tmp_lits[j]?.getD 0#32).toNat / 2 ≠ ilv :=
    fun j hj heq => by
      obtain ⟨p, _, hpeq⟩ := hsb.hvars j hj; have hj_lt := hsb.hlts j hj
      have hwk_p := hws_eq _ (by omega : (vs_k.tmp_lits[j]?.getD 0#32).toNat / 2 < nv_k.toNat)
      rw [heq] at hwk_p hpeq
      have hvar_eq : (vs0.arena[cr.toNat + 3 + p]?.getD 0#32).toNat / 2 = lit_k.toNat / 2 := by
        rw [hpeq, ← hwk_p, hilv_ws]
      have hp_v : p < ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).length := by omega
      have hk_v : idx.toNat < ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).length := by omega
      have hgp := har_map p (by omega) hp_v; have hgk := har_map idx.toNat hidx_lt hk_v
      rw [hlit_at] at hgk
      have := k1_list_nodup_getElem_inj hnodup hp_v hk_v (by rw [hgp, hgk, hvar_eq]); omega
  have hsu' : ConeSavedBase F_cur mvC h vs0 vs_u' cv qi_l savedNv ws0 scr0 nv_u.toNat nc_w :=
    ⟨cone_arrLens_set_tmp hsu.hlen (by simp), coneRoEq_set_tmp hsu.hro _,
     coneGuOk_set_tmp hsu.hgu_sav _, coneInv_set_tmp hsu.hcone _, hsu.htmk, hsu.hwk,
     hsu.hsav_le, hsu.hscr, hsu.hws⟩
  refine ⟨hcnt1, hidx1, hsu', fun j hj => ?_, fun i hi => ?_, fun j hj => ?_,
    fun j1 j2 hj1 hj2 hne => ?_, fun v hv1 hv2 => ?_⟩
  · rw [hcnt1] at hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> dsimp only [vs_u']
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j), htmp_eq]
      exact Nat.lt_of_lt_of_le (hsb.hlts j hlt) (by omega)
    · rw [List.getElem?_set_self (by omega), Option.getD_some]; omega
  · rw [hidx1] at hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rcases hsb.hcov i hlt with hfals | hmem
      · exact Or.inl hfals
      · right; rw [htake_u', List.map_append]; apply List.mem_append_left
        rcases List.mem_map.mp hmem with ⟨x, hx, heq_l⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj_cnt : j < cnt.toNat := by simp at hj; omega
        have hx_lt := hsb.hlts j hj_cnt; have hjk : j < vs_k.tmp_lits.length := htmp_k ▸ by omega
        have hju : j < vs_u.tmp_lits.length := htmp_eq ▸ hjk
        rw [List.getElem?_eq_getElem hjk, Option.getD_some] at hx_lt
        have hwk_eq_x := hws_eq _ (by omega : (vs_k.tmp_lits[j]'hjk).toNat / 2 < nv_k.toNat)
        refine List.mem_map.mpr ⟨vs_u.tmp_lits[j]'hju, ?_, ?_⟩
        · have hm' : (vs_u.tmp_lits.take cnt.toNat)[j]'(by rw [List.length_take, htmp_u]; omega) ∈
              vs_u.tmp_lits.take cnt.toNat := List.getElem_mem _; rwa [List.getElem_take] at hm'
        · rw [List.getElem_take] at heq_l; dsimp only [coneLift, vs_u'] at heq_l ⊢
          rw [show vs_u.tmp_lits[j]'hju = vs_k.tmp_lits[j]'hjk by simp only [htmp_eq], hwk_eq_x]
          exact heq_l
    · right; rw [htake_u', List.map_append]
      exact List.mem_append_right _ (by simp [hlit_at, hnew_lift])
  · rw [hcnt1] at hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> dsimp only [vs_u']
    · obtain ⟨p, _, hpeq⟩ := hsb.hvars j hlt; have hj_lt := hsb.hlts j hlt
      refine ⟨p, by rw [hidx1]; omega, ?_⟩
      rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j), htmp_eq, hws_eq _ (by omega)]
      exact hpeq
    · refine ⟨idx.toNat, by rw [hidx1]; omega, ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        show new_l.toNat / 2 = ilv by omega, hilv_ws, hlit_at]
  · rw [hcnt1] at hj1 hj2; rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with h1 | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h2 | rfl <;> dsimp only [vs_u']
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j1),
        List.getElem?_set_ne (by omega : cnt.toNat ≠ j2), htmp_eq]; exact hsb.hnd j1 j2 h1 h2 hne
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j1), List.getElem?_set_self (by omega),
        Option.getD_some, htmp_eq, show new_l.toNat / 2 = ilv by omega]; exact hne_prev j1 h1
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j2), List.getElem?_set_self (by omega),
        Option.getD_some, htmp_eq, show new_l.toNat / 2 = ilv by omega]; exact (hne_prev j2 h2).symm
    · exact False.elim (hne rfl)
  · by_cases hvn : v < nv_k.toNat <;> dsimp only [vs_u']
    · obtain ⟨i, _, hid⟩ := hsb.hsav_vars v hv1 hvn; refine ⟨i, by rw [hcnt1]; omega, ?_⟩
      rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ i), htmp_eq]; exact hid
    · refine ⟨cnt.toNat, by rw [hcnt1]; omega, ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        show new_l.toNat / 2 = ilv by omega, hstep_new v (by omega) hv2]

private theorem cone_occ_scan_skip_step {F_cur : List (List Nat)} {h : FullHdr}
    {mvC cv qi_l savedNv nv_k cr sz cnt idx : BitVec 32} {vs0 vs_k : ArrVals}
    {ws0 scr0 : List (BitVec 32)} {nc_w : Nat}
    (hsb : ConeScanBase F_cur mvC h vs0 vs_k cv qi_l savedNv ws0 scr0 cr nv_k.toNat nc_w
      cnt.toNat idx.toNat)
    (hidx_lt : idx.toNat < sz.toNat) (hsz_lt31 : sz.toNat < 2 ^ 31)
    (hfal : vs0.values[(vs0.arena[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat]?.getD 0#8 = 255#8) :
    (idx + 1#32).toNat = idx.toNat + 1 ∧
      ConeScanBase F_cur mvC h vs0 vs_k cv qi_l savedNv ws0 scr0 cr
        nv_k.toNat nc_w cnt.toNat (idx + 1#32).toNat := by
  have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 := by bv_omega
  refine ⟨hidx1, hsb.toSaved, hsb.hlts, fun i hi => ?_, fun j hj => ?_, hsb.hnd, hsb.hsav_vars⟩
  · rw [hidx1] at hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hsb.hcov i hlt
    · exact Or.inl hfal
  · obtain ⟨p, _, hpe⟩ := hsb.hvars j hj; exact ⟨p, by rw [hidx1]; omega, hpe⟩

/-! ## 3. Occurrence Scan (`coneOccScanExpr`), Clause, & Watch Body WP Proofs -/

private theorem cone_tmk_get {vs : ArrVals} {lk : BitVec 32}
    {ht_bd : lk.toNat / 2 < vs.tarjan_mark.length}
    {hlv_eq : (lk >>> (1 : Nat)).toNat = lk.toNat / 2}
    {htm_bd : (lk >>> (1 : Nat)).toNat < vs.tarjan_mark.length} :
    vs.tarjan_mark[lk.toNat / 2]?.getD 0#32 = vs.tarjan_mark[(lk >>> (1 : Nat)).toNat]'htm_bd := by
  rw [List.getElem?_eq_getElem ht_bd, Option.getD_some]
  exact cone_getElem_congr hlv_eq.symm ht_bd htm_bd

private theorem cone_occ_scan_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {mvC cr sz pol cv curTmk nvW qi_l : BitVec 32}
    {aCr aSz aPol aCv aCurTmk aLimV aNvW : Arg Val i32} {limW : Bool} {aLimW : Arg Val .bool}
    {vs0 vsW : ArrVals} {nc_w : Nat} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_drop k_done : Val i32 → Arg Val .bool → Val i32 → Val i32 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat) (haCr : aCr.val = cr)
    (haSz : aSz.val = sz) (_haPol : aPol.val = pol) (_haCv : aCv.val = cv)
    (_haCurTmk : aCurTmk.val = curTmk) (haLimV : aLimV.val.toNat ≤ mvC.toNat)
    (haLimW : aLimW.val = limW) (haNvW : aNvW.val = nvW) (hdense : SweepDenseInvW F0 F_cur h vs0)
    (hnd_cl : ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).Nodup)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vs0.arena cr.toNat) (hsz_cv : sz.toNat ≤ h.cur_vars.toNat)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ vs0.arena.length) (hqi_nv : qi_l.toNat < nvW.toNat)
    (hbW : ConeBase F_cur mvC h vs0 vsW cv qi_l nvW.toNat nc_w)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsW ⋆ R) m0)
    (hDrop : ∀ (nvE cntE idxE : BitVec 32) (limE : Bool) (aL : Arg Val .bool) vsE mE,
      aL.val = limE → ConeSavedBase F_cur mvC h vs0 vsE cv qi_l nvW vsW.work_stk1
        vsW.scratch_buf nvE.toNat nc_w → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsE ⋆ R) mE →
      wp Γ Q X (k_drop nvE aL cntE idxE) mE)
    (hDone : ∀ (nvE cntE idxE : BitVec 32) vsE mE, ConeScanBase F_cur mvC h vs0 vsE cv qi_l nvW
        vsW.work_stk1 vsW.scratch_buf cr nvE.toNat nc_w cntE.toNat idxE.toNat →
      idxE.toNat = sz.toNat → cntE.toNat ≤ idxE.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsE ⋆ R) mE →
      wp Γ Q X (k_done nvE aLimW cntE idxE) mE) :
    wp Γ Q X (coneOccScanExpr h.arena h.values h.flags h.tarjan_mark h.tmp_lits h.work_stk1
      aCr aSz aPol aCv aCurTmk aLimV aLimW aNvW k_drop k_done) m0 := by
  let ws0 := vsW.work_stk1; let scr0 := vsW.scratch_buf
  have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have hacap := hb.dense.arena_cap_lt; have hlen_ar0 := cone_len_ar hbW.hlen
  have hvs0_ar : vs0.arena.length = h.arena_cap.toNat := by rw [← hbW.hro.2.2.2.1, hlen_ar0]
  have hmv_ub := (kittenMaxVars_bounds hmin).2.1; unfold coneOccScanExpr
  refine wp_loop_inv (ts := [i32, i32, i32]) (fun (nv_k, cnt, idx, ()) mk =>
    idx.toNat ≤ sz.toNat ∧ cnt.toNat ≤ idx.toNat ∧ ∃ vs_k, ConeScanBase F_cur mvC h vs0 vs_k
      cv qi_l nvW ws0 scr0 cr nv_k.toNat nc_w cnt.toNat idx.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (fun (_, _, i, _) _ => sz.toNat - i.toNat) (fun Jscan _ => by
      sym => fsteps_nogrp; ftactic =>
      rw [haNvW]; exact ⟨Nat.zero_le _, Nat.zero_le _, vsW, ⟨ConeSavedBase.ofBase hbW, fun _ hj =>
        by simp at hj, fun _ hi => by simp at hi, fun _ hj => by simp at hj, fun _ _ h => by
        simp at h, fun _ _ h => by omega⟩, hm0⟩) ?_
  rintro Jscan ⟨nv_k, cnt, idx, ⟨⟩⟩ mk ⟨hik_le, hcnt_le, vs_k, hs_k, hmk⟩ ih
  have hsb_k := hs_k.toSaved; have har_k := cone_len_ar hsb_k.hlen
  have hvals_k : vs_k.values.length = 2 * h.max_vars.toNat := hsb_k.hlen .values (by decide)
  have hfl_k : vs_k.flags.length = h.max_vars.toNat := hsb_k.hlen .flags (by decide)
  have htm_k := cone_len_tmk hsb_k.hlen; have hws_k := cone_len_ws1 hsb_k.hlen
  have hae_k := hsb_k.hro.2.2.2.1; have hve_k := hsb_k.hro.1
  have hmk_u := hmk; rw [cone_arrSet_unfold] at hmk_u
  have hDrop0 := hDrop nv_k cnt idx limW aLimW vs_k mk haLimW hsb_k hmk
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hk_lt : idx.toNat < sz.toNat := by rw [← haSz]; assumption
      have hidx_k : idx.toNat + aCr.val.toNat + 3 = cr.toNat + 3 + idx.toNat := by rw [haCr]; omega
      have hidx_bd : idx.toNat + aCr.val.toNat + 3 < vs_k.arena.length := har_k ▸ by omega
      let lit_k : BitVec 32 := vs_k.arena[idx.toNat + aCr.val.toNat + 3]'hidx_bd
      have hlen_ar_idx : cr.toNat + 3 + idx.toNat < vs0.arena.length := by omega
      have hbd_k : cr.toNat + 3 + idx.toNat < vs_k.arena.length := har_k ▸ (by omega)
      have hlit_ar_val : vs0.arena[cr.toNat + 3 + idx.toNat]'hlen_ar_idx = lit_k := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hlen_ar_idx, ← hae_k,
          List.getElem?_eq_getElem hbd_k]
        exact congrArg some (cone_getElem_congr hidx_k hidx_bd hbd_k).symm
      have hlit_ar : (vs0.arena[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat := by
        rw [List.getElem?_eq_getElem hlen_ar_idx, Option.getD_some, hlit_ar_val]
      have hl_in_cl : lit_k.toNat ∈ arenaClauseLits vs0.arena cr.toNat :=
        (cone_mem_arenaClauseLits_iff hsz_eq (by omega) _).mpr ⟨idx.toNat, hk_lt, hlit_ar⟩
      have hl_lt_s := hdense.witness.arena.lits_lt cr.toNat hcr_ref hng _ hl_in_cl
      have hval_bd : lit_k.toNat < vs_k.values.length := hvals_k ▸ by omega
      have hval_bd64 := cone_sw64 lit_k ▸ hval_bd
      have hk1 : (idx + 1).toNat = idx.toNat + 1 := by unfold dimacsBound at hdb; bv_omega
      sym =>
      fsteps_nogrp
      · ftactic => exact hDrop0
      · ftactic =>
          have hc_slt : (0#32 : BitVec 32).slt ((vs_k.values[lit_k.toNat]'hval_bd).signExtend 32) =
              false := ‹_›
          have hnot_pos : (0#32 : BitVec 32).slt
              ((vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32) = true → False := by
            rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
            exact Bool.eq_false_iff.mp hc_slt
          refine wp_join_group (ts := [i32, .bool, .bool, i32]) (fun (nv_u, lim_u, drop_u, cnt_u,
            ()) m_u => lim_u = limW ∧ drop_u = false ∧ cnt.toNat ≤ cnt_u.toNat ∧ cnt_u.toNat ≤
              idx.toNat + 1 ∧ ∃ vs_u', ConeScanBase F_cur mvC h vs0 vs_u' cv qi_l nvW ws0 scr0 cr
                nv_u.toNat nc_w cnt_u.toNat (idx.toNat + 1) ∧
              (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u) ?_ ?_
          · rintro _ ⟨nv_u, _, _, cnt_u, ⟨⟩⟩ m_u ⟨_, _, _, hc1, vs_u', hs_u', hmu'⟩
            sym =>
            fsteps_nogrp
            · ftactic => rw [hk1]; omega
            · ftactic => exact ⟨hk1 ▸ hk_lt, hk1 ▸ hc1, vs_u', hk1 ▸ hs_u', hmu'⟩
          intro Jn _; have hlv_eq : (lit_k >>> (1 : Nat)).toNat = lit_k.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have hlv_lt : (lit_k >>> (1 : Nat)).toNat < h.cur_vars.toNat := by omega
          have hfl_bd : (lit_k >>> (1 : Nat)).toNat < vs_k.flags.length := hfl_k ▸ by omega
          have htm_bd : (lit_k >>> (1 : Nat)).toNat < vs_k.tarjan_mark.length := htm_k ▸ by omega
          have hfl_bd64 := cone_sw64 (lit_k >>> (1 : Nat)) ▸ hfl_bd
          have htm_bd64 := cone_sw64 (lit_k >>> (1 : Nat)) ▸ htm_bd
          sym =>
          fsteps_nogrp
          · ftactic => exact hDrop0
          · ftactic =>
              refine wp_join_group (ts := []) (fun () md => md = mk) ?_
                (fun _ _ => by sym => fsteps_nogrp <;> ftactic => first | exact rfl | exact hDrop0)
              rintro _ ⟨⟩ md hmd; subst md
              refine wp_join_group (ts := []) (fun () mc => mc = mk) ?_
                (fun _ _ => by sym => fsteps_nogrp <;> ftactic => first | exact rfl | exact hDrop0)
              rintro _ ⟨⟩ mc hmc; subst mc
              refine wp_join_group (ts := [i32, .bool, .bool]) (fun (nv_u, lim_u, drop_u, ()) m_u =>
                  lim_u = limW ∧ drop_u = false ∧ nv_k.toNat ≤ nv_u.toNat ∧ ∃ ilv,
                    ilv < nv_u.toNat ∧ (∀ v, nv_k.toNat ≤ v → v < nv_u.toNat → v = ilv) ∧ ∃ vs_u,
                      ConeSavedBase F_cur mvC h vs0 vs_u cv qi_l nvW ws0 scr0 nv_u.toNat nc_w ∧
                      vs_u.tmp_lits = vs_k.tmp_lits ∧ (∀ j < nv_k.toNat, vs_u.work_stk1[j]? =
                        vs_k.work_stk1[j]?) ∧ (vs_u.work_stk1[ilv]?.getD 0#32).toNat =
                        lit_k.toNat / 2 ∧ vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 =
                        BitVec.ofNat 32 (ilv + 1) ∧ (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u ⋆ R)
                        m_u) ?_ ?_
              · rintro _ ⟨nv_u, lim_u, drop_u, ⟨⟩⟩ m_u ⟨hlim_u, hdrop_u, hnvku, ilv, hilv,
                    hstep_new, vs_u, hs_u, htmpu, hwku, hwlv, htlv, hmu⟩
                subst hlim_u hdrop_u
                have htm_u := cone_len_tmk hs_u.hlen; have htmp_u := cone_len_tmp hs_u.hlen
                have htm_u_bd : (lit_k >>> (1 : Nat)).toNat < vs_u.tarjan_mark.length :=
                  htm_u ▸ by omega
                have htm_u_bd64 := cone_sw64 (lit_k >>> (1 : Nat)) ▸ htm_u_bd
                have hcnt_bd : cnt.toNat < vs_u.tmp_lits.length := by
                  have := hs_u.hcone.nv_le_cv; rw [htmp_u]; omega
                have hcnt_bd64 := cone_sw64 cnt ▸ hcnt_bd
                have hmu_u := hmu; rw [cone_arrSet_unfold] at hmu_u
                have hscan := cone_occ_scan_tmp_step hb hdense hs_k hs_u htmpu hwku hnvku
                  hstep_new hk_lt hsz_cv hcnt_le hlit_ar hilv hwlv htlv hnd_cl
                  (by rw [← hsz_eq] at *; exact hcr3_bd) hsz_eq
                sym => fsteps_nogrp; ftactic =>
                rename_i m_u' pk_tmp hpk_tmp _ hm_u'; obtain ⟨hc1, hkh1, hs_u'⟩ := hscan
                let nl := (vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 - 1#32) <<< 1 |||
                  lit_k &&& 1#32
                let vs_u' : ArrVals := { vs_u with tmp_lits := vs_u.tmp_lits.set cnt.toNat nl }
                have hpk_eq : pk_tmp = vs_u'.tmp_lits := by
                  have ht_bd : lit_k.toNat / 2 < vs_u.tarjan_mark.length := htm_u ▸ by omega
                  dsimp only [vs_u', nl, lit_k]
                  rw [hpk_tmp, List.getElem?_eq_getElem ht_bd, Option.getD_some]
                have hm_u'' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u' := by
                  rw [cone_arrSet_unfold, ← hpk_eq]; dsimp only [FullHdr.At, vs_u']
                  exact sep_cast hm_u' (by simp only [sep_assoc])
                simp only [show (1#32 : BitVec 32) = 1 from rfl] at hc1 hkh1 hs_u'
                rw [hk1] at hs_u'
                exact ⟨rfl, rfl, by rw [hc1]; omega, by rw [hc1]; omega, vs_u', hs_u', hm_u''⟩
              intro Ju _; sym =>
              fsteps_nogrp
              · ftactic => exact hDrop nv_k cnt idx true (Arg.imm true) vs_k mk rfl hsb_k hmk
              · ftactic =>
                  have ht_bd : lit_k.toNat / 2 < vs_k.tarjan_mark.length := htm_k ▸ (by omega)
                  have heq := cone_getElem_congr (cone_sw64 (lit_k >>> (1 : Nat))).symm
                    htm_bd htm_bd64
                  have hmiss : vs_k.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = 0#32 := by
                    rw [cone_tmk_get (ht_bd := ht_bd) (hlv_eq := hlv_eq) (htm_bd := htm_bd), heq]
                    assumption
                  have hnv_lt_mv : nv_k.toNat < mvC.toNat := by
                    have : ¬ aLimV.val.toNat ≤ nv_k.toNat := ‹_›; omega
                  obtain ⟨_, hnv1, hsb_p, _⟩ := cone_push_var_ok hb hsb_k hnv_lt_mv hlv_lt
                    hmiss (Nat.lt_of_lt_of_le hqi_nv hsb_k.hsav_le)
                  have hws_bd : nv_k.toNat < vs_k.work_stk1.length := hws_k ▸ by omega
                  have hws_bd64 := cone_sw64 nv_k ▸ hws_bd
                  sym => fsteps_nogrp; ftactic =>
                  rename_i _ pk_ws hpk_ws _ _ m_p pk_tm hpk_tm _ hm_p
                  let ws_p := vs_k.work_stk1.set nv_k.toNat (lit_k >>> 1)
                  let tm_p := vs_k.tarjan_mark.set (lit_k >>> 1).toNat (nv_k + 1#32)
                  let vs_p : ArrVals := { vs_k with work_stk1 := ws_p, tarjan_mark := tm_p }
                  have hm_p' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_p ⋆ R) m_p := by
                    rw [cone_arrSet_unfold]; dsimp only [FullHdr.At, vs_p, ws_p, tm_p]
                    rw [hlv_eq]; dsimp only [lit_k]
                    rw [← hpk_ws, ← hpk_tm]; exact sep_cast hm_p (by simp only [sep_assoc])
                  have hvs_p_tmk : vs_p.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = BitVec.ofNat 32
                      (nv_k.toNat + 1) := by
                    rw [← hlv_eq]; dsimp only [vs_p, tm_p]
                    rw [List.getElem?_set_self (hlv_eq ▸ ht_bd), Option.getD_some]
                    unfold dimacsBound at hdb; bv_omega
                  have hws_new : (vs_p.work_stk1[nv_k.toNat]?.getD 0#32).toNat = lit_k.toNat / 2 :=
                    by rw [← hlv_eq, List.getElem?_set_self hws_bd, Option.getD_some]
                  simp only [show (1#32 : BitVec 32) = 1 from rfl] at hnv1 hsb_p; rw [haLimW]
                  have hnv_lt1 : nv_k.toNat < (nv_k + 1).toNat := by rw [hnv1]; omega
                  exact ⟨rfl, rfl, hnv1 ▸ le_of_lt (Nat.lt_succ_self _), nv_k.toNat, hnv_lt1,
                    fun _ _ hv2 => by rw [hnv1] at hv2; omega, vs_p, hsb_p, rfl,
                    fun _ _ => List.getElem?_set_ne (by omega), hws_new, hvs_p_tmk, hm_p'⟩
              · ftactic =>
                  have ht_bd : lit_k.toNat / 2 < vs_k.tarjan_mark.length := htm_k ▸ (by omega)
                  have heq := cone_getElem_congr (cone_sw64 (lit_k >>> (1 : Nat))).symm
                    htm_bd htm_bd64
                  have hne0 : vs_k.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 ≠ 0#32 := by
                    rw [cone_tmk_get (ht_bd := ht_bd) (hlv_eq := hlv_eq) (htm_bd := htm_bd), heq]
                    assumption
                  obtain ⟨ilv, hilv, hws_ilv, htm_ilv⟩ := (hsb_k.hcone.rev (lit_k.toNat / 2)
                    (by omega)).elim (fun h => absurd h hne0) id
                  rw [haLimW]; exact ⟨rfl, rfl, le_refl _, ilv, hilv, fun _ _ _ => by omega,
                    vs_k, hsb_k, rfl, fun _ _ => rfl, hws_ilv, htm_ilv, hmk⟩
          · ftactic =>
              have hne0 : (vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32 ≠ 0#32 :=
                List.getElem?_eq_getElem hval_bd ▸ Option.getD_some ▸ ‹_›
              have h255 : vs0.values[lit_k.toNat]?.getD 0#8 = 0xFF#8 := hve_k ▸ cone_neg_lt_not_one
                hne0 hnot_pos (hve_k ▸ hdense.witness.vals_domain lit_k.toNat hl_lt_s)
              have hfal : vs0.values[(vs0.arena[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat]?.getD
                  0#8 = 0xFF#8 := by simpa only [hlit_ar] using h255
              obtain ⟨hidx1_s, hs_k'⟩ := cone_occ_scan_skip_step hs_k hk_lt
                (by unfold dimacsBound at hdb; omega) hfal
              simp only [show (1#32 : BitVec 32) = 1 from rfl] at hidx1_s hs_k'
              rw [hk1] at hs_k' hidx1_s; rw [haLimW]
              exact ⟨rfl, rfl, le_refl _, hidx1_s ▸ by omega, vs_k, hs_k', hmk⟩
  · ftactic =>
      have hge : ¬ idx.toNat < sz.toNat := by rw [← haSz]; assumption
      exact hDone nv_k cnt idx vs_k mk hs_k (Nat.le_antisymm hik_le (Nat.le_of_not_lt hge))
        hcnt_le hmk

private theorem cone_occ_clause_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp pK : Val i64}
    {mvC cr sz pol cv curTmk nvW ncW : BitVec 32} {aCr aSz aPol aCv aCurTmk aLimV : Arg Val i32}
    {limW : Bool} {aLimW : Arg Val .bool} {aNvW : Arg Val i32} {qi_l : BitVec 32}
    {vs0 vsW : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_drop k_add : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (haCr : aCr.val = cr) (haSz : aSz.val = sz) (haPol : aPol.val = pol) (haCv : aCv.val = cv)
    (haCurTmk : aCurTmk.val = curTmk) (haLimV : aLimV.val.toNat ≤ mvC.toNat)
    (haLimW : aLimW.val = limW) (haNvW : aNvW.val = nvW) (hlimW : limW = false)
    (hdense : SweepDenseInvW F0 F_cur h vs0)
    (hnd_cl : ((arenaClauseLits vs0.arena cr.toNat).map (· / 2)).Nodup)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vs0.arena cr.toNat)
    (hsz_cv : sz.toNat ≤ h.cur_vars.toNat) (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ vs0.arena.length)
    (hnc : ncW.toNat < 3 * kittenMaxVars h.scratch_cap.toNat) (hqi_nv : qi_l.toNat < nvW.toNat)
    (hbW : ConeBase F_cur mvC h vs0 vsW cv qi_l nvW.toNat ncW.toNat)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsW ⋆ R) m0)
    (hk_drop : ∀ nv' nc' lim' vs' m', nvW.toNat ≤ nv'.toNat → ConeBase F_cur mvC h vs0 vs' cv qi_l
      nv'.toNat nc'.toNat → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_drop nv' nc' lim') m')
    (hk_add : ∀ nv' nc' lim' vs' m', nvW.toNat ≤ nv'.toNat → ConeBase F_cur mvC h vs0 vs' cv qi_l
      nv'.toNat nc'.toNat → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_add nv' nc' lim') m') :
    wp Γ Q X (coneOccClauseExpr hp h.arena h.values h.flags h.tarjan_mark h.tmp_lits h.work_stk1 pK
      aCr aSz aPol aCv aCurTmk aLimV ncW aLimW aNvW k_drop k_add) m0 := by
  let ws0 := vsW.work_stk1; let scr0 := vsW.scratch_buf; unfold coneOccClauseExpr
  refine wp_join_group (ts := [i32, .bool, .bool, i32, i32]) (fun (nvE, limE, dropE, cntE, idxE,
      ()) mE => ∃ vsE, ConeSavedBase F_cur mvC h vs0 vsE cv qi_l nvW ws0 scr0 nvE.toNat ncW.toNat ∧
      (dropE = false → limE = false ∧ ConeScanBase F_cur mvC h vs0 vsE cv qi_l nvW ws0 scr0 cr
        nvE.toNat ncW.toNat cntE.toNat idxE.toNat ∧ idxE.toNat = sz.toNat ∧
        cntE.toNat ≤ idxE.toNat) ∧ (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsE ⋆ R) mE) ?_
    (fun _ _ => cone_occ_scan_wp hb hmin haCr haSz haPol haCv haCurTmk haLimV haLimW haNvW hdense
      hnd_cl hcr_ref hng hsz_eq hsz_cv hcr3_bd hqi_nv hbW hm0 (fun nvE cntE idxE limE aL vsE mE haL
        hsE hmE => by sym => fsteps_nogrp; ftactic => rw [haL]; exact ⟨vsE, hsE,
          fun h => absurd h (by decide), hmE⟩) (fun nvE cntE idxE vsE mE hsbE hik_eq hcnt_le
        hmE => by sym => fsteps_nogrp; ftactic => rw [haLimW]; exact ⟨vsE, hsbE.toSaved,
          fun _ => ⟨hlimW, hsbE, hik_eq, hcnt_le⟩, hmE⟩))
  rintro _ ⟨nvE, limE, dropE, cntE, idxE, ⟨⟩⟩ mE ⟨vsE, hsE, hndrop, hmE⟩
  have hsav_ge1 : 1 ≤ nvW.toNat := hbW.hcone.nv_ge1
  have hbdd_s := hbW.hcone.k_bdd; have htrl_s := hbW.hcone.k_trl_bdd
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact cone_rollback_loop_wp haNvW rfl hb hqi_nv hsav_ge1 hsE hbdd_s htrl_s hmE
        fun vsR mR hsbR hmR => hk_drop nvW ncW limE vsR mR (le_refl _) hsbR.toConeBase hmR
  · ftactic =>
      obtain ⟨hlim_f, hsbE, hik_eq, _⟩ := hndrop (by cases dropE <;> simp at ‹_› ⊢)
      have hcnt_le_nv := cone_cnt_le_nv hsbE.hlts hsbE.hnd
      have hmv_ub := (kittenMaxVars_bounds hmin).2.1
      have hcnt28 : cntE.toNat < 2 ^ 28 := by
        have := hsE.hcone.nv_le_mvC; have := hsE.hcone.mvC_leMax; omega
      have hcnt_tmp : cntE.toNat ≤ vsE.tmp_lits.length := by
        have := hsE.hcone.nv_le_cv; have := hb.dense.cur_vars_le
        rw [cone_len_tmp hsE.hlen]; omega
      have hnew_in : nvW.toNat < nvE.toNat → ∃ i < cntE.toNat,
          (vsE.tmp_lits[i]?.getD 0#32).toNat / 2 + 1 = nvE.toNat := fun _ => by
        obtain ⟨i, hi, heq⟩ := hsbE.hsav_vars (nvE.toNat - 1) (by omega) (by omega)
        exact ⟨i, hi, by omega⟩
      have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
          ((vsE.tmp_lits.take cntE.toNat).map (fun x => coneLift vsE.work_stk1 x.toNat))) := by
        refine cone_occ_clause_entails_filtered hdense hcr_ref hng fun l hl => ?_
        rw [cone_mem_arenaClauseLits_iff hsz_eq hcr3_bd] at hl; obtain ⟨i, hi, rfl⟩ := hl
        have hbi : cr.toNat + 3 + i < vs0.arena.length := by omega
        simpa [List.getElem?_eq_getElem hbi, Option.getD_some] using hsbE.hcov i (hik_eq ▸ hi)
      refine cone_add_clause_block_wp hAddCl hb hmin hpK rfl haNvW rfl rfl haLimV rfl hsE
        hqi_nv hsav_ge1 hbdd_s htrl_s hnew_in hnc hcnt28 hcnt_tmp hsbE.hlts hent hlim_f hmE
        fun nv' nc' lim' vs' m' _ _ hsav_le' _ _ hb' hm' =>
          hk_add nv' nc' lim' vs' m' hsav_le' hb' hm'

private theorem cone_occ_watch_body_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp pK pWEnd : Val i64}
    {mvC pol cv curTmk nv_w nc_w layerEnd lit : BitVec 32} {aPol aCv aCurTmk aLimV : Arg Val i32}
    {lim_w : Bool} {pw p1 : BitVec 64} {qi_l : BitVec 32} {vs0 vs_w : ArrVals} {R : Mem 64 → Prop}
    {mw : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_cont k_add k_brk : Val i32 → Val i32 → Val .bool → Val i64 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf) (haPol : aPol.val = pol)
    (haCv : aCv.val = cv) (haCurTmk : aCurTmk.val = curTmk) (haLimV : aLimV.val.toNat ≤ mvC.toNat)
    (hlim_f : lim_w = false) (hp1_eq : p1 = pw + 1#64) (hp_lt : pw.toNat < pWEnd.toNat)
    (hp1_nat : p1.toNat = pw.toNat + 1) (hwEnd_ws : pWEnd.toNat ≤ vs0.watch_stk.length)
    (hlen0 : ArrLensOk h sweepConeArrs vs0) (hdense : SweepDenseInvW F0 F_cur h vs0)
    (hslice : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat pw.toNat (pWEnd.toNat - pw.toNat))
    (hw0_occ : (vs0.watch_stk[pw.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32)
    (hnc_lt : nc_w.toNat < 3 * kittenMaxVars h.scratch_cap.toNat)
    (hqi_le : qi_l.toNat < layerEnd.toNat) (hnv_mono : layerEnd.toNat ≤ nv_w.toNat)
    (hb_w : ConeBase F_cur mvC h vs0 vs_w cv qi_l nv_w.toNat nc_w.toNat)
    (hmw : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw)
    (hCont : ∀ nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat → DenseWatchSliceOk F_cur
      h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk lit.toNat (pw.toNat + 2)
      (pWEnd.toNat - (pw.toNat + 2)) → pw.toNat + 2 ≤ pWEnd.toNat → ConeBase F_cur mvC h vs0 vs'
      cv qi_l nv'.toNat nc'.toNat → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_cont nv' nc' lim' (pw + 1#64 + 1#64)) m')
    (hAdd : ∀ nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat → DenseWatchSliceOk F_cur
      h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk lit.toNat (pw.toNat + 2)
      (pWEnd.toNat - (pw.toNat + 2)) → pw.toNat + 2 ≤ pWEnd.toNat → ConeBase F_cur mvC h vs0 vs'
      cv qi_l nv'.toNat nc'.toNat → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_add nv' nc' lim' (pw + 1#64 + 1#64)) m')
    (_hBrk : wp Γ Q X (k_brk nv_w nc_w lim_w p1) mw) :
    wp Γ Q X (coneOccWatchBodyExpr hp h.arena h.watch_stk h.values h.flags h.tarjan_mark h.tmp_lits
      h.work_stk1 pK pWEnd aPol aCv aCurTmk aLimV nv_w nc_w lim_w p1 k_cont k_add k_brk) mw := by
  rw [hp1_eq]; unfold coneOccWatchBodyExpr
  have hwstk_eq := hb_w.hro.2.2.2.2.1; have har_eq := hb_w.hro.2.2.2.1
  have hp_wstk : pw.toNat < vs_w.watch_stk.length := by rw [hwstk_eq]; omega
  let w0 : BitVec 32 := vs_w.watch_stk[pw.toNat]'hp_wstk
  have hw0_s : vs0.watch_stk[pw.toNat]? = some w0 := hwstk_eq ▸ List.getElem?_eq_getElem hp_wstk
  have hw0_occ' : w0 &&& 2147483648#32 = 0#32 := by rwa [← Option.getD_some (a := w0), ← hw0_s]
  obtain ⟨cr, _, hcr_s, _, hcr_lt, hcr_and⟩ :=
    denseSlice_step_occ hslice (Nat.sub_pos_of_lt hp_lt) hw0_s hw0_occ'
  have hcr_ref := hcr_and.1; have hslice2' : DenseWatchSliceOk F_cur h.cur_vars.toNat
      h.arena_len.toNat vs0.arena vs0.watch_stk lit.toNat (pw.toNat + 2)
      (pWEnd.toNat - (pw.toNat + 2)) := by have hs2 := hcr_and.2; rwa [Nat.sub_sub] at hs2
  sym => fsteps_nogrp; ftactic =>
  rw [hp1_eq] at hp1_nat; have hwcap := hb.dense.wcap_lt; have hws_len := cone_len_wstk hb_w.hlen
  have hp1_lt : (pw + 1#64).toNat < pWEnd.toNat := hp1_nat ▸ by omega
  have hp1_wstk : (pw + 1#64).toNat < vs_w.watch_stk.length := hwstk_eq ▸ by omega
  have hp1_wstk_n : pw.toNat + 1 < vs_w.watch_stk.length := hp1_nat ▸ hp1_wstk
  have hcr_at : vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n = cr := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem hp1_wstk_n, hwstk_eq, hcr_s]
  have hp2_nat : (pw + 1#64 + 1#64).toNat = pw.toNat + 2 := by unfold dimacsBound at hwcap; bv_omega
  have hwf := hdense.witness.arena.refs_wf cr.toNat hcr_ref; have har_s := cone_len_ar hb_w.hlen
  have hal_le := hb.dense.arena_len_le
  have har_cr_bd : cr.toNat < vs_w.arena.length := har_s ▸ by omega
  have har_cr2_bd : (cr.toNat + 2) < vs_w.arena.length := har_s ▸ by omega
  have har_cr_bd64 : (BitVec.setWidth 64 (vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n)).toNat <
      vs_w.arena.length := by rw [hcr_at, cone_sw64]; exact har_cr_bd
  have har_cr2_nat : (BitVec.setWidth 64 (vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n)).toNat + 2 <
      vs_w.arena.length := by rw [hcr_at, cone_sw64]; exact har_cr2_bd
  have har_cr2_bd64 : (BitVec.setWidth 64 (vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n) + 2#64).toNat <
      vs_w.arena.length := by
    have hacap := hb.dense.arena_cap_lt; unfold dimacsBound at hacap
    rw [hcr_at, BitVec.toNat_add, cone_sw64, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]; exact har_cr2_bd
  rw [cone_arrSet_unfold] at hmw; let sz : BitVec 32 := vs_w.arena[cr.toNat + 2]'har_cr2_bd
  have hsz_core : sz.toNat = arenaClauseSize vs0.arena cr.toNat := by
    have hbd2 : cr.toNat + 2 < vs0.arena.length := har_eq ▸ har_cr2_bd
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem hbd2, Option.getD_some]
    have hget : vs0.arena[cr.toNat + 2]? = some sz := har_eq ▸ List.getElem?_eq_getElem har_cr2_bd
    rw [List.getElem?_eq_getElem hbd2] at hget
    exact congrArg BitVec.toNat (Option.some.inj hget).symm
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hCont nv_w nc_w lim_w vs_w mw hnv_mono hslice2' (by omega) hb_w
        (by rw [cone_arrSet_unfold]; exact hmw)
  · ftactic =>
      exact hCont nv_w nc_w lim_w vs_w mw hnv_mono hslice2' (by omega) hb_w
        (by rw [cone_arrSet_unfold]; exact hmw)
  · ftactic =>
      have hgr0' : vs0.arena[cr.toNat]'(har_eq ▸ har_cr_bd) &&&
          (0x00080000#32 ||| 0x00400000#32) = 0#32 := by
        have hcr_n64 : (vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n).toNat < vs_w.arena.length :=
          hcr_at.symm ▸ har_cr_bd
        have hc0 : vs_w.arena[(vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n).toNat]'hcr_n64 &&&
            (BitVec.ofNat 32 524288 ||| BitVec.ofNat 32 4194304) = BitVec.ofNat 32 0 := ‹_›
        rw [cone_getElem_congr (by rw [hcr_at]) hcr_n64 har_cr_bd] at hc0
        simpa only [har_eq] using hc0
      obtain ⟨hng, hcr3_bd, hsz_cv, _⟩ :=
        cone_occ_hdr_ok (har_eq ▸ har_cr_bd) hb hlen0 hdense hcr_ref hsz_core hgr0'
      refine cone_occ_clause_wp hAddCl hb hmin hpK (by rw [hcr_at]; rfl)
        (by simp only [sz, hcr_at]; rfl) haPol haCv haCurTmk haLimV rfl rfl hlim_f hdense
        (hdense.arena_nodup cr.toNat hcr_ref hng) hcr_ref hng hsz_core hsz_cv hcr3_bd hnc_lt
        (Nat.lt_of_lt_of_le hqi_le hnv_mono) hb_w (by rw [cone_arrSet_unfold]; exact hmw)
        (fun nv' nc' lim' vs' m' hnv'_le hb' hm' => hCont nv' nc' lim' vs' m'
          (Nat.le_trans hnv_mono hnv'_le) hslice2' (by omega) hb' hm')
        (fun nv' nc' lim' vs' m' hnv'_le hb' hm' => hAdd nv' nc' lim' vs' m'
          (Nat.le_trans hnv_mono hnv'_le) hslice2' (by omega) hb' hm')

private theorem cone_k_elem_ptr (L : KittenLayout) (hL : L.Valid) (pScr : BitVec 64) (j : Nat)
    (_hj : j ≤ 32) :
    L.kPtr pScr + BitVec.ofNat 64 (4 * j) = pScr + BitVec.ofNat 64 (4 * (L.k6Base + j)) := by
  have := kittenLayout_mv32_toNat hL; have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *; grind

private theorem cone_scr_hdr_idx (L : KittenLayout) (hL : L.Valid) (j : Nat) (_hj : j ≤ 32) :
    (1280#32 + L.mv32 <<< 1).toNat + j = L.k6Base + j := by
  have := kittenLayout_mv32_toNat hL; have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.k6Base KittenLayout.scrLen KittenLayout.k6Fixed dimacsBound at *; grind

private theorem cone_qnext_elem_ptr {L : KittenLayout} {E : KittenSub} (hL : L.Valid)
    (_hE_cap : E.cap = L) (heff : E.effV ≤ L.maxV) (pScr : BitVec 64) {kmv nv : BitVec 32}
    (hkmv : kmv.toNat = E.effV) (hnv1 : 1 ≤ nv.toNat) (hnv_eff : nv.toNat ≤ E.effV) :
    L.kPtr pScr + BitVec.setWidth 64 (32#32 + 3#32 * kmv) * 4#64 + BitVec.setWidth 64 (nv - 1#32)
      * 4#64 = pScr + BitVec.ofNat 64 (4 * (L.k6Base + E.oQNext + (nv.toNat - 1))) := by
  have := kittenLayout_mv32_toNat hL; have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr KittenSub.oQNext dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *; grind

private theorem cone_trl_end_le_nv {F_cur : List (List Nat)} {mvC : BitVec 32} {h : FullHdr}
    {vs : ArrVals} {nv nc : Nat} (hc : ConeInv F_cur mvC h vs nv nc) :
    (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs.scratch_buf).trl_end.toNat
      ≤ nv := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat; let ks := kittenStateOfScratch L vs.scratch_buf
  have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
    rw [hc.k_inv.shapes.trl_len]
    exact Nat.le_trans hc.k_inv.assign.trl_end_le hc.k_inv.clauses.nv_le
  have hlt : ∀ v ∈ (kittenTrailLits ks).map (· / 2), v < nv := fun v hv => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv; exact Nat.div_lt_of_lt_mul (hc.k_trl_bdd l hl)
  have hle := cone_nodup_subset_length hc.k_inv.assign.trl_nodup hlt
  dsimp only [ks] at htrl_len; simp only [kittenTrailLits, List.length_map, List.length_take] at hle
  rw [Nat.min_eq_left htrl_len] at hle; exact hle

private theorem cone_arrSet_reassemble (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (R : Mem 64 → Prop) {m : Mem 64}
    (hm : (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.glue_used vs.glue_used ⋆ (array (t := i32)
      h.scratch_buf vs.scratch_buf ⋆ (array (t := i8) h.values vs.values ⋆ (array (t := i32)
      h.flags vs.flags ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ (array (t := i32) h.watch_vec
      vs.watch_vec ⋆ (array (t := i32) h.arena vs.arena ⋆ (array (t := i32) h.watch_stk
      vs.watch_stk ⋆ (array (t := i32) h.work_stk1 vs.work_stk1 ⋆ (array (t := i32) h.tarjan_mark
      vs.tarjan_mark ⋆ R))))))))))) m) : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m := by
  rw [cone_arrSet_unfold]; unfold FullHdr.At; exact sep_cast hm (by ac_rfl)

private theorem cone_init_frame_split (h : FullHdr) (hp : BitVec 64) (vs0 : ArrVals)
    (R : Mem 64 → Prop) : (Eq (h.toBytes.At hp) ⋆ (array (t := i8) h.values vs0.values ⋆ array
      (t := i32) h.flags vs0.flags ⋆ array (t := i32) h.tmp_lits vs0.tmp_lits ⋆ array (t := i32)
      h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_stk
      vs0.watch_stk ⋆ array (t := i32) h.work_stk1 vs0.work_stk1 ⋆ array (t := i32) h.tarjan_mark
      vs0.tarjan_mark ⋆ array (t := i32) h.glue_used vs0.glue_used ⋆ array (t := i32) h.scratch_buf
      vs0.scratch_buf) ⋆ R) = (Eq (h.At hp) ⋆ array (t := i32) h.glue_used vs0.glue_used ⋆ array
      (t := i32) h.scratch_buf vs0.scratch_buf ⋆ (array (t := i8) h.values vs0.values ⋆ array
      (t := i32) h.flags vs0.flags ⋆ array (t := i32) h.tmp_lits vs0.tmp_lits ⋆ array (t := i32)
      h.watch_vec vs0.watch_vec ⋆ array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_stk
      vs0.watch_stk ⋆ array (t := i32) h.work_stk1 vs0.work_stk1 ⋆ array (t := i32) h.tarjan_mark
      vs0.tarjan_mark ⋆ R)) := by unfold FullHdr.At; ac_rfl

private theorem cone_vlim_ge (comp : BitVec 32) (h : comp.toNat ≤ 5) :
    256 ≤ ((256#32 : BitVec 32) <<< (comp.toNat % 32)).toNat := by
  have hm : comp.toNat % 32 ≤ 5 := by omega
  rcases (by omega : comp.toNat % 32 = 0 ∨ comp.toNat % 32 = 1 ∨ comp.toNat % 32 = 2 ∨
    comp.toNat % 32 = 3 ∨ comp.toNat % 32 = 4 ∨ comp.toNat % 32 = 5) with
    h | h | h | h | h | h <;> (rw [h]; decide)

private theorem cone_init_post_beta {Γ : Env} {Q : Post [i64]} {X : XPost} {e : Expr Val Cont [i64]}
    {m : Mem 64} (h : wp Γ Q X e m) : wp Γ Q X ((fun _ : Tup Val [] => e) ()) m := h

private theorem cone_kitten_max_vars_use {k : Tup Val [i64] → Expr Val Cont [i64]} {Γ : Env}
    {Q : Post [i64]} {X : XPost} {cap : BitVec 64} {m : Mem 64}
    (h : wp Γ Q X (k (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ())) m) :
    kittenMaxVarsSpec (cap, ()) m (fun r m' => wp Γ Q X (k r) m') X := h

private def coneExitTailExpr (pK : Val i64) (nv : Val i32) (Jf : Cont []) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (Arg.var nv, Arg.imm 0, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
   (eLd32 pK (Arg.imm 21) fun ld =>
    Expr.let_ (Op.mk (.mul i32) (Arg.imm 3, Arg.var ld, ())) fun p =>
    Expr.let_ (Op.mk (.add i32) (Arg.imm 32, Arg.var p.fst, ())) fun p =>
    ePtr32 pK (Arg.var p.fst) fun qn =>
    ePtr32 pK (Arg.imm 8) fun p3 =>
    Expr.let_ (Op.mk (.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p4 =>
    Expr.store (Arg.var p4.fst) (Arg.var p3)
     (ePtr32 pK (Arg.imm 9) fun p7 =>
      Expr.let_ (Op.mk (.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p8 =>
      Expr.store (Arg.var p8.fst) (Arg.var p7)
       (ePtr32 pK (Arg.imm 10) fun p11 =>
        Expr.store (Arg.var nv) (Arg.var p11)
         (Expr.let_ (Op.mk (.sub i32) (Arg.var nv, Arg.imm 1, ())) fun p12 =>
          ePtr32 qn (Arg.var p12.fst) fun p15 =>
          Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p15) (Expr.jump Jf ())))))
   (Expr.jump Jf ())

private theorem cone_exit_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {L : KittenLayout}
    {E : KittenSub} (hL : L.Valid) (hE_cap : E.cap = L) (hE_le : E.effV ≤ L.maxV)
    {pScr pK : Val i64} {nv kmv : BitVec 32} {scr0e : List (BitVec 32)} {R_f : Mem 64 → Prop}
    {m : Mem 64} {Jf : Cont []} (hpK : pK = L.kPtr pScr) (hsl : scr0e.length = L.scrLen)
    (hkmv_eq : scr0e[L.k6Base + 21]?.getD 0#32 = kmv) (hkmv_nat : kmv.toNat = E.effV)
    (hnv_pos : 0 < nv.toNat) (hnv_eff : nv.toNat ≤ E.effV)
    (hm : (array (t := i32) pScr scr0e ⋆ R_f) m)
    (hJf : ∀ m', (array (t := i32) pScr ((((scr0e.set (L.k6Base + 8) (nv - 1#32)).set
        (L.k6Base + 9) (nv - 1#32)).set (L.k6Base + 10) nv).set
        (L.k6Base + E.oQNext + (nv.toNat - 1)) 0xFFFFFFFF#32) ⋆ R_f) m' → Jf () m') :
    wp Γ Q X (coneExitTailExpr pK nv Jf) m := by
  unfold coneExitTailExpr
  have hbd : ∀ j ≤ 21, L.k6Base + j < scr0e.length := fun j hj => by
    rw [hsl]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  have h21_bd := hbd 21 (by decide)
  have hk := fun j hj => hpK ▸ cone_k_elem_ptr L hL pScr j hj
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 21 * 4 : BitVec 64) = 84#64 from rfl, hk 21 (by decide)]
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 8 * 4 : BitVec 64) = 32#64 from rfl, hk 8 (by decide)]
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 9 * 4 : BitVec 64) = 36#64 from rfl, hk 9 (by decide)]
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 10 * 4 : BitVec 64) = 40#64 from rfl, hk 10 (by decide)]
  sym => fsteps_nogrp; ftactic =>
  rename_i _ pk8 hpk8 hlen8 _ _ pk9 hpk9 hlen9 _ _ pk10 hpk10 hlen10 _
  have h21_eq' : scr0e[L.k6Base + 21]'h21_bd = kmv := by
    rwa [List.getElem?_eq_getElem h21_bd, Option.getD_some] at hkmv_eq
  have hqn_ptr := cone_qnext_elem_ptr hL hE_cap hE_le pScr hkmv_nat hnv_pos hnv_eff
  have hqn_bd : L.k6Base + E.oQNext + (nv.toNat - 1) < pk10.length := by
    rw [hlen10, hlen9, hlen8, hsl]; have := hL.2.1; have := hE_le
    unfold KittenSub.oQNext KittenLayout.scrLen KittenLayout.k6Fixed; omega
  dsimp only; rw [h21_eq', hpK, show L.kPtr pScr + BitVec.setWidth 64 (32 + 3 * kmv) * 4 +
    BitVec.setWidth 64 (nv - 1) * 4 = pScr + BitVec.ofNat 64
    (4 * (L.k6Base + E.oQNext + (nv.toNat - 1))) from hqn_ptr]
  clear hpK hk hL hE_cap hE_le hkmv_nat hnv_eff hsl hkmv_eq h21_eq' hqn_ptr
  sym => fsteps_nogrp; ftactic =>
  rename_i _ pk_q hpk_q _ hm_f; rw [hpk_q, hpk10, hpk9, hpk8] at hm_f; exact hm_f

private def coneWatchLoopExpr (pH pVals pFl pTmk pTmp pWs pWstk pAr pK pWEnd : Val i64)
    (aPol aLit aCv aCurTmk aTmk0 aLimV aLayerStart : Arg Val i32) (mcC nv0 nc0 : Val i32)
    (lim0 : Val .bool) (pOff : Val i64)
    (k_exit : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun pw : Tup Val [i32, i32, .bool, i64] =>
    k_exit pw.fst pw.snd.fst pw.snd.snd.fst) Blocks.nil) fun Jwe =>
  Expr.group (fun Jw => Blocks.cons (fun pw : Tup Val [i32, i32, .bool, i64] =>
    Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var pw.snd.snd.snd.fst, Arg.var pWEnd, ()))
      fun p30 =>
    Expr.jnz (Arg.var p30.fst)
     (Expr.jnz (Arg.var pw.snd.snd.fst)
       (eJ4 Jwe.fst pw.fst pw.snd.fst (Arg.var pw.snd.snd.fst) pw.snd.snd.snd.fst)
       (eIf32 .ult (Arg.var pw.snd.fst) (Arg.var mcC)
         (Expr.let_ (Op.mk (.mul i64) (Arg.var pw.snd.snd.snd.fst, Arg.imm 4, ())) fun p32 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pWstk, Arg.var p32.fst, ())) fun p33 =>
          Expr.load i32 (Arg.var p33.fst) fun w0 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pw.snd.snd.snd.fst, Arg.imm 1, ())) fun p1 =>
          Expr.group (fun _ => Blocks.cons (fun pn : Tup Val [i32, i32, .bool, i64] =>
            eJ4 Jw.fst pn.fst pn.snd.fst (Arg.var pn.snd.snd.fst) pn.snd.snd.snd.fst) Blocks.nil)
            fun Jc =>
          Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 2147483648, ())) fun p35 =>
          eIf32 .ne (Arg.var p35.fst) (Arg.imm 0)
           (coneBinWatchBodyExpr pH pVals pFl pTmk pTmp pWs pK w0 p1.fst
              aPol aLit aCv aCurTmk aLimV aLayerStart pw.fst pw.snd.fst pw.snd.snd.fst
              (fun nv' nc' lim' => eJ4 Jw.fst nv' nc' (Arg.var lim') p1.fst)
              (fun nv' nc' lim' => eJ4 Jc.fst nv' nc' (Arg.var lim') p1.fst)
              (fun nv' nc' => eJ4 Jwe.fst nv' nc' (Arg.imm true) p1.fst))
           (coneOccWatchBodyExpr pH pAr pWstk pVals pFl pTmk pTmp pWs pK pWEnd
              aPol aCv aTmk0 aLimV pw.fst pw.snd.fst pw.snd.snd.fst p1.fst
              (fun nv' nc' lim' p' => eJ4 Jw.fst nv' nc' (Arg.var lim') p')
              (fun nv' nc' lim' p' => eJ4 Jc.fst nv' nc' (Arg.var lim') p')
              (fun nv' nc' lim' p' => eJ4 Jwe.fst nv' nc' (Arg.var lim') p')))
         (eJ4 Jwe.fst pw.fst pw.snd.fst (Arg.var pw.snd.snd.fst) pw.snd.snd.snd.fst)))
     (eJ4 Jwe.fst pw.fst pw.snd.fst (Arg.var pw.snd.snd.fst) pw.snd.snd.snd.fst))
    Blocks.nil) fun Jw =>
  eJ4 Jw.fst nv0 nc0 (Arg.var lim0) pOff

private theorem cone_watch_loop_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp pK pWEnd : BitVec 64}
    {mvC mcC cv qi_l curTmk tmk0 layerEnd pol lit nv0 nc0 : BitVec 32}
    {aPol aLit aCv aCurTmk aTmk0 aLimV aLayerStart : Arg Val i32} {lim0 : Bool}
    {pOff : BitVec 64} {vs0 vs_p : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k_exit : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs0) (hlen0 : ArrLensOk h sweepConeArrs vs0)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (haPol : aPol.val = pol) (haLit : aLit.val = lit) (haCv : aCv.val = cv)
    (haCurTmk : aCurTmk.val = curTmk) (haTmk0 : aTmk0.val = tmk0)
    (haLimV : aLimV.val.toNat ≤ mvC.toNat) (hpol : pol = 0#32 ∨ pol = 1#32)
    (hlit_def : lit = (cv <<< (1 : Nat)) ||| pol) (hqi_le : qi_l.toNat < layerEnd.toNat)
    (hle_nv0 : layerEnd.toNat ≤ nv0.toNat) (hcurTmk : curTmk = vs_p.tarjan_mark[cv.toNat]?.getD
      0#32 - 1#32) (hsb0 : ConeBase F_cur mvC h vs0 vs_p cv qi_l nv0.toNat nc0.toNat)
    (hpOff_le : pOff.toNat ≤ pWEnd.toNat) (hwEnd_ws : pWEnd.toNat ≤ vs0.watch_stk.length)
    (hslice0 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat pOff.toNat (pWEnd.toNat - pOff.toNat)) (hm : (Eq (h.At hp) ⋆ ArrSet h
      sweepConeArrs vs_p ⋆ R) m) (hmcC_le : mcC.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat)
    (hExit : ∀ nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat → ConeBase F_cur mvC h vs0 vs' cv
      qi_l nv'.toNat nc'.toNat → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_exit nv' nc' lim') m') :
    wp Γ Q X (coneWatchLoopExpr hp h.values h.flags h.tarjan_mark h.tmp_lits h.work_stk1
      h.watch_stk h.arena pK pWEnd aPol aLit aCv aCurTmk aTmk0 aLimV aLayerStart mcC nv0 nc0 lim0
      pOff k_exit) m := by
  unfold coneWatchLoopExpr; refine wp_join_group (ts := [i32, i32, .bool, i64])
    (fun (nv', nc', lim', _, ()) m' => layerEnd.toNat ≤ nv'.toNat ∧ ∃ vs', ConeBase F_cur mvC h
      vs0 vs' cv qi_l nv'.toNat nc'.toNat ∧ (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m')
    (fun _ ⟨nv', nc', lim', _, ⟨⟩⟩ m' ⟨hle, vs', hsb', hm'⟩ => hExit nv' nc' lim' vs' m' hle hsb'
      hm') ?_
  intro Jwe hJwe; let JwSt := BitVec 32 × BitVec 32 × Bool × BitVec 64
  let JwInv : JwSt → Mem 64 → Prop := fun st mw =>
    st.2.2.2.toNat ≤ pWEnd.toNat ∧ layerEnd.toNat ≤ st.1.toNat ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat st.2.2.2.toNat (pWEnd.toNat - st.2.2.2.toNat) ∧
    ∃ vs_w, ConeBase F_cur mvC h vs0 vs_w cv qi_l st.1.toNat st.2.1.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw
  refine wp_while_state (fun s : JwSt => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun st => pWEnd.toNat - st.2.2.2.toNat) JwInv ?_ ?_
  · exact fun Jw hJw => hJw (nv0, nc0, lim0, pOff) m
      ⟨hpOff_le, hle_nv0, hslice0, vs_p, hsb0, hm⟩
  rintro Jw ⟨nv_w, nc_w, lim_w, pw⟩ mw ⟨hpw_le, hle_nv_w, hslice_w, vs_w, hcb_w, hmw⟩ ih_w
  dsimp only; sym =>
  fsteps_nogrp
  · ftactic => exact ⟨hle_nv_w, vs_w, hcb_w, hmw⟩
  · ftactic =>
      have hpw_lt : pw.toNat < pWEnd.toNat := ‹_›; have hlim_f : lim_w = false := ‹_›
      have hnc_lt : nc_w.toNat < mcC.toNat := ‹_›
      have hwstk_eq : vs_w.watch_stk = vs0.watch_stk := hcb_w.hro.2.2.2.2.1
      have hpw_ws : pw.toNat < vs_w.watch_stk.length := by rw [hwstk_eq]; omega
      have hmw_sep := hmw; rw [cone_arrSet_unfold] at hmw_sep; have hpw_bd64 := hpw_ws
      sym => fsteps_nogrp; ftactic =>
      have hwcap := hb.dense.wcap_lt; have hws_l := cone_len_wstk hlen0
      unfold dimacsBound at hwcap
      let p1 := pw + 1#64; have hp1_nat : p1.toNat = pw.toNat + 1 := by dsimp only [p1]; bv_omega
      have hdec1 : pWEnd.toNat - p1.toNat < pWEnd.toNat - pw.toNat := by omega
      have hp2 : (pw + 1#64 + 1#64).toNat = pw.toNat + 2 := by bv_omega
      refine wp_join_group (ts := [i32, i32, .bool, i64]) (fun (nv', nc', lim', p', ()) m' =>
        pw.toNat < p'.toNat ∧ JwInv (nv', nc', lim', p') m') (fun _ ⟨nv', nc', lim', p', ⟨⟩⟩ m'
          ⟨_, hinv'⟩ =>
            ih_w (nv', nc', lim', p') m' (by have := hinv'.1; dsimp only; omega) hinv') ?_
      intro Jc hJc; have hnc_ub : nc_w.toNat < 3 * kittenMaxVars h.scratch_cap.toNat := by omega
      have hcurTmk_w : curTmk = vs_w.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
        rw [hcb_w.htmk, ← hsb0.htmk, ← hcurTmk]
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hw0_s : vs0.watch_stk[pw.toNat]? = some (vs_w.watch_stk[pw.toNat]'hpw_ws) :=
            hwstk_eq ▸ List.getElem?_eq_getElem hpw_ws
          have hw0_bin : (vs_w.watch_stk[pw.toNat]'hpw_ws &&& 0x80000000#32) ≠ 0#32 := ‹_›
          refine cone_bin_watch_body_wp hAddCl hb hmin rfl rfl rfl rfl rfl rfl
            hpK haPol haLit haCv haCurTmk haLimV hlim_f rfl hpw_lt hp1_nat hwEnd_ws hlen0
            hdense hslice_w hw0_s hw0_bin hlit_def hpol hnc_ub hqi_le hle_nv_w hcurTmk_w hcb_w hmw
            (fun {vs1 nv1 nc1 lim1 m1} hle1 _ _ hsl1 hp1_le hcb1 hm1 => ih_w (nv1, nc1, lim1, p1)
              m1 hdec1 ⟨by dsimp only; rw [hp1_nat]; exact hp1_le, hle1,
                by dsimp only; rw [hp1_nat]; exact hsl1, vs1, hcb1, hm1⟩)
            (fun {vs1 nv1 nc1 lim1 m1} hle1 _ _ hsl1 hp1_le hcb1 hm1 => hJc (nv1, nc1, lim1, p1,
              ()) m1 ⟨by omega, by dsimp only; rw [hp1_nat]; exact hp1_le, hle1,
                by dsimp only; rw [hp1_nat]; exact hsl1, vs1, hcb1, hm1⟩)
            (hJwe (nv_w, nc_w, true, p1, ()) mw ⟨hle_nv_w, vs_w, hcb_w, hmw⟩)
      · ftactic =>
          have hw0_occ : (vs0.watch_stk[pw.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
            rw [← hwstk_eq, List.getElem?_eq_getElem hpw_ws, Option.getD_some]; assumption
          refine cone_occ_watch_body_wp hAddCl hb hmin hpK haPol haCv haTmk0 haLimV hlim_f rfl
            hpw_lt hp1_nat hwEnd_ws hlen0 hdense hslice_w hw0_occ hnc_ub hqi_le hle_nv_w hcb_w hmw
            (fun nv' nc' lim' vs' m' hle' hsl2 hp2_le hcb' hm' => ih_w (nv', nc', lim', pw + 1#64 +
              1#64) m' (by dsimp only; rw [hp2]; omega)
              ⟨by rw [hp2]; exact hp2_le, hle', by rw [hp2]; exact hsl2, vs', hcb', hm'⟩)
            (fun nv' nc' lim' vs' m' hle' hsl2 hp2_le hcb' hm' => hJc (nv', nc', lim', pw + 1#64 +
              1#64, ()) m' ⟨by rw [hp2]; omega, by rw [hp2]; exact hp2_le, hle',
              by rw [hp2]; exact hsl2, vs', hcb', hm'⟩)
            (hJwe (nv_w, nc_w, lim_w, p1, ()) mw ⟨hle_nv_w, vs_w, hcb_w, hmw⟩)
  all_goals ftactic => exact ⟨hle_nv_w, vs_w, hcb_w, hmw⟩

private def coneLayerLoopExpr (pH pVals pFl pTmk pTmp pWs pWvec pWstk pAr pK : Val i64)
    (aLimV aLayerStart : Arg Val i32) (mcC layerEnd nv0 nc0 qi0 : Val i32) (lim0 : Val .bool)
    (k_done : Val i32 → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun Jll => Blocks.cons (fun pl : Tup Val [i32, i32, i32, .bool] =>
    eIf32 .ult (Arg.var pl.snd.snd.fst) (Arg.var layerEnd)
     (Expr.jnz (Arg.var pl.snd.snd.snd.fst)
       (k_done pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst)
       (eIf32 .ult (Arg.var pl.snd.fst) (Arg.var mcC)
         (eLd32 pWs (Arg.var pl.snd.snd.fst) fun cv =>
          eLd32 pTmk (Arg.var cv) fun tmk0 =>
          Expr.let_ (Op.mk (.sub i32) (Arg.var tmk0, Arg.imm 1, ())) fun curTmk =>
          Expr.let_ (Op.mk (.add i32) (Arg.var pl.snd.snd.fst, Arg.imm 1, ())) fun qi1 =>
          Expr.group (fun Jpol => Blocks.cons (fun pp : Tup Val [i32, i32, .bool, i32] =>
            eIf32 .ult (Arg.var pp.snd.snd.snd.fst) (Arg.imm 2)
             (Expr.jnz (Arg.var pp.snd.snd.fst)
               (Expr.jump Jll.fst (Arg.var pp.fst, Arg.var pp.snd.fst, Arg.var qi1.fst,
                 Arg.var pp.snd.snd.fst, ()))
               (eIf32 .ult (Arg.var pp.snd.fst) (Arg.var mcC)
                 (Expr.let_ (Op.mk (.shl i32) (Arg.var cv, Arg.imm 1, ())) fun p13 =>
                  Expr.let_ (Op.mk (.or i32) (Arg.var p13.fst, Arg.var pp.snd.snd.snd.fst, ()))
                    fun lit =>
                  eWvec0 pWvec lit.fst fun wOff => eWvec1 pWvec lit.fst fun wSz =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var wOff, Arg.var wSz, ())) fun wEnd =>
                  coneWatchLoopExpr pH pVals pFl pTmk pTmp pWs pWstk pAr pK wEnd.fst
                    (Arg.var pp.snd.snd.snd.fst) (Arg.var lit.fst) (Arg.var cv)
                    (Arg.var curTmk.fst) (Arg.var tmk0) aLimV aLayerStart mcC pp.fst pp.snd.fst
                    pp.snd.snd.fst wOff (fun nv' nc' lim' =>
                      Expr.let_ (Op.mk (.add i32) (Arg.var pp.snd.snd.snd.fst, Arg.imm 1, ()))
                        fun pol1 => Expr.jump Jpol.fst (Arg.var nv', Arg.var nc', Arg.var lim',
                          Arg.var pol1.fst, ())))
                 (Expr.jump Jll.fst (Arg.var pp.fst, Arg.var pp.snd.fst, Arg.var qi1.fst,
                   Arg.var pp.snd.snd.fst, ()))))
             (Expr.jump Jll.fst (Arg.var pp.fst, Arg.var pp.snd.fst, Arg.var qi1.fst,
               Arg.var pp.snd.snd.fst, ()))) Blocks.nil) fun Jpol =>
          Expr.jump Jpol.fst (Arg.var pl.fst, Arg.var pl.snd.fst, Arg.var pl.snd.snd.snd.fst,
            Arg.imm 0, ()))
         (k_done pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst)))
     (k_done pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst)) Blocks.nil) fun Jll =>
  Expr.jump Jll.fst (Arg.var nv0, Arg.var nc0, Arg.var qi0, Arg.var lim0, ())

private theorem cone_wvec_get64 {vs_p vs0 : ArrVals} {ws : List (BitVec 32)}
    {qi k : Nat} {cv pol lit : BitVec 32} (hk : k < ws.length) (hsw : k = qi)
    (hcv : cv = ws[k]'hk) (hlit : lit = (cv <<< (1 : Nat)) ||| pol)
    (hro : vs_p.watch_vec = vs0.watch_vec) (d : Nat)
    (hbd : 2 * ((ws[qi]'(hsw ▸ hk) <<< (1 : Nat) ||| pol).toNat) + d < vs_p.watch_vec.length) :
    BitVec.setWidth 64 (vs_p.watch_vec[2 * ((ws[qi]'(hsw ▸ hk) <<< 1 ||| pol).toNat) + d]'hbd) =
      BitVec.setWidth 64 (vs0.watch_vec[2 * lit.toNat + d]?.getD 0#32) := by
  have hfold : (ws[qi]'(hsw ▸ hk) <<< (1 : Nat) ||| pol) = lit := by subst hsw hcv; exact hlit.symm
  rw [← Option.getD_some (b := 0#32) (a := vs_p.watch_vec[2 * _ + d]'hbd),
    ← List.getElem?_eq_getElem hbd, hfold, hro]

private theorem cone_layer_loop_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp pK : BitVec 64}
    {mvC mcC layerStart nv0 nc0 : BitVec 32} {aLimV aLayerStart : Arg Val i32} {lim0 : Bool}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i32 → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs0) (hlen0 : ArrLensOk h sweepConeArrs vs0)
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (haLimV : aLimV.val.toNat ≤ mvC.toNat) (hmcC_le : mcC.toNat ≤ 3 * kittenMaxVars
      h.scratch_cap.toNat) (hqi_nv : layerStart.toNat ≤ nv0.toNat) (hlen : ArrLensOk h
      sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hgu : ConeGuOk h vs0 nv0.toNat vs) (hcone : ConeInv F_cur mvC h vs nv0.toNat nc0.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m) (hDone : ∀ nv' nc' qi' lim' vs' m',
      qi'.toNat ≤ nv'.toNat → ArrLensOk h sweepConeArrs vs' → ConeRoEq vs0 vs' → ConeGuOk h vs0
      nv'.toNat vs' → ConeInv F_cur mvC h vs' nv'.toNat nc'.toNat → (Eq (h.At hp) ⋆ ArrSet h
      sweepConeArrs vs' ⋆ R) m' → wp Γ Q X (k_done nv' nc' qi' lim') m') :
    wp Γ Q X (coneLayerLoopExpr hp h.values h.flags h.tarjan_mark h.tmp_lits h.work_stk1 h.watch_vec
      h.watch_stk h.arena pK aLimV aLayerStart mcC nv0 nv0 nc0 layerStart lim0 k_done) m := by
  unfold coneLayerLoopExpr; let layerEnd := nv0; let JllSt := BitVec 32 × BitVec 32 × BitVec 32 ×
    Bool; let JllInv : JllSt → Mem 64 → Prop := fun st ml => st.2.2.1.toNat ≤ layerEnd.toNat ∧
    layerEnd.toNat ≤ st.1.toNat ∧ ∃ vs_l : ArrVals, ArrLensOk h sweepConeArrs vs_l ∧ ConeRoEq vs0
      vs_l ∧ ConeGuOk h vs0 st.1.toNat vs_l ∧ ConeInv F_cur mvC h vs_l st.1.toNat st.2.1.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_l ⋆ R) ml
  refine wp_while_state (fun s : JllSt => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun st =>
    layerEnd.toNat - st.2.2.1.toNat) JllInv ?_ ?_
  · exact fun Jll hJll => hJll (nv0, nc0, layerStart, lim0) m
      ⟨hqi_nv, Nat.le_refl _, vs, hlen, hro, hgu, hcone, hm⟩
  rintro Jll ⟨nv_l, nc_l, qi_l, lim_l⟩ ml ⟨hqi_l_le, hle_nv_l, vs_l, hlen_l, hro_l, hgu_l, hcone_l,
    hml⟩ ih_l; dsimp only; have hml_sep := hml; rw [cone_arrSet_unfold] at hml_sep
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hDone nv_l nc_l qi_l lim_l vs_l ml
        (Nat.le_trans hqi_l_le hle_nv_l) hlen_l hro_l hgu_l hcone_l hml
  · ftactic =>
      have hqi_lt_l : qi_l.toNat < layerEnd.toNat := ‹_›; have hqi_sw := cone_sw64 qi_l
      have hqi_ws_bd : (BitVec.setWidth 64 qi_l).toNat < vs_l.work_stk1.length := by
        rw [cone_len_ws1 hlen_l, hqi_sw]; have := hcone_l.nv_le_cv
        have := hb.dense.cur_vars_le; omega
      have hfwd := hcone_l.fwd qi_l.toNat (Nat.lt_of_lt_of_le hqi_lt_l hle_nv_l)
      let cv := vs_l.work_stk1[(BitVec.setWidth 64 qi_l).toNat]'hqi_ws_bd
      have hcv_def : cv = vs_l.work_stk1[qi_l.toNat]?.getD 0#32 := by
        dsimp only [cv]; rw [List.getElem?_eq_getElem (hqi_sw ▸ hqi_ws_bd), Option.getD_some]
        exact cone_getElem_congr hqi_sw _ _
      have hcv_tmk : vs_l.tarjan_mark[cv.toNat]?.getD 0#32 = BitVec.ofNat 32 (qi_l.toNat + 1) :=
        hcv_def ▸ hfwd.2
      have hcv_tm_bd : (BitVec.setWidth 64 cv).toNat < vs_l.tarjan_mark.length := by
        rw [cone_len_tmk hlen_l, cone_sw64, hcv_def]; have := hfwd.1
        have := hb.dense.cur_vars_le; omega
      have hqi_l1_le : (qi_l + 1#32).toNat ≤ layerEnd.toNat := by bv_omega
      have hqi_dec : layerEnd.toNat - (qi_l + 1#32).toNat < layerEnd.toNat - qi_l.toNat := by
        bv_omega
      have hcb_l : ConeBase F_cur mvC h vs0 vs_l cv qi_l nv_l.toNat nc_l.toNat :=
        ⟨hlen_l, hro_l, hgu_l, hcone_l, hcv_tmk, by rw [hcv_def]⟩
      sym => fsteps_nogrp; ftactic =>
      rename_i curTmk_r hct_eq; let JpolSt := BitVec 32 × BitVec 32 × Bool × BitVec 32
      let JpolInv : JpolSt → Mem 64 → Prop := fun st mp => st.2.2.2.toNat ≤ 2 ∧
        layerEnd.toNat ≤ st.1.toNat ∧ ∃ vs_p : ArrVals, ConeBase F_cur mvC h vs0 vs_p cv qi_l
          st.1.toNat st.2.1.toNat ∧ (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_p ⋆ R) mp
      refine wp_while_state (fun s : JpolSt => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun st =>
        2 - st.2.2.2.toNat) JpolInv ?_ ?_
      · exact fun Jpol hJpol => hJpol (nv_l, nc_l, lim_l, 0#32) ml
          ⟨by dsimp only; decide, hle_nv_l, vs_l, hcb_l, hml⟩
      rintro Jpol ⟨nv_p, nc_p, lim_p, pol⟩ mp ⟨hpol_le, hle_nv_p, vs_p, hcb_p, hmp⟩ ih_p; dsimp only
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact ih_l (nv_p, nc_p, qi_l + 1, lim_p) mp hqi_dec
            ⟨hqi_l1_le, hle_nv_p, vs_p, hcb_p.hlen, hcb_p.hro, hcb_p.hgu, hcb_p.hcone, hmp⟩
      · ftactic =>
          have hpol_lt2 : pol.toNat < 2 := ‹_›; have hlim_p_f : lim_p = false := ‹_›
          have hpol_01 : pol = 0#32 ∨ pol = 1#32 :=
            (by omega : pol.toNat = 0 ∨ pol.toNat = 1).elim
              (fun h => Or.inl (BitVec.eq_of_toNat_eq h))
              (fun h => Or.inr (BitVec.eq_of_toNat_eq h))
          let lit := (cv <<< (1 : Nat)) ||| pol
          have hcv_lt : cv.toNat < h.cur_vars.toNat := hcv_def ▸ hfwd.1
          have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
            have hcv_31 : cv.toNat < 2 ^ 31 := by
              have := hb.dense.cur_vars_le; have := hb.dense.max_vars_lt
              unfold dimacsBound at *; omega
            dsimp only [lit]; rw [cone_bv32_shl1_or_pol cv pol hcv_31 hpol_lt2]; omega
          have hlit_shl : (BitVec.setWidth 64 lit <<< 1).toNat = 2 * lit.toNat := by
            rw [BitVec.toNat_shiftLeft, cone_sw64]; simp; omega
          have hlit_shl1 : (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat = 2 * lit.toNat + 1 := by
            rw [BitVec.toNat_add, hlit_shl]; simp; omega
          have hwvec_eq := hcb_p.hro.2.2.1; have hwv_len := hlen0 .watch_vec (by decide)
          dsimp only [expectedArrLen] at hwv_len
          have hwv0_bd : (BitVec.setWidth 64 lit <<< 1).toNat < vs_p.watch_vec.length :=
            hlit_shl ▸ hwvec_eq ▸ hwv_len ▸ by have := hb.dense.cur_vars_le; omega
          have hwv1_bd : (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat < vs_p.watch_vec.length :=
            hlit_shl1 ▸ hwvec_eq ▸ hwv_len ▸ by have := hb.dense.cur_vars_le; omega
          have hmp_sep := hmp; rw [cone_arrSet_unfold] at hmp_sep
          sym => fsteps_nogrp; ftactic =>
          have hwf := cone_wvec_facts hb hlen0 hdw hlit_lt
          have hqi_lit : vs_l.work_stk1[qi_l.toNat]'(hqi_sw ▸ hqi_ws_bd) <<< 1 ||| pol = lit := by
            dsimp only [lit, cv]; rw [cone_getElem_congr hqi_sw.symm _ hqi_ws_bd]
          have hwOff_p := cone_wvec_get64 (pol := pol) (lit := lit) hqi_ws_bd hqi_sw rfl rfl
            hwvec_eq 0 (by rw [hqi_lit, ← hlit_shl]; exact hwv0_bd)
          simp only [Nat.add_zero] at hwOff_p
          have hwSz_p := cone_wvec_get64 (pol := pol) (lit := lit) hqi_ws_bd hqi_sw rfl rfl
            hwvec_eq 1 (by rw [hqi_lit, ← hlit_shl1]; exact hwv1_bd)
          let tm0 := vs_l.tarjan_mark[(BitVec.setWidth 64 cv).toNat]'hcv_tm_bd
          have hcurTmk_eq : tm0 - 1#32 = vs_p.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
            rw [hcb_p.htmk, ← hcb_l.htmk, List.getElem?_eq_getElem (cone_sw64 cv ▸ hcv_tm_bd),
              Option.getD_some]
            exact congrArg (· - 1#32) (cone_getElem_congr (cone_sw64 cv) hcv_tm_bd _)
          refine cone_watch_loop_wp hAddCl hb hmin hdense hlen0 hpK (pol := pol) (lit := lit)
            (cv := cv) (curTmk := tm0 - 1#32) (tmk0 := tm0) ?_ ?_ ?_ ?_ ?_ haLimV hpol_01 ?_
            hqi_lt_l hle_nv_p hcurTmk_eq hcb_p ?_ ?_ ?_ hmp hmcC_le ?_ <;> try rfl
          · dsimp only; rw [hwOff_p, hwSz_p]; exact hwf.2.2.2.1
          · dsimp only; rw [hwOff_p, hwSz_p]; exact hwf.2.2.2.2.2.1
          · dsimp only; rw [hwOff_p, hwSz_p, hwf.2.2.2.2.1, hwf.1]; exact hdw.slices _ hlit_lt
          · intro nv' nc' lim' vs' m' hle' hcb' hm'
            sym => fsteps_nogrp; ftactic =>
            exact ih_p (nv', nc', lim', pol + 1#32) m' (by dsimp only; bv_omega)
              ⟨(by dsimp only; bv_omega), hle', vs', hcb', hm'⟩
      all_goals ftactic =>
        exact ih_l (nv_p, nc_p, qi_l + 1, lim_p) mp hqi_dec
          ⟨hqi_l1_le, hle_nv_p, vs_p, hcb_p.hlen, hcb_p.hro, hcb_p.hgu, hcb_p.hcone, hmp⟩
  all_goals ftactic =>
    exact hDone nv_l nc_l qi_l lim_l vs_l ml
      (Nat.le_trans hqi_l_le hle_nv_l) hlen_l hro_l hgu_l hcone_l hml

private def coneExitScr (L : KittenLayout) (scr : List (BitVec 32)) (nv : BitVec 32) :
    List (BitVec 32) :=
  let ks := kittenStateOfScratch L scr; let E := kittenSubOf L ks.max_v.toNat
  let scr1e := ((((scr.set (L.k6Base + 0) nv).set (L.k6Base + 5) (nv - ks.trl_end)).set
    (L.k6Base + 8) (nv - 1#32)).set (L.k6Base + 9) (nv - 1#32)).set (L.k6Base + 10) nv
  scr1e.set (L.k6Base + E.oQNext + (nv.toNat - 1)) 0xFFFFFFFF#32

private def coneJdLoopExpr (pH pVals pFl pTmk pTmp pWs pWvec pWstk pAr pK : Val i64)
    (dlim mvC mcC : Val i32) : Expr Val Cont [i64] :=
  Expr.group (fun Jd => Blocks.cons (fun pd : Tup Val [i32, i32, i32, i32, .bool] =>
    Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] =>
      eLd32 pK (Arg.imm 4) fun te => ePtr32 pK (Arg.imm 0) fun p7 =>
      Expr.store (t := i32) (Arg.var pd.fst) (Arg.var p7) <| ePtr32 pK (Arg.imm 5) fun p10 =>
      Expr.group (fun _ => Blocks.cons (fun pua : Tup Val [i32] =>
        Expr.store (t := i32) (Arg.var pua.fst) (Arg.var p10) <|
        Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var pd.fst, ())) fun p13 =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var pd.snd.fst, ())) fun p14 =>
          Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 16, ())) fun p15 =>
          Expr.let_ (Op.mk (.shl i64) (Arg.var p14.fst, Arg.var p15.fst, ())) fun p16 =>
          Expr.let_ (Op.mk (.or i64) (Arg.var p13.fst, Arg.var p16.fst, ())) fun p17 =>
          Expr.ret (Arg.var p17.fst, ())) Blocks.nil) fun Jf =>
        coneExitTailExpr pK pd.fst Jf.fst) Blocks.nil) fun Jua =>
      eIf32 .ule (Arg.var te) (Arg.var pd.fst)
       (Expr.let_ (Op.mk (.sub i32) (Arg.var pd.fst, Arg.var te, ())) fun sub =>
        Expr.jump Jua.fst (Arg.var sub.fst, ()))
       (Expr.jump Jua.fst (Arg.imm 0, ()))) Blocks.nil) fun Jex =>
    eIf32 .ult (Arg.var pd.snd.snd.fst) (Arg.var pd.fst)
     (eIf32 .ult (Arg.var pd.snd.snd.snd.fst) (Arg.var dlim)
       (Expr.jnz (Arg.var pd.snd.snd.snd.snd.fst) (Expr.jump Jex.fst ())
         (eIf32 .ult (Arg.var pd.snd.fst) (Arg.var mcC)
           (Expr.let_ (Op.mk (.add i32) (Arg.var pd.snd.snd.snd.fst, Arg.imm 1, ())) fun dep1 =>
            coneLayerLoopExpr pH pVals pFl pTmk pTmp pWs pWvec pWstk pAr pK
              (Arg.var mvC) (Arg.var pd.snd.snd.fst) mcC pd.fst pd.fst pd.snd.fst
              pd.snd.snd.fst pd.snd.snd.snd.snd.fst
              (fun nv' nc' qi' lim' => Expr.jump Jd.fst (Arg.var nv', Arg.var nc', Arg.var qi',
                Arg.var dep1.fst, Arg.var lim', ())))
           (Expr.jump Jex.fst ())))
       (Expr.jump Jex.fst ()))
     (Expr.jump Jex.fst ())) Blocks.nil) fun Jd =>
  Expr.jump Jd.fst (Arg.imm 1, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm false, ())

private theorem cone_jd_loop_wp {Γ : Env}
    (hAddCl : Γ.Has "kitten_add_clause" sweepKittenAddClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp pK : BitVec 64}
    {dlim mvC mcC : BitVec 32} {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m_d : Mem 64}
    {Q : Post [i64]} {X : XPost} (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs0) (hlen0 : ArrLensOk h sweepConeArrs vs0) (hdw :
      DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat vs0.arena vs0.watch_vec
        vs0.watch_stk) (hpK : pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf)
    (hmcC_le : mcC.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat) (hdlim_le : dlim.toNat ≤ 3)
    (hlen1 : ArrLensOk h sweepConeArrs vs1) (hro1 : ConeRoEq vs0 vs1) (hgu1 : ConeGuOk h vs0 1 vs1)
    (hcone1 : ConeInv F_cur mvC h vs1 1 0) (hm1 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R)
      m_d) (hExit : ∀ {nv nc : BitVec 32} {vsx : ArrVals} {mf : Mem 64}, ConeBase F_cur mvC h vs0
      vsx (vsx.work_stk1[0]?.getD 0#32) 0#32 nv.toNat nc.toNat → (Eq (h.At hp) ⋆ ArrSet h
        sweepConeArrs { vsx with
          scratch_buf := coneExitScr (kittenLayoutOfCap h.scratch_cap.toNat) vsx.scratch_buf nv } ⋆
        R) mf → Q (BitVec.setWidth 64 nv ||| BitVec.setWidth 64 nc <<< (16 : Nat), ()) mf) :
    wp Γ Q X (coneJdLoopExpr hp h.values h.flags h.tarjan_mark h.tmp_lits h.work_stk1 h.watch_vec
      h.watch_stk h.arena pK dlim mvC mcC) m_d := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat; have hL := kittenLayoutOfCap_valid hmin
    hb.scratch_cap_lt; have hL_scr := kittenLayoutOfCap_scrLen hmin; unfold coneJdLoopExpr
  let JdSt := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Bool
  let JdInv : JdSt → Mem 64 → Prop := fun st md => st.2.2.1.toNat ≤ st.1.toNat ∧
    st.2.2.2.1.toNat ≤ dlim.toNat ∧ ∃ vs : ArrVals, ArrLensOk h sweepConeArrs vs ∧ ConeRoEq vs0 vs ∧
      ConeGuOk h vs0 st.1.toNat vs ∧ ConeInv F_cur mvC h vs st.1.toNat st.2.1.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) md
  refine wp_while_state (fun s : JdSt => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
    (fun st => dlim.toNat - st.2.2.2.1.toNat) JdInv ?_ ?_
  · exact fun Jd hJd => hJd (1#32, 0#32, 0#32, 0#32, false) m_d
      ⟨by decide, Nat.zero_le _, vs1, hlen1, hro1, hgu1, hcone1, hm1⟩
  rintro Jd ⟨nv, nc, qi, depth, lim⟩ md
    ⟨hqi_nv, hdep_le, vs, hlen, hro, hgu, hcone, hmd⟩ ih; dsimp only
  refine wp_join0 (fun mx => ∃ vsx : ArrVals, ArrLensOk h sweepConeArrs vsx ∧ ConeRoEq vs0 vsx ∧
      ConeGuOk h vs0 nv.toNat vsx ∧ ConeInv F_cur mvC h vsx nv.toNat nc.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsx ⋆ R) mx) ?_ fun _ _ => by
    sym =>
    fsteps_nogrp
    · ftactic => exact ⟨vs, hlen, hro, hgu, hcone, hmd⟩
    · ftactic =>
        have hdep_lt : depth.toNat < dlim.toNat := ‹_›
        have hdep1_le : (depth + 1#32).toNat ≤ dlim.toNat := by bv_omega
        have hdep_dec : dlim.toNat - (depth + 1#32).toNat < dlim.toNat - depth.toNat := by bv_omega
        refine cone_layer_loop_wp hAddCl hb hmin hdense hlen0 hdw hpK (Nat.le_refl mvC.toNat)
          hmcC_le hqi_nv hlen hro hgu hcone hmd fun nv' nc' qi' lim' vs' m' hqi' hl' hr' hg'
            hc' hm' => ih (nv', nc', qi', depth + 1#32, lim') m' hdep_dec
              ⟨hqi', hdep1_le, vs', hl', hr', hg', hc', hm'⟩
    all_goals ftactic => exact ⟨vs, hlen, hro, hgu, hcone, hmd⟩
  rintro Jret mx ⟨vsx, hlenx, hrox, hgux, hconex, hmx⟩
  have hscrx_L : vsx.scratch_buf.length = L.scrLen := hconex.scr_len.trans hL_scr.symm
  have hx4 := (cone_scr_get_hdr hL hscrx_L (idx := 4) (by decide)).2
  have h4_ptr := cone_k_elem_ptr L hL h.scratch_buf 4 (by decide)
  have hx0 := cone_k_elem_ptr L hL h.scratch_buf 0 (by decide)
  have hx5 := cone_k_elem_ptr L hL h.scratch_buf 5 (by decide)
  have hscr_bd : ∀ j ≤ 5, L.k6Base + j < vsx.scratch_buf.length := fun j hj => by
    rw [hscrx_L]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  have h4_bd := hscr_bd 4 (by decide); have h0_bd := hscr_bd 0 (by decide)
  have h5_bd := hscr_bd 5 (by decide)
  have hte_eq : vsx.scratch_buf[L.k6Base + 4]'h4_bd =
      (kittenStateOfScratch L vsx.scratch_buf).trl_end := by
    simpa [kittenStateOfScratch, KittenState.ofSlab, KittenState.ofSlabAt] using hx4
  have hte_le := cone_trl_end_le_nv hconex
  obtain ⟨hqn_lt, _, _⟩ := cone_scr_shrink_exit hL hscrx_L ⟨_, hconex.k_inv⟩ hconex.nv_ge1
    (by rw [hconex.k_nv]; exact hconex.nv_le_mvC)
  rw [cone_arrSet_unfold] at hmx; rw [hpK]
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 4 * 4 : BitVec 64) = 16#64 from rfl, h4_ptr]
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 0 * 4 : BitVec 64) = 0#64 from rfl, hx0]
  sym => fsteps_nogrp; ftactic =>
  rename_i m_te pk_0 hpk_0 _ hm_te; rw [hpk_0] at hm_te
  refine wp_join_group (ts := [i32]) (fun (ua, ()) mu => ua = nv -
    (kittenStateOfScratch L vsx.scratch_buf).trl_end ∧ mu = m_te) ?_ (fun _ _ => by
      sym => fsteps_nogrp; ftactic => exact ⟨congrArg (nv - ·) hte_eq, rfl⟩)
  rintro Jua ⟨ua, ⟨⟩⟩ mu ⟨hua, rfl⟩; sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 5 * 4 : BitVec 64) = 20#64 from rfl, hx5]
  sym => fsteps_nogrp; ftactic =>
  rename_i m_ua pk_5 hpk_5 _ hm_ua; rw [hpk_5, hua] at hm_ua
  let ks := kittenStateOfScratch L vsx.scratch_buf; let te := ks.trl_end
  let E := kittenSubOf L ks.max_v.toNat
  let scr0e := (vsx.scratch_buf.set (L.k6Base + 0) nv).set (L.k6Base + 5) (nv - te)
  let scr1e := ((scr0e.set (L.k6Base + 8) (nv - 1#32)).set (L.k6Base + 9) (nv - 1#32)).set
    (L.k6Base + 10) nv
  let scr2e := scr1e.set (L.k6Base + E.oQNext + (nv.toNat - 1)) 0xFFFFFFFF#32
  let vsf : ArrVals := { vsx with scratch_buf := scr2e }
  refine wp_join0 (fun mf => (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsf ⋆ R) mf) (fun _ mf hmf => by
    rw [cone_arrSet_unfold] at hmf; sym => fsteps_nogrp; ftactic =>
    have hcb : ConeBase F_cur mvC h vs0 vsx (vsx.work_stk1[0]?.getD 0#32) 0#32 nv.toNat nc.toNat :=
      ⟨hlenx, hrox, hgux, hconex, (hconex.fwd 0 hconex.nv_ge1).2, rfl⟩
    rw [← show (BitVec.setWidth 64 nc <<< (16#64 : BitVec 64)) =
      (BitVec.setWidth 64 nc <<< (16 : Nat)) from rfl]
    exact hExit hcb (by rw [cone_arrSet_unfold]; exact hmf)) ?_
  intro Jf hJf; have hE := kittenSubOf_valid hL ks.max_v.toNat
  have hE_cap : E.cap = L := by dsimp only [E, kittenSubOf]; split <;> rfl
  have hE_le : E.effV ≤ L.maxV := hE_cap ▸ hE.2.2.1
  have hscr0e_len : scr0e.length = L.scrLen := by simp [scr0e, hscrx_L]
  have h21_eq : scr0e[L.k6Base + 21]?.getD 0#32 = ks.max_v := by
    dsimp only [scr0e]; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp [ks, kittenStateOfScratch, KittenState.ofSlab, KittenState.ofSlabAt]
  have hnv_eff : nv.toNat ≤ E.effV :=
    Nat.le_trans hconex.nv_le_mvC (hconex.k_nv ▸ hconex.k_inv.clauses.nv_le)
  let Rf_tail := Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vsx.values ⋆ array (t := i32)
    h.flags vsx.flags ⋆ array (t := i32) h.tmp_lits vsx.tmp_lits ⋆ array (t := i32) h.watch_vec
    vsx.watch_vec ⋆ array (t := i32) h.arena vsx.arena ⋆ array (t := i32) h.watch_stk vsx.watch_stk
    ⋆ array (t := i32) h.work_stk1 vsx.work_stk1 ⋆ array (t := i32) h.tarjan_mark vsx.tarjan_mark ⋆
    array (t := i32) h.glue_used vsx.glue_used ⋆ R
  have hm_ua' : (array (t := i32) h.scratch_buf scr0e ⋆ Rf_tail) m_ua := by
    dsimp only [scr0e, te, ks, Rf_tail, i32, i8]; exact sep_cast hm_ua (by ac_rfl)
  refine cone_exit_tail_wp (E := E) (scr0e := scr0e) hL hE_cap hE_le (R_f := Rf_tail) rfl
    hscr0e_len h21_eq (kittenSubOf_effV hconex.k_inv.heff).symm hconex.nv_ge1 hnv_eff hm_ua' fun m'
      hm' => hJf m' (by rw [cone_arrSet_unfold]; unfold FullHdr.At; dsimp only
        [Rf_tail, vsf, scr2e, scr1e, scr0e, i32, i8] at hm' ⊢; exact sep_cast hm' (by ac_rfl))

/-- FrameCalc WP soundness proof for `kissat_sweep_add_cone`. -/
public theorem kissat_sweep_add_cone_wp (Γ : Env) (hMaxV : Γ.Has "kitten_max_vars"
    kittenMaxVarsSpec) (hInit : Γ.Has "kitten_init" sweepKittenInitSpec) (hAddCl : Γ.Has
    "kitten_add_clause" sweepKittenAddClauseSpec) : ∀ args m Q X, sweepConeSpec args m Q X → Func.wp
    Γ kissat_sweep_add_cone_body args m Q X := by
  rintro ⟨hp, root_v, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs0, R, hb, hmin, hdense, hlen0, hroot, htmk0,
    hclean0, hm0, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hL := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr := kittenLayoutOfCap_scrLen hmin; have hmv_bounds := kittenMaxVars_bounds hmin
  have hmv_nat : L.mv32.toNat = kittenMaxVars h.scratch_cap.toNat := kittenLayout_mv32_toNat hL
  have hmv_eq := sim_mv32_eq hmin; have hkPtr := sim_kPtr_eq L hL h.scratch_buf
  have hgu_len0 := cone_len_gu hlen0; have hscr_len0 := cone_len_scr hlen0
  have hws_len0 := cone_len_ws1 hlen0; have htm_len0 := cone_len_tmk hlen0
  have hdwatches : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    simpa only [ModeWatchesInv, hdense.dense_nz, ite_false] using hdense.witness.watches
  unfold Func.wp kissat_sweep_add_cone_body; sym => fsteps_nogrp; ftactic =>
  c0_hcall hMaxV; apply cone_kitten_max_vars_use
  have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    intro h0; have h1 := congrArg BitVec.toNat h0; have := hmv_bounds.1
    rw [hmv_eq, hmv_nat, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1; omega
  rw [cone_arrSet_unfold] at hm0; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (comp, ()) m1 => comp.toNat ≤ 5 ∧ m = m1) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic =>
      first | exact rfl | exact ⟨by decide, rfl⟩ |
        exact ⟨by rw [show (5 : BitVec 32).toNat = 5 from rfl] at hc; omega, rfl⟩)
  rintro _ ⟨comp, ⟨⟩⟩ m1 ⟨hcomp_le, rfl⟩; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (dlim, ()) m2 => dlim.toNat ≤ 3 ∧ m = m2) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => first | exact rfl | exact ⟨by decide, rfl⟩)
  rintro _ ⟨dlim, ⟨⟩⟩ m2 ⟨hdlim_le, rfl⟩; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (mvC, ()) m3 =>
      256 ≤ mvC.toNat ∧ mvC.toNat ≤ L.mv32.toNat ∧ m = m3) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic =>
      first | exact rfl |
        exact ⟨by have := hmv_bounds.1; rw [hmv_eq, hmv_nat]; omega, hmv_eq ▸ Nat.le_refl _, rfl⟩ |
        exact ⟨cone_vlim_ge comp hcomp_le, by
          have hb2 := hmv_bounds.2.1; rw [Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), ← hmv_nat] at hc; omega, rfl⟩)
  rintro _ ⟨mvC, ⟨⟩⟩ m3 ⟨hmvC_ge, hmvC_le, rfl⟩
  have hmo_nat : (L.mv32 * 3#32).toNat = 3 * kittenMaxVars h.scratch_cap.toNat := by
    rw [BitVec.toNat_mul, hmv_nat, show (3#32 : BitVec 32).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by have := hmv_bounds.2.1; omega)]; omega
  have hkm : kittenMaxVars h.scratch_cap.toNat % 2 ^ 64 % 2 ^ 32 =
      kittenMaxVars h.scratch_cap.toNat := hmv_nat ▸ congrArg BitVec.toNat hmv_eq
  have hmd : (kittenMaxVars h.scratch_cap.toNat * 3) % 2 ^ 32 =
      3 * kittenMaxVars h.scratch_cap.toNat := by
    rw [Nat.mod_eq_of_lt (by have := hmv_bounds.2.1; omega)]; omega
  have hmc_lhs : (L.mv32 * 3).toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat :=
    hmo_nat ▸ Nat.le_refl _
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (mcC, ()) m4 =>
      mcC.toNat ≤ 3 * kittenMaxVars h.scratch_cap.toNat ∧ m = m4) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic =>
      first | exact rfl | exact ⟨hmv_eq ▸ hmc_lhs, rfl⟩ |
        exact ⟨by rw [show (3 : BitVec 32).toNat = 3 from rfl, hkm, hmd] at hc; omega, rfl⟩)
  rintro _ ⟨mcC, ⟨⟩⟩ m4 ⟨hmcC_le, rfl⟩; sym => fsteps_nogrp; ftactic =>
  c0_hcall hInit
  refine ⟨h, vs0.glue_used, vs0.scratch_buf, (array (t := i8) h.values vs0.values ⋆ array (t := i32)
    h.flags vs0.flags ⋆ array (t := i32) h.tmp_lits vs0.tmp_lits ⋆ array (t := i32) h.watch_vec
    vs0.watch_vec ⋆ array (t := i32) h.arena vs0.arena ⋆ array (t := i32) h.watch_stk vs0.watch_stk
    ⋆ array (t := i32) h.work_stk1 vs0.work_stk1 ⋆ array (t := i32) h.tarjan_mark vs0.tarjan_mark ⋆
    R), hgu_len0, hscr_len0, hb.scratch_cap_lt, hmin, (hmv_nat ▸ hmvC_le), hclean0,
    (cone_init_frame_split h hp vs0 R ▸ hm0), ?_⟩
  intro gu1 scr1 m1 hinit hm1; let rsVal : BitVec 32 := (root_v ^^^ 0x9E3779B9#32) ||| 1#32
  let vs1 : ArrVals := { vs0 with
    glue_used := gu1, scratch_buf := scr1.set (L.k6Base + 25) rsVal,
    work_stk1 := vs0.work_stk1.set 0 root_v, tarjan_mark := vs0.tarjan_mark.set root_v.toNat 1#32 }
  obtain ⟨h25_lt, hlen1, hro1, hgu1, hcone1⟩ := cone_init_ok (F_cur := F_cur) (rsVal := rsVal) hb
    hmin hlen0 hroot htmk0 hmvC_ge (hmv_nat ▸ hmvC_le) hinit
  have hk_raw : h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + ((BitVec.ofNat 64
      (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 <<< (1 : Nat))) * 4 =
      L.kPtr h.scratch_buf := hmv_eq ▸ hkPtr
  have hk25_raw := hk_raw ▸ cone_k_elem_ptr L hL h.scratch_buf 25 (by decide)
  have h0_ws : (BitVec.signExtend 64 (0 : BitVec 32)).toNat < vs0.work_stk1.length := by
    rw [hws_len0]; have := hroot; have := hb.dense.cur_vars_le; simp; omega
  have hrt_tm : (BitVec.setWidth 64 root_v).toNat < vs0.tarjan_mark.length := by
    rw [htm_len0, cone_sw64]; have := hroot; have := hb.dense.cur_vars_le; simp; omega
  have hscr1_len := hinit.scr_len; have h25_scr := h25_lt; apply cone_init_post_beta
  sym => fsteps_nogrp; ftactic =>
  rename_i _ _ hpk_scr _ _ _ _ hpk_ws _ _ m_d _ hpk_tm _ hm_d
  rw [hpk_tm, hpk_ws, hpk_scr, ← hmv_nat, Proofs.Kitten.kittenLayout_mv32_toNat hL] at hm_d
  have hm1_d := cone_arrSet_reassemble h hp vs1 R hm_d
  refine (congrArg (fun e => wp Γ Q X e m_d) (show _ = coneJdLoopExpr hp h.values h.flags
    h.tarjan_mark h.tmp_lits h.work_stk1 h.watch_vec h.watch_stk h.arena (h.scratch_buf +
      BitVec.setWidth 64 (1280#32 + BitVec.setWidth 32 (BitVec.ofNat 64
        (kittenMaxVars h.scratch_cap.toNat)) <<< 1) * 4) dlim mvC mcC from ?_)).mpr ?_
  · unfold coneJdLoopExpr coneLayerLoopExpr coneWatchLoopExpr coneOccWatchBodyExpr coneOccClauseExpr
    repeat first | rfl |
      (refine congr (congrArg Expr.group (funext fun _ => congr (congrArg Blocks.cons
        (funext fun _ => ?_)) rfl)) rfl) |
      (refine congr (congrArg Expr.group (funext fun _ => congr (congrArg Blocks.cons
        (funext fun _ => rfl)) rfl)) (funext fun _ => ?_)) |
      refine congrArg (Expr.group _) (funext fun _ => ?_) |
      refine congr (congrArg Blocks.cons (funext fun _ => ?_)) rfl |
      refine congrArg (Expr.let_ _) (funext fun _ => ?_) |
      refine congrArg (Expr.load _ _) (funext fun _ => ?_) |
      refine congr (congrArg (Expr.jnz _) rfl) ?_ | refine congrArg (Expr.jnz _ · _) ?_ |
      refine congrArg (Expr.jnz _ _) ?_
  · exact cone_jd_loop_wp hAddCl hb hmin hdense hlen0 hdwatches hk_raw hmcC_le hdlim_le hlen1
      hro1 hgu1 hcone1 hm1_d (fun hcb hmf => cone_exit_post hb hmin hdense hcb hQ hmf)

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
