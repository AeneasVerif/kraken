/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_cone
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_add_imported_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_forward_mark_removed_clause
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ConeBase
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.ConeHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_add_cone` (`Proofs.Sweep.kissat_sweep_add_cone`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Kitten LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Kitten

/-! ## 1. C0 Sub-Expressions (Exact V2 AST) -/

private abbrev ePtr32 (p : Val i64) (i : Arg Val i32) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.zext 32 64) (i, ())) fun z => Expr.let_ (Op.mk (.mul i64) (Arg.var z.fst,
    Arg.imm 4, ())) fun o => Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.var o.fst, ())) fun a =>
      k a.fst

private abbrev eLd32 (p : Val i64) (i : Arg Val i32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  ePtr32 p i fun a => Expr.load i32 (Arg.var a) k

private abbrev ePtrS32 (p : Val i64) (i : Arg Val i32) (k : Val i64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.sext 32 64) (i, ())) fun z => Expr.let_ (Op.mk (.mul i64) (Arg.var z.fst,
    Arg.imm 4, ())) fun o => Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.var o.fst, ())) fun a =>
      k a.fst

private abbrev eLdS32 (p : Val i64) (i : Arg Val i32) (k : Val i32 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  ePtrS32 p i fun a => Expr.load i32 (Arg.var a) k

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

private abbrev eJ6 (J : Cont [i64, .bool, i32, i32, .bool, i64])
    (swN : Val i64) (swOvf : Val .bool) (nv nc : Val i32) (lim : Arg Val .bool) (p : Val i64) :
    Expr Val Cont [i64] :=
  Expr.jump J (Arg.var swN, Arg.var swOvf, Arg.var nv, Arg.var nc, lim, Arg.var p, ())

private def coneOccDropGarbExpr (pH pAr : Val i64) (aCr aSz : Arg Val i32)
    (k_done : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
    (Arg.var pH, aCr, ()) fun _ =>
  ePtr32 pAr aCr fun pa1 =>
  eLd32 pAr aCr fun hdr =>
  Expr.let_ (Op.mk (.or i32) (Arg.var hdr, Arg.imm 524288, ())) fun nhdr =>
  Expr.store (Arg.var nhdr.fst) (Arg.var pa1) <|
  Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 472, ())) fun pg1 =>
  Expr.load i64 (Arg.var pg1.fst) fun ag =>
  Expr.let_ (Op.mk (.add i64) (Arg.var ag, Arg.imm 3, ())) fun ag3 =>
  Expr.let_ (Op.mk (.zext 32 64) (aSz, ())) fun szz =>
  Expr.let_ (Op.mk (.add i64) (Arg.var ag3.fst, Arg.var szz.fst, ())) fun agn =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 472, ())) fun pg2 =>
  Expr.store (Arg.var agn.fst) (Arg.var pg2.fst) <|
  Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] => k_done) Blocks.nil) fun Jni =>
  Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 488, ())) fun pn1 =>
  Expr.load i64 (Arg.var pn1.fst) fun ni =>
  Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ni, Arg.imm 0, ())) fun hgt =>
  Expr.jnz (Arg.var hgt.fst)
    (Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 488, ())) fun pn2 =>
     Expr.load i64 (Arg.var pn2.fst) fun ni2 =>
     Expr.let_ (Op.mk (.sub i64) (Arg.var ni2, Arg.imm 1, ())) fun ni1 =>
     Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 488, ())) fun pn3 =>
     Expr.store (Arg.var ni1.fst) (Arg.var pn3.fst) (Expr.jump Jni.fst ()))
    (Expr.jump Jni.fst ())

private def coneOccScanExpr (pH pAr pVals pFl pRepr pTmk pTmp pWs pKimp : Val i64)
    (aCr aSz aMvAlloc : Arg Val i32) (aLimW : Arg Val .bool) (aNvW : Arg Val i32)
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
      eByteZ .sgt pval
       (coneOccDropGarbExpr pH pAr aCr aSz (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst))
       (Expr.group (fun _ => Blocks.cons (fun q : Tup Val [i32, .bool, .bool, i32] =>
          Expr.let_ (Op.mk (.add i32) (Arg.var p.snd.snd.fst, Arg.imm 1, ())) fun pidx1 =>
          Expr.jump Js.fst (Arg.var q.fst, Arg.var q.snd.snd.snd.fst, Arg.var pidx1.fst, ()))
          Blocks.nil) fun Jn =>
        eByteZ .eq pval
         (Expr.let_ (Op.mk (.lshr i32) (Arg.var pl, Arg.imm 1, ())) fun plv =>
          eLd32 pFl (Arg.var plv.fst) fun pflv =>
          Expr.let_ (Op.mk (.and i32) (Arg.var pflv, Arg.imm 1, ())) fun pfla1 =>
          eIf32 .eq (Arg.var pfla1.fst) (Arg.imm 0) (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst)
           (Expr.let_ (Op.mk (.shl i32) (Arg.var plv.fst, Arg.imm 1, ())) fun plsh1 =>
            eLd32 pRepr (Arg.var plsh1.fst) fun prep =>
            Expr.let_ (Op.mk (.shl i32) (Arg.var plv.fst, Arg.imm 1, ())) fun plsh2 =>
            eIf32 .ne (Arg.var prep) (Arg.var plsh2.fst)
              (k_drop p.fst aLimW p.snd.fst p.snd.snd.fst)
              (eLd32 pTmk (Arg.var plv.fst) fun pltm =>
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
                (eIf32 .uge (Arg.var p.fst) aMvAlloc
                  (k_drop p.fst (Arg.imm true) p.snd.fst p.snd.snd.fst)
                  (ePtr32 pWs (Arg.var p.fst) fun pwsa =>
                   Expr.store (t := i32) (Arg.var plv.fst) (Arg.var pwsa) <|
                   ePtr32 pKimp (Arg.var p.fst) fun pka =>
                   Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pka) <|
                   Expr.let_ (Op.mk (.add i32) (Arg.var p.fst, Arg.imm 1, ())) fun pnv1 =>
                   ePtr32 pTmk (Arg.var plv.fst) fun ptma4 =>
                   Expr.store (t := i32) (Arg.var pnv1.fst) (Arg.var ptma4) <|
                   Expr.jump Ju.fst (Arg.var pnv1.fst, aLimW, Arg.imm false, ())))
                (Expr.jump Ju.fst (Arg.var p.fst, aLimW, Arg.imm false, ())))))
         (Expr.jump Jn.fst (Arg.var p.fst, aLimW, Arg.imm false, Arg.var p.snd.fst, ()))))
     (k_done p.fst aLimW p.snd.fst p.snd.snd.fst)) Blocks.nil) fun Jscan =>
  Expr.jump Jscan.fst (aNvW, Arg.imm 0, Arg.imm 0, ())

private def coneOccClauseExpr (pH pAr pVals pFl pRepr pTmk pTmp pWs pSwRefs pKimp pK : Val i64)
    (aSwMax aSwN : Arg Val i64) (aSwOvf : Arg Val .bool)
    (aCr aSz aMvAlloc aMvC : Arg Val i32) (ncW : Val i32) (aLimW : Arg Val .bool)
    (aNvW : Arg Val i32)
    (k_drop : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64])
    (k_add : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun p : Tup Val [i32, .bool, .bool, i32, i32] =>
    Expr.jnz (Arg.var p.snd.snd.fst)
      (coneRollbackLoopExpr pWs pTmk aNvW (Arg.var p.fst) fun nvr => k_drop nvr ncW p.snd.fst)
      (coneOccAddClauseBlockExpr pH pTmp pAr pSwRefs pK pWs pTmk aSwMax aSwN aSwOvf aCr
        (Arg.var p.snd.snd.snd.fst) aNvW (Arg.var p.fst) (Arg.var ncW) aMvC (Arg.var p.snd.fst)
        k_add)) Blocks.nil) fun Jcl =>
  coneOccScanExpr pH pAr pVals pFl pRepr pTmk pTmp pWs pKimp aCr aSz aMvAlloc aLimW aNvW
    (fun nv lim cnt idx => Expr.jump Jcl.fst (Arg.var nv, lim, Arg.imm true, Arg.var cnt,
      Arg.var idx, ()))
    (fun nv lim cnt idx => Expr.jump Jcl.fst (Arg.var nv, lim, Arg.imm false, Arg.var cnt,
      Arg.var idx, ()))

private def coneOccWatchBodyExpr
    (pH pAr pWstk pVals pFl pRepr pTmk pTmp pWs pSwRefs pKimp pK pWEnd : Val i64)
    (aSwMax : Arg Val i64) (aMvAlloc aMvC : Arg Val i32)
    (swN : Val i64) (swOvf : Val .bool) (nvW ncW : Val i32) (limW : Val .bool) (p1 : Val i64)
    (k_cont k_add k_brk : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Val i64 →
      Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.cmp .uge i64 .bool rfl) (Arg.var p1, Arg.var pWEnd, ())) fun hge =>
  Expr.jnz (Arg.var hge.fst) (k_brk swN swOvf nvW ncW limW p1)
   (Expr.let_ (Op.mk (.mul i64) (Arg.var p1, Arg.imm 4, ())) fun pw1o =>
    Expr.let_ (Op.mk (.add i64) (Arg.var pWstk, Arg.var pw1o.fst, ())) fun pw1a =>
    Expr.load i32 (Arg.var pw1a.fst) fun cr =>
    Expr.let_ (Op.mk (.add i64) (Arg.var p1, Arg.imm 1, ())) fun p2 =>
    Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun crz =>
    Expr.let_ (Op.mk (.add i64) (Arg.var crz.fst, Arg.imm 3, ())) fun cr3 =>
    Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 48, ())) fun pala =>
    Expr.load i64 (Arg.var pala.fst) fun al1 =>
    Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var cr3.fst, Arg.var al1, ())) fun hgt1 =>
    Expr.jnz (Arg.var hgt1.fst) (k_cont swN swOvf nvW ncW limW p2.fst)
     (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun crz2 =>
      Expr.let_ (Op.mk (.add i64) (Arg.var crz2.fst, Arg.imm 2, ())) fun cszi =>
      Expr.let_ (Op.mk (.mul i64) (Arg.var cszi.fst, Arg.imm 4, ())) fun cszo =>
      Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var cszo.fst, ())) fun csza =>
      Expr.load i32 (Arg.var csza.fst) fun sz =>
      eLd32 pAr (Arg.var cr) fun hdr =>
      Expr.let_ (Op.mk (.or i32) (Arg.imm 524288, Arg.imm 4194304, ())) fun gmsk1 =>
      Expr.let_ (Op.mk (.or i32) (Arg.var gmsk1.fst, Arg.imm 67108864, ())) fun gmsk =>
      Expr.let_ (Op.mk (.and i32) (Arg.var hdr, Arg.var gmsk.fst, ())) fun hg =>
      eIf32 .ne (Arg.var hg.fst) (Arg.imm 0) (k_cont swN swOvf nvW ncW limW p2.fst)
       (eIf32 .ult (Arg.var sz) (Arg.imm 3) (k_cont swN swOvf nvW ncW limW p2.fst)
         (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) fun crz4 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var crz4.fst, Arg.imm 3, ())) fun cr3' =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var sz, ())) fun szz =>
          Expr.let_ (Op.mk (.add i64) (Arg.var cr3'.fst, Arg.var szz.fst, ())) fun cend =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 48, ())) fun pala2 =>
          Expr.load i64 (Arg.var pala2.fst) fun al2 =>
          Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var cend.fst, Arg.var al2, ()))
            fun hgt2 =>
          Expr.jnz (Arg.var hgt2.fst) (k_cont swN swOvf nvW ncW limW p2.fst)
            (coneOccClauseExpr pH pAr pVals pFl pRepr pTmk pTmp pWs pSwRefs pKimp pK
              aSwMax (Arg.var swN) (Arg.var swOvf) (Arg.var cr) (Arg.var sz) aMvAlloc aMvC
              ncW (Arg.var limW) (Arg.var nvW)
              (fun nv' nc' lim' => k_cont swN swOvf nv' nc' lim' p2.fst)
              (fun swN' swOvf' nv' nc' lim' => k_add swN' swOvf' nv' nc' lim' p2.fst))))))

/-! ## 2. Occurrence Scan Pure Helpers & Drop-Garbage Lemma -/

private theorem cone_sw64 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem cone_occ_hdr_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {vs : ArrVals} {cr sz : BitVec 32} (hbd : cr.toNat < vs.arena.length)
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h) (hlen : ArrLensOk h0 sweepConeArrs vs)
    (hw : SweepDenseInvW F0 F_cur h vs)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs.arena cr.toNat)
    (hgr0 : vs.arena[cr.toNat]'hbd &&& ((0x00080000#32 ||| 0x00400000#32) ||| 0x04000000#32) =
      0#32) :
    arenaClauseGarb vs.arena cr.toNat = false ∧ cr.toNat + 3 + sz.toNat ≤ vs.arena.length ∧
    sz.toNat ≤ h0.cur_vars.toNat ∧ cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat := by
  have hal_eq := hh.arena_len; have hcv_eq := hh.cur_vars
  have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
    rw [← hcv_eq, ← hal_eq]; exact hw.witness.arena
  have hwf := ha0.refs_wf cr.toNat hcr_ref; have hal_le := cone_len_ar hlen
  have hlen_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat := by
    rw [hsz_eq]; have := hwf.2.2.1; have := hwf.2.2.2.1; omega
  have hlen_ar : cr.toNat + 3 + sz.toNat ≤ vs.arena.length := by
    have := hb.dense.arena_len_le; omega
  have hhdr_at : arenaHdr vs.arena cr.toNat = vs.arena[cr.toNat]'hbd := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hbd, Option.getD_some]
  have hng : arenaClauseGarb vs.arena cr.toNat = false := by
    unfold arenaClauseGarb; rw [hhdr_at]
    have hbit : vs.arena[cr.toNat]'hbd &&& 0x00080000#32 = 0#32 := by
      have h1 : (vs.arena[cr.toNat]'hbd &&&
          ((0x00080000#32 ||| 0x00400000#32) ||| 0x04000000#32)) &&& 0x00080000#32 = 0#32 := by
        rw [hgr0]; rfl
      rw [BitVec.and_assoc] at h1; exact h1
    simp [hbit]
  have hnd_cl := (hal_eq ▸ hw.arena_nodup) cr.toNat hcr_ref hng
  have hlits_eq : arenaClauseLits vs.arena cr.toNat =
      (List.range sz.toNat).map fun i => (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat := by
    rw [arenaClauseLits, ← hsz_eq]; apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro i _ h2; have hi : i < sz.toNat := by simpa using h2
      have hbi : cr.toNat + 3 + i < vs.arena.length := by omega
      simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hbi]
  have hf_lt : ∀ i < sz.toNat,
      (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2 < h0.cur_vars.toNat := fun i hi => by
    have hm := ha0.lits_lt cr.toNat hcr_ref hng _
      (by rw [hlits_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩); omega
  have hnd_vars : ((List.range sz.toNat).map fun i =>
      (vs.arena[cr.toNat + 3 + i]?.getD 0#32).toNat / 2).Nodup := by
    rw [hlits_eq, List.map_map] at hnd_cl; simpa only [Function.comp_def] using hnd_cl
  have hsz_le_cv : sz.toNat ≤ h0.cur_vars.toNat := by
    simpa using cone_nodup_subset_length (n := h0.cur_vars.toNat) hnd_vars fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv; exact hf_lt i (by simpa using hi)
  exact ⟨hng, hlen_ar, hsz_le_cv, hlen_al⟩

private theorem cone_occ_clause_entails_filtered {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cr : BitVec 32} {ws tmp : List (BitVec 32)} {cnt : Nat}
    (hh : ConeHdrState h0 h) (hw : SweepDenseInvW F0 F_cur h vs)
    (hvl : vs.values = vs0.values)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hcov : ∀ l ∈ arenaClauseLits vs.arena cr.toNat,
      vs0.values[l]?.getD 0#8 = 255#8 ∨ l ∈ (tmp.take cnt).map (coneLift ws ·.toNat)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take cnt).map (coneLift ws ·.toNat))) := by
  have hcr' : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
    rw [hh.arena_len]; exact hcr
  rw [CNF.entails_clause_def]; intro α hα; have hent := hw.witness.arena.entails cr.toNat hcr' hng
  rw [CNF.entails_clause_def] at hent; have hcl := (clauseEvalVal_iff α _).mpr (hent α hα)
  rw [← clauseEvalVal_iff]; simp only [clauseEvalVal, List.any_eq_true] at hcl ⊢
  obtain ⟨l, hl_mem, hl_sat⟩ := hcl; rcases hcov l hl_mem with hf | hl_in
  · have hfent := dense_vals_false_entails (hw.witness.toLevel0 hw.cur_level_zero)
      (hw.witness.arena.lits_lt cr.toNat hcr' hng l hl_mem) (hvl.symm ▸ hf)
    have hnsat := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hfent α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      show l ^^^ 1 = litNeg l from rfl, evalLitVal_litNeg] at hnsat
    cases hs : evalLitVal α l <;> simp_all
  · exact ⟨l, hl_in, hl_sat⟩

private theorem cone_occ_scan_tmp_step {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {cv qi_l savedNv nv_k nv_u cr sz cnt idx lit_k : BitVec 32} {sw_n : BitVec 64}
    {vs0 vs_k vs_u : ArrVals} {ws0 ar0 : List (BitVec 32)} {ilv : Nat}
    (hb : SweepHdrBounds h0)
    (hsb : ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 ar0 cr nv_k.toNat sw_n
      cnt.toNat idx.toNat)
    (hsu : ConeSavedBase F0 F_cur h0 vs0 h vs_u cv qi_l savedNv ws0 nv_u.toNat sw_n false)
    (har_u : vs_u.arena = ar0) (htmp_eq : vs_u.tmp_lits = vs_k.tmp_lits)
    (hws_eq : ∀ j < nv_k.toNat, vs_u.work_stk1[j]? = vs_k.work_stk1[j]?)
    (hnv_le : nv_k.toNat ≤ nv_u.toNat)
    (hidx_lt : idx.toNat < sz.toNat) (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat)
    (hcnt_le : cnt.toNat ≤ idx.toNat)
    (hlit_at : (ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat)
    (hilv_lt : ilv < nv_u.toNat)
    (hilv_ws : (vs_u.work_stk1[ilv]?.getD 0#32).toNat = lit_k.toNat / 2)
    (hilv_tmk : vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = BitVec.ofNat 32 (ilv + 1))
    (hnodup : ((arenaClauseLits ar0 cr.toNat).map (· / 2)).Nodup)
    (har_len : cr.toNat + 3 + sz.toNat ≤ ar0.length)
    (hsz_eq : sz.toNat = arenaClauseSize ar0 cr.toNat) :
    let new_l := (vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 - 1#32) <<< 1 ||| lit_k &&& 1#32
    let vs_u' : ArrVals := vs_u.set .tmp_lits (vs_u.tmp_lits.set cnt.toNat new_l)
    (cnt + 1#32).toNat = cnt.toNat + 1 ∧ (idx + 1#32).toNat = idx.toNat + 1 ∧
      ConeScanBase F0 F_cur h0 vs0 h vs_u' cv qi_l savedNv ws0 ar0 cr
        nv_u.toNat sw_n (cnt + 1#32).toNat (idx + 1#32).toNat := by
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
    rw [hcnt1]; dsimp only [vs_u', ArrVals.set]; apply List.ext_getElem; · simp [htmp_u]; omega
    intro j hj1 _; rcases Nat.lt_succ_iff_lt_or_eq.mp (by simp at hj1; omega : j < cnt.toNat + 1)
        with hlt2 | rfl
    · rw [List.getElem_take, List.getElem_set_ne (by omega : cnt.toNat ≠ j),
        List.getElem_append_left (by omega), List.getElem_take]
    · simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, hlt]
  have hcl_vlen : ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length = sz.toNat := by
    unfold arenaClauseLits; rw [List.length_map, List.length_map, List.length_take,
      List.length_drop, ← hsz_eq]; exact Nat.min_eq_left (by omega)
  have har_map : ∀ i (_hi : i < sz.toNat)
      (hi_v : i < ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length),
      ((arenaClauseLits ar0 cr.toNat).map (· / 2))[i]'hi_v =
        (ar0[cr.toNat + 3 + i]?.getD 0#32).toNat / 2 := fun i _ hi_v => by
    refine Option.some.inj ?_; rw [← List.getElem?_eq_getElem hi_v]; unfold arenaClauseLits
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (by omega : cr.toNat + 3 + i < _)]; simp
  have hne_prev : ∀ j < cnt.toNat, (vs_k.tmp_lits[j]?.getD 0#32).toNat / 2 ≠ ilv :=
    fun j hj heq => by
      obtain ⟨p, _, hpeq⟩ := hsb.hvars j hj; have hj_lt := hsb.hlts j hj
      have hwk_p := hws_eq _ (by omega : (vs_k.tmp_lits[j]?.getD 0#32).toNat / 2 < nv_k.toNat)
      rw [heq] at hwk_p hpeq
      have hvar_eq : (ar0[cr.toNat + 3 + p]?.getD 0#32).toNat / 2 = lit_k.toNat / 2 := by
        rw [← hpeq, ← hwk_p, hilv_ws]
      have hp_v : p < ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length := by omega
      have hk_v : idx.toNat < ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length := by omega
      have hgp := har_map p (by omega) hp_v; have hgk := har_map idx.toNat hidx_lt hk_v
      rw [hlit_at] at hgk
      have := k1_list_nodup_getElem_inj hnodup hp_v hk_v (by rw [hgp, hgk, hvar_eq]); omega
  have hsu' := cone_set_tmp_saved (tmp' := vs_u.tmp_lits.set cnt.toNat new_l) hsu List.length_set
  refine ⟨hcnt1, hidx1, hsu', har_u, fun j hj => ?_, fun i hi => ?_, fun j hj => ?_,
    fun j1 j2 hj1 hj2 hne => ?_⟩
  · rw [hcnt1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> dsimp only [vs_u', ArrVals.set]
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
        · rw [List.getElem_take] at heq_l; dsimp only [coneLift, vs_u', ArrVals.set] at heq_l ⊢
          rw [show vs_u.tmp_lits[j]'hju = vs_k.tmp_lits[j]'hjk by simp only [htmp_eq], hwk_eq_x]
          exact heq_l
    · right; rw [htake_u', List.map_append]
      exact List.mem_append_right _ (by simp [hlit_at, hnew_lift])
  · rw [hcnt1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> dsimp only [vs_u', ArrVals.set]
    · obtain ⟨p, _, hpeq⟩ := hsb.hvars j hlt; have hj_lt := hsb.hlts j hlt
      refine ⟨p, by rw [hidx1]; omega, ?_⟩
      rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j), htmp_eq, hws_eq _ (by omega)]
      exact hpeq
    · refine ⟨idx.toNat, by rw [hidx1]; omega, ?_⟩
      rw [List.getElem?_set_self (by omega), Option.getD_some,
        show new_l.toNat / 2 = ilv by omega, hilv_ws, hlit_at]
  · rw [hcnt1] at hj1 hj2; rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with h1 | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h2 | rfl <;> dsimp only [vs_u', ArrVals.set]
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j1),
        List.getElem?_set_ne (by omega : cnt.toNat ≠ j2), htmp_eq]; exact hsb.hnd j1 j2 h1 h2 hne
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j1), List.getElem?_set_self (by omega),
        Option.getD_some, htmp_eq, show new_l.toNat / 2 = ilv by omega]; exact hne_prev j1 h1
    · rw [List.getElem?_set_ne (by omega : cnt.toNat ≠ j2), List.getElem?_set_self (by omega),
        Option.getD_some, htmp_eq, show new_l.toNat / 2 = ilv by omega]
      exact (hne_prev j2 h2).symm
    · exact False.elim (hne rfl)

private theorem cone_occ_scan_skip_step {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {cv qi_l savedNv nv_k cr sz cnt idx : BitVec 32} {sw_n : BitVec 64}
    {vs0 vs_k : ArrVals} {ws0 ar0 : List (BitVec 32)}
    (hsb : ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 ar0 cr nv_k.toNat sw_n
      cnt.toNat idx.toNat)
    (hidx_lt : idx.toNat < sz.toNat) (hsz_lt31 : sz.toNat < 2 ^ 31)
    (hfal : vs0.values[(ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat]?.getD 0#8 = 255#8) :
    (idx + 1#32).toNat = idx.toNat + 1 ∧
      ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 ar0 cr
        nv_k.toNat sw_n cnt.toNat (idx + 1#32).toNat := by
  have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 := by bv_omega
  refine ⟨hidx1, hsb.toSaved, hsb.har, hsb.hlts, fun i hi => ?_, fun j hj => ?_, hsb.hnd⟩
  · rw [hidx1] at hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hsb.hcov i hlt
    · exact Or.inl hfal
  · obtain ⟨p, _, hpe⟩ := hsb.hvars j hj; exact ⟨p, by rw [hidx1]; omega, hpe⟩

private theorem cone_tmk_get {vs : ArrVals} {lk : BitVec 32}
    {ht_bd : lk.toNat / 2 < vs.tarjan_mark.length}
    {hlv_eq : (lk >>> (1 : Nat)).toNat = lk.toNat / 2}
    {htm_bd : (lk >>> (1 : Nat)).toNat < vs.tarjan_mark.length} :
    vs.tarjan_mark[lk.toNat / 2]?.getD 0#32 = vs.tarjan_mark[(lk >>> (1 : Nat)).toNat]'htm_bd := by
  rw [List.getElem?_eq_getElem ht_bd, Option.getD_some]
  exact cone_getElem_congr hlv_eq.symm ht_bd htm_bd

private theorem cone_occ_drop_garb_wp {Γ : Env}
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {cv qi_l savedNv nv_k cr sz : BitVec 32} {sw_n : BitVec 64}
    {aCr aSz : Arg Val i32} {vs0 vs_k : ArrVals} {ws0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mk : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (haCr : aCr.val = cr) (_haSz : aSz.val = sz)
    (hsb_k : ConeSavedBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 nv_k.toNat sw_n false)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs_k.arena cr.toNat)
    (hcr3_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat)
    (hmk : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (hDone : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ConeSavedBase F0 F_cur h0 vs0 h' vs' cv qi_l savedNv ws0 nv_k.toNat sw_n false →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X k_done m') :
    wp Γ Q X (coneOccDropGarbExpr hp h0.arena aCr aSz k_done) mk := by
  have hh := hsb_k.hcone.hhdr; have hptrs := hh.ptrs
  have har_len := cone_len_ar hsb_k.hlen
  have hvl_len := cone_len_vals hsb_k.hlen
  have hfl_len := cone_len_fl hsb_k.hlen
  have hmv_lt := hb.dense.max_vars_lt; have hac_lt := hb.dense.arena_cap_lt
  have hcv_le := hb.dense.cur_vars_le; have hal_le := hb.dense.arena_len_le
  unfold dimacsBound at hmv_lt hac_lt
  rw [← hptrs.2.2.2.2.2.1]; unfold coneOccDropGarbExpr
  rw [cone_arrSet_carve_fwdMark h vs_k] at hmk
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals]; simp only [Arg.val_var]; apply hFwdMark
  refine ⟨h, vs_k.arena, vs_k.values, vs_k.flags,
    ArrSet h [.tmp_lits, .watch_vec, .repr, .watch_stk, .shrink_stk,
      .work_stk1, .tarjan_mark, .glue_used, .scratch_buf] vs_k ⋆ R,
    by rw [hh.max_vars]; unfold dimacsBound; omega,
    by rw [hh.arena_cap]; unfold dimacsBound; omega,
    by rw [hh.cur_vars, hh.max_vars]; exact hcv_le,
    by rw [hh.arena_len, hh.arena_cap]; exact hal_le,
    by rw [hh.arena_cap]; exact har_len,
    by rw [hh.max_vars]; exact hvl_len,
    by rw [hh.max_vars]; exact hfl_len,
    by rw [haCr, har_len]; omega,
    fun _ => by
      rw [haCr, hh.arena_len]
      change cr.toNat + 3 + arenaClauseSize vs_k.arena cr.toNat ≤ h0.arena_len.toNat
      rw [← hsz_eq]; exact hcr3_al,
    sep_cast hmk (by simp only [sep_assoc]), ?_⟩
  intro fl' m1 hfl_eq _ hm1
  let vs1 := vs_k.set .flags fl'
  have hsb1 := cone_set_flags_saved hsb_k hfl_eq
  have hrest_eq :
      ArrSet h [.tmp_lits, .watch_vec, .repr, .watch_stk, .shrink_stk,
        .work_stk1, .tarjan_mark, .glue_used, .scratch_buf] vs1 =
      ArrSet h [.tmp_lits, .watch_vec, .repr, .watch_stk, .shrink_stk,
        .work_stk1, .tarjan_mark, .glue_used, .scratch_buf] vs_k :=
    ArrSet.congr_vals fun a ha => by
      cases a <;> first | exact absurd ha (by decide) | rfl
  have hm1_full : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 := by
    rw [cone_arrSet_carve_fwdMark h vs1, hrest_eq]
    exact sep_cast hm1 (by dsimp only [vs1, ArrVals.set]; simp only [sep_assoc])
  clear hm1
  have hcr_lt : cr.toNat < vs_k.arena.length := by rw [cone_len_ar hsb_k.hlen]; omega
  have hcr_c0 : (BitVec.setWidth 64 aCr.val).toNat < vs_k.arena.length := by
    rw [haCr, cone_sw64]; exact hcr_lt
  rw [ArrSet.extract (a := .arena) (by decide : .arena ∈ sweepConeArrs)] at hm1_full
  dsimp only [arrAtom, vs1, ArrVals.set] at hm1_full
  simp only [sep_assoc] at hm1_full
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk_ar hpk_ar _ _ m2 hm2_ar
      let ar2 := vs1.arena.set cr.toNat (arenaHdr vs1.arena cr.toNat ||| 0x00080000#32)
      let vs2 := vs1.set .arena ar2
      have hpk_eq : pk_ar = ar2 := by
        rw [hpk_ar]; dsimp only [ar2, arenaHdr, vs1, ArrVals.set]
        rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]; simp only [haCr]
      let ag' := h.arena_garbage + 3#64 + BitVec.setWidth 64 aSz.val
      let h1 := h.set_arena_garbage ag'
      have hh1 : ConeHdrState h0 h1 := hh.set_arena_garbage ag'
      have hm2_full : (Eq (h1.At hp) ⋆ ArrSet h1 sweepConeArrs vs2 ⋆ R) m2 := by
        have hrest2 :
            ArrSet h1 (sweepConeArrs.erase .arena) vs2 =
            ArrSet h (sweepConeArrs.erase .arena) vs1 := by
          rw [ArrSet.congr_hdr (hh1.cfgEq.symm.trans hh.cfgEq)]
          exact ArrSet.congr_vals fun a ha => by
            cases a <;> first | exact absurd ha (by decide) | rfl
        rw [ArrSet.extract (h := h1) (a := .arena) (by decide : .arena ∈ sweepConeArrs), hrest2]
        simp only [arrAtom, show h1.arena = h.arena from rfl, show vs2.arena = ar2 from rfl,
          ← hpk_eq]
        dsimp only [FullHdr.At, h1, ag']
        exact sep_cast hm2_ar (by ac_rfl)
      clear hm2_ar
      refine wp_join_group (ts := []) (fun () mf => ∃ h' : FullHdr, ConeHdrState h0 h' ∧
        (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs2 ⋆ R) mf) ?_ ?_
      · rintro _ ⟨⟩ mf ⟨h', hh', hmf⟩
        obtain ⟨_, hsb2⟩ := cone_mark_garb_saved hb hh' hsb1 hcr_ref
        exact hDone h' vs2 mf hsb2 hmf
      · intro Jni hJni
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i m3 hm3
              let h2 := h1.set_num_irred (h1.num_irred - 1#64)
              have hh2 : ConeHdrState h0 h2 := hh1.set_num_irred _
              exact ⟨h2, hh2, by
                rw [ArrSet.congr_hdr (hh2.cfgEq.symm.trans hh1.cfgEq)]
                dsimp only [FullHdr.At, h2]; exact sep_cast hm3 (by ac_rfl)⟩
          · ftactic => exact ⟨h1, hh1, hm2_full⟩

/-! ## 3. Occurrence Scan, Clause, & Watch-Body WP Proofs -/

private theorem cone_occ_scan_wp {Γ : Env}
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp : Val i64}
    {cr sz nvW qi_l cv : BitVec 32} {sw_n : BitVec 64}
    {aCr aSz aMvAlloc aNvW : Arg Val i32} {limW : Bool} {aLimW : Arg Val .bool}
    {vs0 vsW : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_drop k_done : Val i32 → Arg Val .bool → Val i32 → Val i32 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (haCr : aCr.val = cr) (haSz : aSz.val = sz)
    (haMvAlloc : aMvAlloc.val.toNat = kittenMaxVars h0.scratch_cap.toNat)
    (haLimW : aLimW.val = limW) (haNvW : aNvW.val = nvW) (hlimW : limW = false)
    (hnd_cl : ((arenaClauseLits vsW.arena cr.toNat).map (· / 2)).Nodup)
    (hcr_ref0 : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vsW.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsW.arena cr.toNat)
    (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat)
    (hcr3_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ vsW.arena.length)
    (hqi_nv : qi_l.toNat < nvW.toNat)
    (hbW : ConeBase F0 F_cur h0 vs0 h vsW cv qi_l nvW.toNat sw_n false)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsW ⋆ R) m0)
    (hDrop : ∀ (hE : FullHdr) (nvE cntE idxE : BitVec 32) (limE : Bool) (aL : Arg Val .bool)
      vsE mE, aL.val = limE →
      ConeSavedBase F0 F_cur h0 vs0 hE vsE cv qi_l nvW vsW.work_stk1 nvE.toNat sw_n limE →
      (Eq (hE.At hp) ⋆ ArrSet hE sweepConeArrs vsE ⋆ R) mE →
      wp Γ Q X (k_drop nvE aL cntE idxE) mE)
    (hDone : ∀ (nvE cntE idxE : BitVec 32) vsE mE,
      ConeScanBase F0 F_cur h0 vs0 h vsE cv qi_l nvW vsW.work_stk1 vsW.arena cr
        nvE.toNat sw_n cntE.toNat idxE.toNat →
      idxE.toNat = sz.toNat → cntE.toNat ≤ idxE.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsE ⋆ R) mE →
      wp Γ Q X (k_done nvE aLimW cntE idxE) mE) :
    wp Γ Q X (coneOccScanExpr hp h0.arena h0.values h0.flags h0.repr h0.tarjan_mark h0.tmp_lits
      h0.work_stk1 pKimp aCr aSz aMvAlloc aLimW aNvW k_drop k_done) m0 := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hh := hbW.hcone.hhdr; have hptrs := hh.ptrs
  let ws0 := vsW.work_stk1; let ar0 := vsW.arena
  have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have hacap := hb.dense.arena_cap_lt; have hmv_ub := (kittenMaxVars_bounds hmin).2.1
  have hcr_ref : cr.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat := by
    rw [hh.arena_len]; exact hbW.hcone.hrefs.symm ▸ hcr_ref0
  subst hlimW
  rw [← hptrs.2.2.2.2.2.1, ← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.2.2.1,
    ← hptrs.2.2.2.2.2.2.2.2.2.1, ← hptrs.2.2.1, ← hptrs.2.2.2.2.2.2.2.2.1]
  unfold coneOccScanExpr
  refine wp_loop_inv (ts := [i32, i32, i32]) (fun (nv_k, cnt, idx, ()) mk =>
    idx.toNat ≤ sz.toNat ∧ cnt.toNat ≤ idx.toNat ∧ ∃ vs_k, ConeScanBase F0 F_cur h0 vs0 h vs_k
      cv qi_l nvW ws0 ar0 cr nv_k.toNat sw_n cnt.toNat idx.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (fun (_, _, i, _) _ => sz.toNat - i.toNat) (fun Jscan _ => by
      sym => fsteps_nogrp; ftactic =>
      rw [haNvW]; exact ⟨Nat.zero_le _, Nat.zero_le _, vsW,
        ⟨ConeSavedBase.ofBase hbW, rfl, fun _ hj => by simp at hj,
         fun _ hi => by simp at hi, fun _ hj => by simp at hj,
         fun _ _ h => by simp at h⟩, hm0⟩) ?_
  rintro Jscan ⟨nv_k, cnt, idx, ⟨⟩⟩ mk ⟨hik_le, hcnt_le, vs_k, hs_k, hmk⟩ ih
  have hsb_k := hs_k.toSaved; have har_k := cone_len_ar hsb_k.hlen
  have hvals_k := cone_len_vals hsb_k.hlen; have hfl_k := cone_len_fl hsb_k.hlen
  have hrep_k := cone_len_repr hsb_k.hlen; have htm_k := cone_len_tmk hsb_k.hlen
  have hws_k := cone_len_ws1 hsb_k.hlen
  have hae_k : vs_k.arena = ar0 := hs_k.har
  have hve_k : vs_k.values = vs0.values := hsb_k.hro.1
  have hmk_u := hmk; rw [cone_arrSet_unfold] at hmk_u
  have hDrop0 := hDrop h nv_k cnt idx false aLimW vs_k mk haLimW hsb_k hmk
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hk_lt : idx.toNat < sz.toNat := by rw [← haSz]; assumption
      have har0_len : ar0.length = vsW.arena.length := rfl
      have hidx_k : idx.toNat + aCr.val.toNat + 3 = cr.toNat + 3 + idx.toNat := by rw [haCr]; omega
      have hidx_bd : idx.toNat + aCr.val.toNat + 3 < vs_k.arena.length := by
        rw [hae_k, har0_len]; omega
      let lit_k : BitVec 32 := vs_k.arena[idx.toNat + aCr.val.toNat + 3]'hidx_bd
      have hlen_ar_idx : cr.toNat + 3 + idx.toNat < ar0.length := by rw [har0_len]; omega
      have hbd_k : cr.toNat + 3 + idx.toNat < vs_k.arena.length := hae_k ▸ hlen_ar_idx
      have hlit_ar_val : ar0[cr.toNat + 3 + idx.toNat]'hlen_ar_idx = lit_k := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hlen_ar_idx, ← hae_k,
          List.getElem?_eq_getElem hbd_k]
        exact congrArg some (cone_getElem_congr hidx_k hidx_bd hbd_k).symm
      have hlit_ar : (ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat := by
        rw [List.getElem?_eq_getElem hlen_ar_idx, Option.getD_some, hlit_ar_val]
      have hl_in_cl : lit_k.toNat ∈ arenaClauseLits ar0 cr.toNat :=
        (cone_mem_arenaClauseLits_iff hsz_eq (by omega) _).mpr ⟨idx.toNat, hk_lt, hlit_ar⟩
      have hl_lt_h := hbW.hcone.hdense.witness.arena.lits_lt cr.toNat hcr_ref hng _ hl_in_cl
      have hl_lt_s : lit_k.toNat < 2 * h0.cur_vars.toNat := by rwa [hh.cur_vars] at hl_lt_h
      have hval_bd : lit_k.toNat < vs_k.values.length := hvals_k ▸ by omega
      have hval_bd64 := cone_sw64 lit_k ▸ hval_bd
      have hk1 : (idx + 1).toNat = idx.toNat + 1 := by unfold dimacsBound at hdb; bv_omega
      sym =>
      fsteps_nogrp
      · ftactic =>
          rw [hptrs.2.2.2.2.2.1]
          exact cone_occ_drop_garb_wp hFwdMark hb haCr haSz hsb_k hcr_ref0
            (hae_k ▸ hsz_eq) hcr3_al hmk fun hE vsE mE hsbE hmE =>
              hDrop hE nv_k cnt idx false aLimW vsE mE haLimW hsbE hmE
      · ftactic =>
          have hc_slt : (0#32 : BitVec 32).slt ((vs_k.values[lit_k.toNat]'hval_bd).signExtend 32) =
              false := ‹_›
          have hnot_pos : (0#32 : BitVec 32).slt
              ((vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32) = true → False := by
            rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
            exact Bool.eq_false_iff.mp hc_slt
          refine wp_join_group (ts := [i32, .bool, .bool, i32]) (fun (nv_u, lim_u, drop_u, cnt_u,
            ()) m_u => lim_u = false ∧ drop_u = false ∧ cnt.toNat ≤ cnt_u.toNat ∧ cnt_u.toNat ≤
              idx.toNat + 1 ∧ ∃ vs_u', ConeScanBase F0 F_cur h0 vs0 h vs_u' cv qi_l nvW ws0 ar0 cr
                nv_u.toNat sw_n cnt_u.toNat (idx.toNat + 1) ∧
              (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u) ?_ ?_
          · rintro _ ⟨nv_u, _, _, cnt_u, ⟨⟩⟩ m_u ⟨_, _, _, hc1, vs_u', hs_u', hmu'⟩
            sym =>
            fsteps_nogrp
            · ftactic => rw [hk1]; omega
            · ftactic => exact ⟨hk1 ▸ hk_lt, hk1 ▸ hc1, vs_u', hk1 ▸ hs_u', hmu'⟩
          intro Jn _; have hlv_eq : (lit_k >>> (1 : Nat)).toNat = lit_k.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          have hlv_lt : (lit_k >>> (1 : Nat)).toNat < h0.cur_vars.toNat := by omega
          have hlv_31 : (lit_k >>> (1 : Nat)).toNat < 2 ^ 31 := by unfold dimacsBound at hdb; omega
          have hlv_sh1 : ((lit_k >>> (1 : Nat)) <<< (1 : Nat)).toNat =
              2 * (lit_k >>> (1 : Nat)).toNat := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hfl_bd : (lit_k >>> (1 : Nat)).toNat < vs_k.flags.length := hfl_k ▸ by omega
          have hrep_bd : ((lit_k >>> (1 : Nat)) <<< (1 : Nat)).toNat < vs_k.repr.length := by
            rw [hlv_sh1, hrep_k]; omega
          have htm_bd : (lit_k >>> (1 : Nat)).toNat < vs_k.tarjan_mark.length := htm_k ▸ by omega
          have hfl_bd64 := cone_sw64 (lit_k >>> (1 : Nat)) ▸ hfl_bd
          have hrep_bd64 := cone_sw64 ((lit_k >>> (1 : Nat)) <<< (1 : Nat)) ▸ hrep_bd
          have htm_bd64 := cone_sw64 (lit_k >>> (1 : Nat)) ▸ htm_bd
          sym =>
          fsteps_nogrp
          · ftactic => exact hDrop0
          · ftactic => exact hDrop0
          · ftactic =>
              refine wp_join_group (ts := [i32, .bool, .bool]) (fun (nv_u, lim_u, drop_u, ()) m_u =>
                  lim_u = false ∧ drop_u = false ∧ nv_k.toNat ≤ nv_u.toNat ∧ ∃ ilv,
                    ilv < nv_u.toNat ∧ ∃ vs_u,
                      ConeSavedBase F0 F_cur h0 vs0 h vs_u cv qi_l nvW ws0 nv_u.toNat sw_n false ∧
                      vs_u.arena = ar0 ∧ vs_u.tmp_lits = vs_k.tmp_lits ∧
                      (∀ j < nv_k.toNat, vs_u.work_stk1[j]? = vs_k.work_stk1[j]?) ∧
                      (vs_u.work_stk1[ilv]?.getD 0#32).toNat = lit_k.toNat / 2 ∧
                      vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = BitVec.ofNat 32 (ilv + 1) ∧
                      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u ⋆ R) m_u) ?_ ?_
              · rintro _ ⟨nv_u, lim_u, drop_u, ⟨⟩⟩ m_u ⟨hlim_u, hdrop_u, hnvku, ilv, hilv,
                    vs_u, hs_u, haru, htmpu, hwku, hwlv, htlv, hmu⟩
                subst hlim_u hdrop_u
                have htm_u := cone_len_tmk hs_u.hlen; have htmp_u := cone_len_tmp hs_u.hlen
                have htm_u_bd : (lit_k >>> (1 : Nat)).toNat < vs_u.tarjan_mark.length :=
                  htm_u ▸ by omega
                have htm_u_bd64 := cone_sw64 (lit_k >>> (1 : Nat)) ▸ htm_u_bd
                have hcnt_bd : cnt.toNat < vs_u.tmp_lits.length := by rw [htmp_u]; omega
                have hcnt_bd64 := cone_sw64 cnt ▸ hcnt_bd
                have hmu_u := hmu; rw [cone_arrSet_unfold] at hmu_u
                have hscan := cone_occ_scan_tmp_step hb hs_k hs_u haru htmpu hwku hnvku
                  hk_lt hsz_cv hcnt_le hlit_ar hilv hwlv htlv hnd_cl hcr3_bd hsz_eq
                sym => fsteps_nogrp; ftactic =>
                rename_i m_u' pk_tmp hpk_tmp _ hm_u'; obtain ⟨hc1, hkh1, hs_u'⟩ := hscan
                let nl := (vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 - 1#32) <<< 1 |||
                  lit_k &&& 1#32
                let vs_u' : ArrVals := vs_u.set .tmp_lits (vs_u.tmp_lits.set cnt.toNat nl)
                have hpk_eq : pk_tmp = vs_u'.tmp_lits := by
                  have ht_bd : lit_k.toNat / 2 < vs_u.tarjan_mark.length := htm_u ▸ by omega
                  dsimp only [vs_u', ArrVals.set, nl, lit_k]
                  rw [hpk_tmp, List.getElem?_eq_getElem ht_bd, Option.getD_some]
                have hm_u'' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u' := by
                  rw [cone_arrSet_unfold, ← hpk_eq]; dsimp only [FullHdr.At, vs_u', ArrVals.set]
                  exact sep_cast hm_u' (by simp only [sep_assoc])
                simp only [show (1#32 : BitVec 32) = 1 from rfl] at hc1 hkh1 hs_u'
                rw [hk1] at hs_u'
                exact ⟨rfl, rfl, by rw [hc1]; omega, by rw [hc1]; omega, vs_u', hs_u', hm_u''⟩
              intro Ju _; sym =>
              fsteps_nogrp
              · ftactic =>
                  exact hDrop h nv_k cnt idx true (Arg.imm true) vs_k mk rfl hsb_k.toLimTrue hmk
              · ftactic =>
                  have ht_bd : lit_k.toNat / 2 < vs_k.tarjan_mark.length := htm_k ▸ (by omega)
                  have heq := cone_getElem_congr (cone_sw64 (lit_k >>> (1 : Nat))).symm
                    htm_bd htm_bd64
                  have hmiss : vs_k.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = 0#32 := by
                    rw [cone_tmk_get (ht_bd := ht_bd) (hlv_eq := hlv_eq) (htm_bd := htm_bd), heq]
                    assumption
                  have hnv_lt_mv : nv_k.toNat < kittenMaxVars h0.scratch_cap.toNat := by
                    have : ¬ aMvAlloc.val.toNat ≤ nv_k.toNat := ‹_›; omega
                  obtain ⟨h1280_lt, _, hnv1, hsb_p, _⟩ := cone_push_var_ok hb hmin hsb_k hnv_lt_mv
                    hlv_lt hmiss (Nat.lt_of_lt_of_le hqi_nv hsb_k.hsav_le)
                  have hws_bd : nv_k.toNat < vs_k.work_stk1.length := hws_k ▸ by omega
                  have hws_bd64 := cone_sw64 nv_k ▸ hws_bd
                  have hkimp_addr : pKimp + BitVec.setWidth 64 nv_k * 4#64 =
                      h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + nv_k.toNat)) := by
                    rw [hpKimp, hptrs.2.2.2.2.2.2.2.2.2.2.2]
                    exact cone_kImpPtr_add hL h0.scratch_buf hnv_lt_mv
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i _ pk_ws hpk_ws _ hm_w
                      dsimp only
                      rw [show pKimp + BitVec.setWidth 64 nv_k * 4 =
                        h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + nv_k.toNat)) from hkimp_addr]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i _ pk_k hpk_k _ _ m_p pk_tm hpk_tm _ hm_p
                          let vs_p : ArrVals :=
                            { vs_k with
                              work_stk1 := vs_k.work_stk1.set nv_k.toNat (lit_k >>> 1)
                              scratch_buf :=
                                vs_k.scratch_buf.set (1280 + nv_k.toNat) 0xFFFFFFFF#32
                              tarjan_mark :=
                                vs_k.tarjan_mark.set (lit_k >>> 1).toNat (nv_k + 1#32) }
                          have hm_p' : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_p ⋆ R) m_p := by
                            rw [cone_arrSet_unfold]; dsimp only [FullHdr.At, vs_p]
                            rw [Nat.add_comm 1280 nv_k.toNat, hlv_eq]; dsimp only [lit_k]
                            rw [← hpk_ws, ← hpk_k, ← hpk_tm]
                            exact sep_cast hm_p (by simp only [sep_assoc])
                          have hvs_p_tmk : vs_p.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 =
                              BitVec.ofNat 32 (nv_k.toNat + 1) := by
                            rw [← hlv_eq]; dsimp only [vs_p]
                            rw [List.getElem?_set_self (hlv_eq ▸ ht_bd), Option.getD_some]
                            unfold dimacsBound at hdb; bv_omega
                          have hws_new : (vs_p.work_stk1[nv_k.toNat]?.getD 0#32).toNat =
                              lit_k.toNat / 2 := by
                            rw [← hlv_eq, List.getElem?_set_self hws_bd, Option.getD_some]
                          simp only [show (1#32 : BitVec 32) = 1 from rfl] at hnv1 hsb_p
                          rw [haLimW]
                          have hnv_lt1 : nv_k.toNat < (nv_k + 1).toNat := by rw [hnv1]; omega
                          exact ⟨rfl, rfl, hnv1 ▸ le_of_lt (Nat.lt_succ_self _), nv_k.toNat,
                            hnv_lt1, vs_p, hsb_p, hae_k, rfl,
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
                  rw [haLimW]
                  exact ⟨rfl, rfl, le_refl _, ilv, hilv, vs_k, hsb_k, hae_k, rfl,
                    fun _ _ => rfl, hws_ilv, htm_ilv, hmk⟩
          · ftactic =>
              have hne0 : (vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32 ≠ 0#32 :=
                List.getElem?_eq_getElem hval_bd ▸ Option.getD_some ▸ ‹_›
              have h255 : vs0.values[lit_k.toNat]?.getD 0#8 = 0xFF#8 :=
                hve_k ▸ cone_neg_lt_not_one hne0 hnot_pos
                  (hsb_k.hcone.hdense.witness.vals_domain lit_k.toNat hl_lt_h)
              have hfal : vs0.values[(ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat]?.getD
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
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp pK : Val i64}
    {cr sz cv nvW ncW qi_l : BitVec 32} {sw_n : BitVec 64} {sw_ovf limW : Bool}
    {aSwMax aSwN : Arg Val i64} {aSwOvf aLimW : Arg Val .bool}
    {aCr aSz aMvAlloc aMvC aNvW : Arg Val i32}
    {vs0 vsW : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_drop : Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    {k_add : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax.val = h0.max_vars) (haSwN : aSwN.val = sw_n) (haSwOvf : aSwOvf.val = sw_ovf)
    (haCr : aCr.val = cr) (haSz : aSz.val = sz)
    (haMvAlloc : aMvAlloc.val.toNat = kittenMaxVars h0.scratch_cap.toNat)
    (haLimW : aLimW.val = limW) (haNvW : aNvW.val = nvW) (hlimW : limW = false)
    (hnd_cl : ((arenaClauseLits vsW.arena cr.toNat).map (· / 2)).Nodup)
    (hcr_ref0 : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vsW.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsW.arena cr.toNat)
    (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat)
    (hcr3_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ vsW.arena.length)
    (hqi_nv : qi_l.toNat < nvW.toNat)
    (hbW : ConeBase F0 F_cur h0 vs0 h vsW cv qi_l nvW.toNat sw_n false)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsW ⋆ R) m0)
    (hk_drop : ∀ (h' : FullHdr) nv' nc' lim' vs' m', nvW.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat sw_n lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_drop nv' nc' lim') m')
    (hk_add : ∀ (h' : FullHdr) swN' swOvf' nv' nc' lim' vs' m', nvW.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_add swN' swOvf' nv' nc' lim') m') :
    wp Γ Q X (coneOccClauseExpr hp h0.arena h0.values h0.flags h0.repr h0.tarjan_mark h0.tmp_lits
      h0.work_stk1 h0.shrink_stk pKimp pK aSwMax aSwN aSwOvf aCr aSz aMvAlloc aMvC
      ncW aLimW aNvW k_drop k_add) m0 := by
  let ws0 := vsW.work_stk1; let ar0 := vsW.arena; unfold coneOccClauseExpr
  refine wp_join_group (ts := [i32, .bool, .bool, i32, i32]) (fun (nvE, limE, dropE, cntE, idxE,
      ()) mE => ∃ hE vsE,
      ConeSavedBase F0 F_cur h0 vs0 hE vsE cv qi_l nvW ws0 nvE.toNat sw_n limE ∧
      (dropE = false → hE = h ∧ limE = false ∧
        ConeScanBase F0 F_cur h0 vs0 h vsE cv qi_l nvW ws0 ar0 cr
          nvE.toNat sw_n cntE.toNat idxE.toNat ∧ idxE.toNat = sz.toNat ∧
        cntE.toNat ≤ idxE.toNat) ∧
      (Eq (hE.At hp) ⋆ ArrSet hE sweepConeArrs vsE ⋆ R) mE) ?_
    (fun _ _ => cone_occ_scan_wp hFwdMark hb hmin hpKimp haCr haSz haMvAlloc haLimW haNvW hlimW
      hnd_cl hcr_ref0 hng hsz_eq hsz_cv hcr3_al hcr3_bd hqi_nv hbW hm0
      (fun hE nvE cntE idxE limE aL vsE mE haL hsE hmE => by
        sym => fsteps_nogrp; ftactic =>
        rw [haL]; exact ⟨hE, vsE, hsE, fun h => absurd h (by decide), hmE⟩)
      (fun nvE cntE idxE vsE mE hsbE hik_eq hcnt_le hmE => by
        sym => fsteps_nogrp; ftactic =>
        rw [haLimW]; exact ⟨h, vsE, hlimW.symm ▸ hsbE.toSaved,
          fun _ => ⟨rfl, hlimW, hsbE, hik_eq, hcnt_le⟩, hmE⟩))
  rintro _ ⟨nvE, limE, dropE, cntE, idxE, ⟨⟩⟩ mE ⟨hE, vsE, hsE, hndrop, hmE⟩
  have hsav_ge1 : 1 ≤ nvW.toNat := hbW.hcone.nv_ge1
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact cone_rollback_loop_wp haNvW rfl hb hmin hqi_nv hsav_ge1 hsE hmE
        fun vsR mR hsbR hmR => hk_drop hE nvW ncW limE vsR mR (le_refl _) hsbR.toConeBase hmR
  · ftactic =>
      obtain ⟨rfl, hlim_f, hsbE, hik_eq, _⟩ := hndrop (by cases dropE <;> simp at ‹_› ⊢)
      have hcnt_le_nv := cone_cnt_le_nv hsbE.hlts hsbE.hnd
      have hmv_ub := (kittenMaxVars_bounds hmin).2.1
      have hcnt28 : cntE.toNat < 2 ^ 28 := by have := hsE.hcone.nv_le_maxV; omega
      have hcnt_tmp : cntE.toNat ≤ vsE.tmp_lits.length := by
        have := hsE.hcone.nv_le_cv; have := hb.dense.cur_vars_le
        rw [cone_len_tmp hsE.hlen]; omega
      have hcr_refE : cr.toNat ∈ arenaClauseRefs vsE.arena h0.arena_len.toNat :=
        hsE.hcone.hrefs.symm ▸ hcr_ref0
      have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((vsE.tmp_lits.take cntE.toNat).map
          fun l => 2 * (vsE.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) := by
        refine cone_occ_clause_entails_filtered hsE.hcone.hhdr hsE.hcone.hdense hsE.hro.1 hcr_refE
          (hsbE.har.symm ▸ hng) fun l hl => ?_
        rw [hsbE.har] at hl
        rw [cone_mem_arenaClauseLits_iff hsz_eq hcr3_bd] at hl; obtain ⟨i, hi, rfl⟩ := hl
        have hbi : cr.toNat + 3 + i < ar0.length := by
          change cr.toNat + 3 + i < vsW.arena.length; omega
        simpa [ar0, List.getElem?_eq_getElem hbi, Option.getD_some] using hsbE.hcov i (hik_eq ▸ hi)
      refine cone_occ_add_clause_block_wp hAddImp hb hmin hpK haSwMax haSwN haSwOvf haCr rfl haNvW
        rfl rfl rfl hcr_ref0 hsbE.toSaved hqi_nv hsav_ge1 hcnt28 hcnt_tmp hsbE.hlts hent hlim_f hmE
        fun swN' swOvf' nv' nc' lim' vs' m' hsav_le' hb' hm' =>
          hk_add _ swN' swOvf' nv' nc' lim' vs' m' hsav_le' hb' hm'

private theorem cone_occ_watch_body_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp pK pWEnd : BitVec 64}
    {cv nv_w nc_w layerEnd lit : BitVec 32} {sw_n : BitVec 64} {sw_ovf lim_w : Bool}
    {aSwMax : Arg Val i64} {aMvAlloc aMvC : Arg Val i32}
    {pw p1 : BitVec 64} {qi_l : BitVec 32} {vs0 vs_w : ArrVals} {R : Mem 64 → Prop}
    {mw : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_cont k_add k_brk : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Val i64 →
      Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax.val = h0.max_vars)
    (haMvAlloc : aMvAlloc.val.toNat = kittenMaxVars h0.scratch_cap.toNat)
    (hlim_f : lim_w = false) (hp1_eq : p1 = pw + 1#64) (hp_lt : pw.toNat < pWEnd.toNat)
    (hp1_nat : p1.toNat = pw.toNat + 1) (hwEnd_ws : pWEnd.toNat ≤ vs0.watch_stk.length)
    (hslice : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat pw.toNat (pWEnd.toNat - pw.toNat))
    (hw0_occ : (vs0.watch_stk[pw.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32)
    (hqi_le : qi_l.toNat < layerEnd.toNat) (hnv_mono : layerEnd.toNat ≤ nv_w.toNat)
    (hb_w : ConeBase F0 F_cur h0 vs0 h vs_w cv qi_l nv_w.toNat sw_n false)
    (hmw : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw)
    (hCont : ∀ (h' : FullHdr) swN' swOvf' nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 2) (pWEnd.toNat - (pw.toNat + 2)) →
      pw.toNat + 2 ≤ pWEnd.toNat → ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_cont swN' swOvf' nv' nc' lim' (pw + 1#64 + 1#64)) m')
    (hAdd : ∀ (h' : FullHdr) swN' swOvf' nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 2) (pWEnd.toNat - (pw.toNat + 2)) →
      pw.toNat + 2 ≤ pWEnd.toNat → ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_add swN' swOvf' nv' nc' lim' (pw + 1#64 + 1#64)) m')
    (_hBrk : wp Γ Q X (k_brk sw_n sw_ovf nv_w nc_w lim_w p1) mw) :
    wp Γ Q X (coneOccWatchBodyExpr hp h0.arena h0.watch_stk h0.values h0.flags h0.repr
      h0.tarjan_mark h0.tmp_lits h0.work_stk1 h0.shrink_stk pKimp pK pWEnd aSwMax aMvAlloc aMvC
      sw_n sw_ovf nv_w nc_w lim_w p1 k_cont k_add k_brk) mw := by
  have hh := hb_w.hcone.hhdr; have hptrs := hh.ptrs
  subst hlim_f; rw [hp1_eq]; unfold coneOccWatchBodyExpr
  have hwstk_eq : vs_w.watch_stk = vs0.watch_stk := hb_w.hro.2.2.1
  have hp_wstk : pw.toNat < vs_w.watch_stk.length := by rw [hwstk_eq]; omega
  let w0 : BitVec 32 := vs_w.watch_stk[pw.toNat]'hp_wstk
  have hw0_s : vs0.watch_stk[pw.toNat]? = some w0 := hwstk_eq ▸ List.getElem?_eq_getElem hp_wstk
  have hw0_occ' : w0 &&& 2147483648#32 = 0#32 := by rwa [← Option.getD_some (a := w0), ← hw0_s]
  obtain ⟨cr, _, hcr_s, _, hcr_lt, hcr_and⟩ :=
    denseSlice_step_occ hslice (Nat.sub_pos_of_lt hp_lt) hw0_s hw0_occ'
  have hcr_ref0 := hcr_and.1
  have hcr_ref : cr.toNat ∈ arenaClauseRefs vs_w.arena h0.arena_len.toNat :=
    hb_w.hcone.hrefs.symm ▸ hcr_ref0
  have hslice2' : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena
      vs0.watch_stk lit.toNat (pw.toNat + 2) (pWEnd.toNat - (pw.toNat + 2)) := by
    have hs2 := hcr_and.2; rwa [Nat.sub_sub] at hs2
  sym => fsteps_nogrp; ftactic =>
  rw [hp1_eq] at hp1_nat; have hwcap := hb.dense.wcap_lt
  have hp1_lt : (pw + 1#64).toNat < pWEnd.toNat := hp1_nat ▸ by omega
  have hp1_wstk : (pw + 1#64).toNat < vs_w.watch_stk.length := hwstk_eq ▸ by omega
  have hp1_wstk_n : pw.toNat + 1 < vs_w.watch_stk.length := hp1_nat ▸ hp1_wstk
  have hcr_at : vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n = cr := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem hp1_wstk_n, hwstk_eq, hcr_s]
  have hp2_nat : (pw + 1#64 + 1#64).toNat = pw.toNat + 2 := by unfold dimacsBound at hwcap; bv_omega
  have ha_w : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs_w.arena := by
    rw [← hh.cur_vars, ← hh.arena_len]; exact hb_w.hcone.hdense.witness.arena
  have hwf := ha_w.refs_wf cr.toNat hcr_ref; have har_s := cone_len_ar hb_w.hlen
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
  rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_w) [.watch_stk, .arena]
    (by decide) sweepConeArrs_nodup (by decide)] at hmw
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hmw
  let hmw_pack : Unit → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_w ⋆ R) mw := fun () => by
    rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_w) [.watch_stk, .arena]
      (by decide) sweepConeArrs_nodup (by decide)]
    simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]; exact hmw
  let sz : BitVec 32 := vs_w.arena[cr.toNat + 2]'har_cr2_bd
  have hsz_core : sz.toNat = arenaClauseSize vs_w.arena cr.toNat := by
    unfold arenaClauseSize; rw [List.getElem?_eq_getElem har_cr2_bd, Option.getD_some]
  rw [← hptrs.2.2.2.2.2.2.1, ← hptrs.2.2.2.2.2.1]
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hCont h sw_n sw_ovf nv_w nc_w false vs_w mw hnv_mono hslice2' (by omega) hb_w
        (hmw_pack ())
  · ftactic =>
      exact hCont h sw_n sw_ovf nv_w nc_w false vs_w mw hnv_mono hslice2' (by omega) hb_w
        (hmw_pack ())
  · ftactic =>
      exact hCont h sw_n sw_ovf nv_w nc_w false vs_w mw hnv_mono hslice2' (by omega) hb_w
        (hmw_pack ())
  · ftactic =>
      have hgr0' : vs_w.arena[cr.toNat]'har_cr_bd &&&
          ((0x00080000#32 ||| 0x00400000#32) ||| 0x04000000#32) = 0#32 := by
        have hcr_n64 : (vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n).toNat < vs_w.arena.length :=
          hcr_at.symm ▸ har_cr_bd
        have hc0 : vs_w.arena[(vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n).toNat]'hcr_n64 &&&
            ((BitVec.ofNat 32 524288 ||| BitVec.ofNat 32 4194304) ||| BitVec.ofNat 32 67108864) =
            BitVec.ofNat 32 0 := ‹_›
        rwa [cone_getElem_congr (by rw [hcr_at]) hcr_n64 har_cr_bd] at hc0
      obtain ⟨hng, hcr3_bd, hsz_cv, hcr3_al⟩ :=
        cone_occ_hdr_ok har_cr_bd hb hh hb_w.hlen hb_w.hcone.hdense hcr_ref hsz_core hgr0'
      rw [hptrs.2.2.2.2.2.1]
      refine cone_occ_clause_wp hAddImp hFwdMark hb hmin hpKimp hpK haSwMax rfl rfl
        (by rw [hcr_at]; rfl) (by simp only [sz, hcr_at]; rfl) haMvAlloc rfl rfl rfl
        ((hh.arena_len ▸ hb_w.hcone.hdense.arena_nodup) cr.toNat hcr_ref hng) hcr_ref0 hng hsz_core
        hsz_cv hcr3_al hcr3_bd (Nat.lt_of_lt_of_le hqi_le hnv_mono) hb_w (hmw_pack ())
        (fun h' nv' nc' lim' vs' m' hnv'_le hb' hm' => hCont h' sw_n sw_ovf nv' nc' lim' vs' m'
          (Nat.le_trans hnv_mono hnv'_le) hslice2' (by omega) hb' hm')
        (fun h' swN' swOvf' nv' nc' lim' vs' m' hnv'_le hb' hm' => hAdd h' swN' swOvf' nv' nc' lim'
          vs' m' (Nat.le_trans hnv_mono hnv'_le) hslice2' (by omega) hb' hm')

/-! ## 4. Watch, Layer, & Exit Sub-Loop Expressions and WP Proofs -/

private theorem cone_k_elem_ptr (L : KittenLayout) (hL : L.Valid) (pScr : BitVec 64) (j : Nat)
    (_hj : j ≤ 32) :
    L.kPtr pScr + BitVec.ofNat 64 (4 * j) = pScr + BitVec.ofNat 64 (4 * (L.k6Base + j)) := by
  have := kittenLayout_mv32_toNat hL; have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *; grind

private theorem cone_qnext_elem_ptr {L : KittenLayout} {E : KittenSub} (hL : L.Valid)
    (_hE_cap : E.cap = L) (heff : E.effV ≤ L.maxV) (pScr : BitVec 64) {kmv nv : BitVec 32}
    (hkmv : kmv.toNat = E.effV) (hnv1 : 1 ≤ nv.toNat) (hnv_eff : nv.toNat ≤ E.effV) :
    L.kPtr pScr + BitVec.setWidth 64 (32#32 + 3#32 * kmv) * 4#64 + BitVec.setWidth 64 (nv - 1#32)
      * 4#64 = pScr + BitVec.ofNat 64 (4 * (L.k6Base + E.oQNext + (nv.toNat - 1))) := by
  have := kittenLayout_mv32_toNat hL; have := hL.2.1; have := kittenLayout_scr_lt hL
  unfold KittenLayout.kPtr KittenSub.oQNext dimacsBound KittenLayout.scrLen KittenLayout.k6Base
    KittenLayout.k6Fixed at *; grind

private def coneWatchLoopExpr
    (pH pVals pFl pRepr pTmk pTmp pWs pSwRefs pWstk pAr pKimp pK pWEnd : Val i64)
    (aSwMax : Arg Val i64) (aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart : Arg Val i32)
    (swN0 : Val i64) (swOvf0 : Val .bool) (nv0 nc0 : Val i32) (lim0 : Val .bool) (pOff : Val i64)
    (k_exit : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.group (fun _Js => Blocks.cons (fun pw : Tup Val [i64, .bool, i32, i32, .bool, i64] =>
    k_exit pw.fst pw.snd.fst pw.snd.snd.fst pw.snd.snd.snd.fst pw.snd.snd.snd.snd.fst)
    Blocks.nil) fun Jwe =>
  Expr.group (fun Jw => Blocks.cons (fun pw : Tup Val [i64, .bool, i32, i32, .bool, i64] =>
    Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
      (Arg.var pw.snd.snd.snd.snd.snd.fst, Arg.var pWEnd, ())) fun p30 =>
    Expr.jnz (Arg.var p30.fst)
     (Expr.jnz (Arg.var pw.snd.snd.snd.snd.fst)
       (eJ6 Jwe.fst pw.fst pw.snd.fst pw.snd.snd.fst pw.snd.snd.snd.fst
         (Arg.var pw.snd.snd.snd.snd.fst) pw.snd.snd.snd.snd.snd.fst)
       (Expr.let_ (Op.mk (.mul i64) (Arg.var pw.snd.snd.snd.snd.snd.fst, Arg.imm 4, ())) fun p32 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pWstk, Arg.var p32.fst, ())) fun p33 =>
        Expr.load i32 (Arg.var p33.fst) fun w0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pw.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun p1 =>
        Expr.group (fun _ => Blocks.cons (fun pn : Tup Val [i64, .bool, i32, i32, .bool, i64] =>
          eJ6 Jw.fst pn.fst pn.snd.fst pn.snd.snd.fst pn.snd.snd.snd.fst
            (Arg.var pn.snd.snd.snd.snd.fst) pn.snd.snd.snd.snd.snd.fst) Blocks.nil) fun Jc =>
        Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 2147483648, ())) fun p35 =>
        eIf32 .ne (Arg.var p35.fst) (Arg.imm 0)
         (coneBinWatchBodyExpr pH pVals pFl pRepr pTmk pTmp pWs pKimp pK w0 p1.fst
            aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart pw.snd.snd.fst pw.snd.snd.snd.fst
            pw.snd.snd.snd.snd.fst
            (fun nv' nc' lim' => eJ6 Jw.fst pw.fst pw.snd.fst nv' nc' (Arg.var lim') p1.fst)
            (fun nv' nc' lim' => eJ6 Jc.fst pw.fst pw.snd.fst nv' nc' (Arg.var lim') p1.fst)
            (fun nv' nc' => eJ6 Jwe.fst pw.fst pw.snd.fst nv' nc' (Arg.imm true) p1.fst))
         (coneOccWatchBodyExpr pH pAr pWstk pVals pFl pRepr pTmk pTmp pWs pSwRefs pKimp pK pWEnd
            aSwMax aMvAlloc aMvC pw.fst pw.snd.fst pw.snd.snd.fst pw.snd.snd.snd.fst
            pw.snd.snd.snd.snd.fst p1.fst
            (fun sN sO nv' nc' lim' p' => eJ6 Jw.fst sN sO nv' nc' (Arg.var lim') p')
            (fun sN sO nv' nc' lim' p' => eJ6 Jc.fst sN sO nv' nc' (Arg.var lim') p')
            (fun sN sO nv' nc' lim' p' => eJ6 Jwe.fst sN sO nv' nc' (Arg.var lim') p'))))
     (eJ6 Jwe.fst pw.fst pw.snd.fst pw.snd.snd.fst pw.snd.snd.snd.fst
       (Arg.var pw.snd.snd.snd.snd.fst) pw.snd.snd.snd.snd.snd.fst))
    Blocks.nil) fun Jw =>
  eJ6 Jw.fst swN0 swOvf0 nv0 nc0 (Arg.var lim0) pOff

private theorem cone_watch_loop_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_p : FullHdr} {hp pKimp pK pWEnd : BitVec 64}
    {cv qi_l curTmk layerEnd pol lit nv0 nc0 : BitVec 32} {swN0 pOff : BitVec 64}
    {swOvf0 lim0 : Bool}
    {aSwMax : Arg Val i64} {aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart : Arg Val i32}
    {vs0 vs_p : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_exit : Val i64 → Val .bool → Val i32 → Val i32 → Val .bool → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax.val = h0.max_vars)
    (haPol : aPol.val = pol) (haLit : aLit.val = lit) (haCv : aCv.val = cv)
    (haCurTmk : aCurTmk.val = curTmk)
    (haMvAlloc : aMvAlloc.val.toNat = kittenMaxVars h0.scratch_cap.toNat)
    (hpol : pol = 0#32 ∨ pol = 1#32) (hlit_def : lit = (cv <<< (1 : Nat)) ||| pol)
    (hqi_le : qi_l.toNat < layerEnd.toNat) (hle_nv0 : layerEnd.toNat ≤ nv0.toNat)
    (hcurTmk : curTmk = vs_p.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32)
    (hsb0 : ConeBase F0 F_cur h0 vs0 h_p vs_p cv qi_l nv0.toNat swN0 lim0)
    (hpOff_le : pOff.toNat ≤ pWEnd.toNat) (hwEnd_ws : pWEnd.toNat ≤ vs0.watch_stk.length)
    (hslice0 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat pOff.toNat (pWEnd.toNat - pOff.toNat))
    (hm : (Eq (h_p.At hp) ⋆ ArrSet h_p sweepConeArrs vs_p ⋆ R) m)
    (hExit : ∀ (h' : FullHdr) swN' swOvf' nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_exit swN' swOvf' nv' nc' lim') m') :
    wp Γ Q X (coneWatchLoopExpr hp h0.values h0.flags h0.repr h0.tarjan_mark h0.tmp_lits
      h0.work_stk1 h0.shrink_stk h0.watch_stk h0.arena pKimp pK pWEnd aSwMax aPol aLit aCv aCurTmk
      aMvAlloc aMvC aLayerStart swN0 swOvf0 nv0 nc0 lim0 pOff k_exit) m := by
  unfold coneWatchLoopExpr
  refine wp_join_group (ts := [i64, .bool, i32, i32, .bool, i64])
    (fun (swN', swOvf', nv', nc', lim', _, ()) m' => layerEnd.toNat ≤ nv'.toNat ∧
      ∃ h' vs', ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' ∧
        (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m')
    (fun _ ⟨swN', swOvf', nv', nc', lim', _, ⟨⟩⟩ m' ⟨hle, h', vs', hsb', hm'⟩ =>
      hExit h' swN' swOvf' nv' nc' lim' vs' m' hle hsb' hm') ?_
  intro Jwe hJwe
  let JwSt := BitVec 64 × Bool × BitVec 32 × BitVec 32 × Bool × BitVec 64
  let JwInv : JwSt → Mem 64 → Prop := fun st mw =>
    st.2.2.2.2.2.toNat ≤ pWEnd.toNat ∧ layerEnd.toNat ≤ st.2.2.1.toNat ∧
    DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
      lit.toNat st.2.2.2.2.2.toNat (pWEnd.toNat - st.2.2.2.2.2.toNat) ∧
    ∃ h_w vs_w, ConeBase F0 F_cur h0 vs0 h_w vs_w cv qi_l st.2.2.1.toNat st.1 st.2.2.2.2.1 ∧
      (Eq (h_w.At hp) ⋆ ArrSet h_w sweepConeArrs vs_w ⋆ R) mw
  refine wp_while_record_mem
    (fun s : JwSt => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
    (fun st => pWEnd.toNat - st.2.2.2.2.2.toNat) JwInv ?_ ?_
  · exact fun Jw hJw => hJw (swN0, swOvf0, nv0, nc0, lim0, pOff) m
      ⟨hpOff_le, hle_nv0, hslice0, h_p, vs_p, hsb0, hm⟩
  rintro Jw ⟨swN_w, swOvf_w, nv_w, nc_w, lim_w, pw⟩ mw
    ⟨hpw_le, hle_nv_w, hslice_w, h_w, vs_w, hcb_w, hmw⟩ ih_w
  dsimp only; sym =>
  fsteps_nogrp
  · ftactic => exact ⟨hle_nv_w, h_w, vs_w, hcb_w, hmw⟩
  · ftactic =>
      have hpw_lt : pw.toNat < pWEnd.toNat := ‹_›; have hlim_f : lim_w = false := ‹_›
      subst hlim_f
      have hh_w := hcb_w.hcone.hhdr; have hptrs_w := hh_w.ptrs
      have hwstk_eq : vs_w.watch_stk = vs0.watch_stk := hcb_w.hro.2.2.1
      have hpw_ws : pw.toNat < vs_w.watch_stk.length := by rw [hwstk_eq]; omega
      have hmw_sep := hmw; rw [cone_arrSet_unfold] at hmw_sep; have hpw_bd64 := hpw_ws
      rw [← hptrs_w.2.2.2.2.2.2.1]
      sym => fsteps_nogrp; ftactic =>
      rw [hptrs_w.2.2.2.2.2.2.1]
      have hwcap := hb.dense.wcap_lt; have hws_l := cone_len_wstk hlen0
      unfold dimacsBound at hwcap
      let p1 := pw + 1#64; have hp1_nat : p1.toNat = pw.toNat + 1 := by dsimp only [p1]; bv_omega
      have hdec1 : pWEnd.toNat - p1.toNat < pWEnd.toNat - pw.toNat := by omega
      have hp2 : (pw + 1#64 + 1#64).toNat = pw.toNat + 2 := by bv_omega
      refine wp_join_group (ts := [i64, .bool, i32, i32, .bool, i64])
        (fun (sN', sO', nv', nc', lim', p', ()) m' =>
          pw.toNat < p'.toNat ∧ JwInv (sN', sO', nv', nc', lim', p') m')
        (fun _ ⟨sN', sO', nv', nc', lim', p', ⟨⟩⟩ m' ⟨_, hinv'⟩ =>
          ih_w (sN', sO', nv', nc', lim', p') m' (by have := hinv'.1; dsimp only; omega) hinv') ?_
      intro Jc hJc
      have hcurTmk_w : curTmk = vs_w.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
        rw [hcb_w.htmk, ← hsb0.htmk, ← hcurTmk]
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hw0_s : vs0.watch_stk[pw.toNat]? = some (vs_w.watch_stk[pw.toNat]'hpw_ws) :=
            hwstk_eq ▸ List.getElem?_eq_getElem hpw_ws
          have hw0_bin : (vs_w.watch_stk[pw.toNat]'hpw_ws &&& 0x80000000#32) ≠ 0#32 := ‹_›
          refine cone_bin_watch_body_wp hAddImp hb hmin rfl rfl rfl rfl rfl rfl rfl hpKimp hpK
            haPol haLit haCv haCurTmk haMvAlloc rfl rfl hpw_lt hslice_w hw0_s hw0_bin hlit_def hpol
            hqi_le hle_nv_w hcurTmk_w hcb_w hmw
            (fun {vs1 nv1 nc1 lim1 m1} hle1 hsl1 hp1_le hcb1 hm1 =>
              ih_w (swN_w, swOvf_w, nv1, nc1, lim1, p1) m1 hdec1
                ⟨by dsimp only; rw [hp1_nat]; exact hp1_le, hle1,
                 by dsimp only; rw [hp1_nat]; exact hsl1, h_w, vs1, hcb1, hm1⟩)
            (fun {vs1 nv1 nc1 lim1 m1} hle1 hsl1 hp1_le hcb1 hm1 =>
              hJc (swN_w, swOvf_w, nv1, nc1, lim1, p1, ()) m1
                ⟨by omega, by dsimp only; rw [hp1_nat]; exact hp1_le, hle1,
                 by dsimp only; rw [hp1_nat]; exact hsl1, h_w, vs1, hcb1, hm1⟩)
            (hJwe (swN_w, swOvf_w, nv_w, nc_w, true, p1, ()) mw
              ⟨hle_nv_w, h_w, vs_w, hcb_w.toLimTrue, hmw⟩)
      · ftactic =>
          have hw0_occ : (vs0.watch_stk[pw.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
            rw [← hwstk_eq, List.getElem?_eq_getElem hpw_ws, Option.getD_some]; assumption
          refine cone_occ_watch_body_wp hAddImp hFwdMark hb hmin hpKimp hpK haSwMax haMvAlloc rfl
            rfl hpw_lt hp1_nat hwEnd_ws hslice_w hw0_occ hqi_le hle_nv_w hcb_w hmw
            (fun h' sN' sO' nv' nc' lim' vs' m' hle' hsl2 hp2_le hcb' hm' =>
              ih_w (sN', sO', nv', nc', lim', pw + 1#64 + 1#64) m' (by dsimp only; rw [hp2]; omega)
                ⟨by rw [hp2]; exact hp2_le, hle', by rw [hp2]; exact hsl2, h', vs', hcb', hm'⟩)
            (fun h' sN' sO' nv' nc' lim' vs' m' hle' hsl2 hp2_le hcb' hm' =>
              hJc (sN', sO', nv', nc', lim', pw + 1#64 + 1#64, ()) m'
                ⟨by rw [hp2]; omega, by rw [hp2]; exact hp2_le, hle',
                 by rw [hp2]; exact hsl2, h', vs', hcb', hm'⟩)
            (hJwe (swN_w, swOvf_w, nv_w, nc_w, false, p1, ()) mw ⟨hle_nv_w, h_w, vs_w, hcb_w, hmw⟩)
  · ftactic => exact ⟨hle_nv_w, h_w, vs_w, hcb_w, hmw⟩

private def coneLayerLoopExpr
    (pH pVals pFl pRepr pTmk pTmp pWs pSwRefs pWvec pWstk pAr pKimp pK : Val i64)
    (aSwMax : Arg Val i64) (aMvAlloc aMvC aLayerStart : Arg Val i32)
    (mcC layerEnd : Val i32) (swN0 : Val i64) (swOvf0 : Val .bool) (nv0 nc0 qi0 : Val i32)
    (lim0 : Val .bool)
    (k_done : Val i64 → Val .bool → Val i32 → Val i32 → Val i32 → Val .bool →
      Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun Jll => Blocks.cons (fun pl : Tup Val [i64, .bool, i32, i32, i32, .bool] =>
    eIf32 .ult (Arg.var pl.snd.snd.snd.snd.fst) (Arg.var layerEnd)
     (Expr.jnz (Arg.var pl.snd.snd.snd.snd.snd.fst)
       (k_done pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst pl.snd.snd.snd.snd.fst
         pl.snd.snd.snd.snd.snd.fst)
       (eIf32 .ult (Arg.var pl.snd.snd.snd.fst) (Arg.var mcC)
         (eLd32 pWs (Arg.var pl.snd.snd.snd.snd.fst) fun cv =>
          eLd32 pTmk (Arg.var cv) fun tmk0 =>
          Expr.let_ (Op.mk (.sub i32) (Arg.var tmk0, Arg.imm 1, ())) fun curTmk =>
          Expr.let_ (Op.mk (.add i32) (Arg.var pl.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun qi1 =>
          Expr.group (fun Jpol => Blocks.cons
            (fun pp : Tup Val [i64, .bool, i32, i32, .bool, i32] =>
            eIf32 .ult (Arg.var pp.snd.snd.snd.snd.snd.fst) (Arg.imm 2)
             (Expr.jnz (Arg.var pp.snd.snd.snd.snd.fst)
               (Expr.jump Jll.fst (Arg.var pp.fst, Arg.var pp.snd.fst, Arg.var pp.snd.snd.fst,
                 Arg.var pp.snd.snd.snd.fst, Arg.var qi1.fst, Arg.var pp.snd.snd.snd.snd.fst, ()))
               (Expr.let_ (Op.mk (.shl i32) (Arg.var cv, Arg.imm 1, ())) fun p13 =>
                Expr.let_ (Op.mk (.or i32) (Arg.var p13.fst,
                  Arg.var pp.snd.snd.snd.snd.snd.fst, ())) fun lit =>
                eWvec0 pWvec lit.fst fun wOff => eWvec1 pWvec lit.fst fun wSz =>
                Expr.let_ (Op.mk (.add i64) (Arg.var wOff, Arg.var wSz, ())) fun wEnd =>
                coneWatchLoopExpr pH pVals pFl pRepr pTmk pTmp pWs pSwRefs pWstk pAr pKimp pK
                  wEnd.fst aSwMax (Arg.var pp.snd.snd.snd.snd.snd.fst) (Arg.var lit.fst)
                  (Arg.var cv) (Arg.var curTmk.fst) aMvAlloc aMvC aLayerStart
                  pp.fst pp.snd.fst pp.snd.snd.fst pp.snd.snd.snd.fst pp.snd.snd.snd.snd.fst wOff
                  (fun sN' sO' nv' nc' lim' =>
                    Expr.let_ (Op.mk (.add i32)
                      (Arg.var pp.snd.snd.snd.snd.snd.fst, Arg.imm 1, ())) fun pol1 =>
                    Expr.jump Jpol.fst (Arg.var sN', Arg.var sO', Arg.var nv', Arg.var nc',
                      Arg.var lim', Arg.var pol1.fst, ()))))
             (Expr.jump Jll.fst (Arg.var pp.fst, Arg.var pp.snd.fst, Arg.var pp.snd.snd.fst,
               Arg.var pp.snd.snd.snd.fst, Arg.var qi1.fst, Arg.var pp.snd.snd.snd.snd.fst, ())))
            Blocks.nil) fun Jpol =>
          Expr.jump Jpol.fst (Arg.var pl.fst, Arg.var pl.snd.fst, Arg.var pl.snd.snd.fst,
            Arg.var pl.snd.snd.snd.fst, Arg.var pl.snd.snd.snd.snd.snd.fst, Arg.imm 0, ()))
         (k_done pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst pl.snd.snd.snd.snd.fst
           pl.snd.snd.snd.snd.snd.fst)))
     (k_done pl.fst pl.snd.fst pl.snd.snd.fst pl.snd.snd.snd.fst pl.snd.snd.snd.snd.fst
       pl.snd.snd.snd.snd.snd.fst)) Blocks.nil) fun Jll =>
  Expr.jump Jll.fst (Arg.var swN0, Arg.var swOvf0, Arg.var nv0, Arg.var nc0, Arg.var qi0,
    Arg.var lim0, ())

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
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_in : FullHdr} {hp pKimp pK : BitVec 64}
    {mcC layerStart nv0 nc0 : BitVec 32} {swN0 : BitVec 64} {swOvf0 lim0 : Bool}
    {aSwMax : Arg Val i64} {aMvAlloc aMvC aLayerStart : Arg Val i32}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Val i64 → Val .bool → Val i32 → Val i32 → Val i32 → Val .bool →
      Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hdw : DenseWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax.val = h0.max_vars)
    (haMvAlloc : aMvAlloc.val.toNat = kittenMaxVars h0.scratch_cap.toNat)
    (hqi_nv : layerStart.toNat ≤ nv0.toNat)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs) (hgu : ConeGuOk h0 vs0 vs)
    (hsw : ConeSwRefsOk h0 vs0 vs swN0) (hcone : ConeInv F0 F_cur h0 vs0 h_in vs nv0.toNat lim0)
    (hm : (Eq (h_in.At hp) ⋆ ArrSet h_in sweepConeArrs vs ⋆ R) m)
    (hDone : ∀ (h' : FullHdr) swN' swOvf' nv' nc' qi' lim' vs' m',
      qi'.toNat ≤ nv'.toNat → ArrLensOk h0 sweepConeArrs vs' → ConeRoEq vs0 vs' →
      ConeGuOk h0 vs0 vs' → ConeSwRefsOk h0 vs0 vs' swN' →
      ConeInv F0 F_cur h0 vs0 h' vs' nv'.toNat lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      wp Γ Q X (k_done swN' swOvf' nv' nc' qi' lim') m') :
    wp Γ Q X (coneLayerLoopExpr hp h0.values h0.flags h0.repr h0.tarjan_mark h0.tmp_lits
      h0.work_stk1 h0.shrink_stk h0.watch_vec h0.watch_stk h0.arena pKimp pK aSwMax aMvAlloc aMvC
      aLayerStart mcC nv0 swN0 swOvf0 nv0 nc0 layerStart lim0 k_done) m := by
  unfold coneLayerLoopExpr; let layerEnd := nv0
  let JllSt := BitVec 64 × Bool × BitVec 32 × BitVec 32 × BitVec 32 × Bool
  let JllInv : JllSt → Mem 64 → Prop := fun st ml =>
    st.2.2.2.2.1.toNat ≤ layerEnd.toNat ∧ layerEnd.toNat ≤ st.2.2.1.toNat ∧
    ∃ h_l vs_l, ArrLensOk h0 sweepConeArrs vs_l ∧ ConeRoEq vs0 vs_l ∧ ConeGuOk h0 vs0 vs_l ∧
      ConeSwRefsOk h0 vs0 vs_l st.1 ∧ ConeInv F0 F_cur h0 vs0 h_l vs_l st.2.2.1.toNat st.2.2.2.2.2 ∧
      (Eq (h_l.At hp) ⋆ ArrSet h_l sweepConeArrs vs_l ⋆ R) ml
  refine wp_while_record_mem
    (fun s : JllSt => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
    (fun st => layerEnd.toNat - st.2.2.2.2.1.toNat) JllInv ?_ ?_
  · exact fun Jll hJll => hJll (swN0, swOvf0, nv0, nc0, layerStart, lim0) m
      ⟨hqi_nv, Nat.le_refl _, h_in, vs, hlen, hro, hgu, hsw, hcone, hm⟩
  rintro Jll ⟨swN_l, swOvf_l, nv_l, nc_l, qi_l, lim_l⟩ ml
    ⟨hqi_l_le, hle_nv_l, h_l, vs_l, hlen_l, hro_l, hgu_l, hsw_l, hcone_l, hml⟩ ih_l
  dsimp only; have hh_l := hcone_l.hhdr; have hptrs_l := hh_l.ptrs
  have hml_sep := hml; rw [cone_arrSet_unfold] at hml_sep
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hDone h_l swN_l swOvf_l nv_l nc_l qi_l lim_l vs_l ml
        (Nat.le_trans hqi_l_le hle_nv_l) hlen_l hro_l hgu_l hsw_l hcone_l hml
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
      have hcb_l : ConeBase F0 F_cur h0 vs0 h_l vs_l cv qi_l nv_l.toNat swN_l lim_l :=
        ⟨hlen_l, hro_l, hgu_l, hsw_l, hcone_l, hcv_tmk, by rw [hcv_def]⟩
      rw [← hptrs_l.2.2.2.2.2.2.2.2.1, ← hptrs_l.2.2.2.2.2.2.2.2.2.1]
      sym => fsteps_nogrp; ftactic =>
      rw [hptrs_l.2.2.2.2.2.2.2.2.1, hptrs_l.2.2.2.2.2.2.2.2.2.1]
      rename_i curTmk_r _
      let JpolSt := BitVec 64 × Bool × BitVec 32 × BitVec 32 × Bool × BitVec 32
      let JpolInv : JpolSt → Mem 64 → Prop := fun st mp => st.2.2.2.2.2.toNat ≤ 2 ∧
        layerEnd.toNat ≤ st.2.2.1.toNat ∧ ∃ h_p vs_p,
          ConeBase F0 F_cur h0 vs0 h_p vs_p cv qi_l st.2.2.1.toNat st.1 st.2.2.2.2.1 ∧
          (Eq (h_p.At hp) ⋆ ArrSet h_p sweepConeArrs vs_p ⋆ R) mp
      refine wp_while_record_mem
        (fun s : JpolSt => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
        (fun st => 2 - st.2.2.2.2.2.toNat) JpolInv ?_ ?_
      · exact fun Jpol hJpol => hJpol (swN_l, swOvf_l, nv_l, nc_l, lim_l, 0#32) ml
          ⟨by dsimp only; decide, hle_nv_l, h_l, vs_l, hcb_l, hml⟩
      rintro Jpol ⟨swN_p, swOvf_p, nv_p, nc_p, lim_p, pol⟩ mp
        ⟨hpol_le, hle_nv_p, h_p, vs_p, hcb_p, hmp⟩ ih_p
      dsimp only; have hh_p := hcb_p.hcone.hhdr; have hptrs_p := hh_p.ptrs
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact ih_l (swN_p, swOvf_p, nv_p, nc_p, qi_l + 1, lim_p) mp hqi_dec
            ⟨hqi_l1_le, hle_nv_p, h_p, vs_p, hcb_p.hlen, hcb_p.hro, hcb_p.hgu, hcb_p.hsw,
             hcb_p.hcone, hmp⟩
      · ftactic =>
          have hpol_lt2 : pol.toNat < 2 := ‹_›
          have hpol_01 : pol = 0#32 ∨ pol = 1#32 :=
            (by omega : pol.toNat = 0 ∨ pol.toNat = 1).elim
              (fun h => Or.inl (BitVec.eq_of_toNat_eq h))
              (fun h => Or.inr (BitVec.eq_of_toNat_eq h))
          let lit := (cv <<< (1 : Nat)) ||| pol
          have hcv_lt : cv.toNat < h0.cur_vars.toNat := hcv_def ▸ hfwd.1
          have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat := by
            have hcv_31 : cv.toNat < 2 ^ 31 := by
              have := hb.dense.cur_vars_le; have := hb.dense.max_vars_lt
              unfold dimacsBound at *; omega
            dsimp only [lit]; rw [cone_bv32_shl1_or_pol cv pol hcv_31 hpol_lt2]; omega
          have hlit_shl : (BitVec.setWidth 64 lit <<< 1).toNat = 2 * lit.toNat := by
            rw [BitVec.toNat_shiftLeft, cone_sw64]; simp; omega
          have hlit_shl1 : (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat = 2 * lit.toNat + 1 := by
            rw [BitVec.toNat_add, hlit_shl]; simp; omega
          have hwvec_eq : vs_p.watch_vec = vs0.watch_vec := hcb_p.hro.2.1
          have hwv_len := hlen0 .watch_vec (by decide); dsimp only [expectedArrLen] at hwv_len
          have hwv0_bd : (BitVec.setWidth 64 lit <<< 1).toNat < vs_p.watch_vec.length :=
            hlit_shl ▸ hwvec_eq ▸ hwv_len ▸ by have := hb.dense.cur_vars_le; omega
          have hwv1_bd : (BitVec.setWidth 64 lit <<< 1 + 1#64).toNat < vs_p.watch_vec.length :=
            hlit_shl1 ▸ hwvec_eq ▸ hwv_len ▸ by have := hb.dense.cur_vars_le; omega
          have hmp_sep := hmp; rw [cone_arrSet_unfold] at hmp_sep
          rw [← hptrs_p.2.2.2.1]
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
          refine cone_watch_loop_wp hAddImp hFwdMark hb hmin hlen0 hpKimp hpK haSwMax
            (pol := pol) (lit := lit) (cv := cv) (curTmk := tm0 - 1#32) ?_ ?_ ?_ ?_ haMvAlloc
            hpol_01 ?_ hqi_lt_l hle_nv_p hcurTmk_eq hcb_p ?_ ?_ ?_ hmp ?_ <;> try rfl
          · dsimp only; rw [hwOff_p, hwSz_p]; exact hwf.2.2.2.1
          · dsimp only; rw [hwOff_p, hwSz_p]; exact hwf.2.2.2.2.2.1
          · dsimp only; rw [hwOff_p, hwSz_p, hwf.2.2.2.2.1, hwf.1]; exact hdw.slices _ hlit_lt
          · intro h' sN' sO' nv' nc' lim' vs' m' hle' hcb' hm'
            sym => fsteps_nogrp; ftactic =>
            exact ih_p (sN', sO', nv', nc', lim', pol + 1#32) m' (by dsimp only; bv_omega)
              ⟨(by dsimp only; bv_omega), hle', h', vs', hcb', hm'⟩
      · ftactic =>
          exact ih_l (swN_p, swOvf_p, nv_p, nc_p, qi_l + 1, lim_p) mp hqi_dec
            ⟨hqi_l1_le, hle_nv_p, h_p, vs_p, hcb_p.hlen, hcb_p.hro, hcb_p.hgu, hcb_p.hsw,
             hcb_p.hcone, hmp⟩
  all_goals ftactic =>
    exact hDone h_l swN_l swOvf_l nv_l nc_l qi_l lim_l vs_l ml
      (Nat.le_trans hqi_l_le hle_nv_l) hlen_l hro_l hgu_l hsw_l hcone_l hml

/-! ## 5. Exit Sub-Blocks (`gu[4]`, Shrink `n_imp`, `PH_SWEPT` Cleanup) & `Jd` Loop -/

private def coneExitGu4Expr (pGu : Val i64) (k_done : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eLdS32 pGu (Arg.imm 5) fun mivEnd =>
  Expr.let_ (Op.mk (.shl i32) (Arg.var mivEnd, Arg.imm 1, ())) fun needLits =>
  eLdS32 pGu (Arg.imm 4) fun ksz0 =>
  Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [i32] => k_done) Blocks.nil) fun Jg =>
  eIf32 .ult (Arg.var ksz0) (Arg.var needLits.fst)
    (Expr.group (fun _ => Blocks.cons (fun pk : Tup Val [i32] =>
      Expr.group (fun Jw => Blocks.cons (fun pw : Tup Val [i32] =>
        Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] =>
          ePtrS32 pGu (Arg.imm 4) fun pg4 =>
          Expr.store (Arg.var pw.fst) (Arg.var pg4) (Expr.jump Jg.fst (Arg.var pw.fst, ())))
          Blocks.nil) fun JwExit =>
        eIf32 .ult (Arg.var pw.fst) (Arg.var needLits.fst)
          (eIf32 .ult (Arg.var pw.fst) (Arg.imm 2147483648)
            (Expr.let_ (Op.mk (.shl i32) (Arg.var pw.fst, Arg.imm 1, ())) fun pw2 =>
             Expr.jump Jw.fst (Arg.var pw2.fst, ()))
            (Expr.jump JwExit.fst ()))
          (Expr.jump JwExit.fst ())) Blocks.nil) fun Jw =>
      Expr.jump Jw.fst (Arg.var pk.fst, ())) Blocks.nil) fun Jk =>
     eIf32 .eq (Arg.var ksz0) (Arg.imm 0)
       (Expr.jump Jk.fst (Arg.imm 4, ()))
       (Expr.jump Jk.fst (Arg.var ksz0, ())))
    (Expr.jump Jg.fst (Arg.var ksz0, ()))

private theorem cone_exit_gu4_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {vs0 vs : ArrVals} {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k_done : Expr Val Cont [i64]}
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hgu : ConeGuOk h0 vs0 vs) (hsw : ConeSwRefsOk h0 vs0 vs sw_n)
    (hcone : ConeInv F0 F_cur h0 vs0 h vs nv lim)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hDone : ∀ vs' m', ArrLensOk h0 sweepConeArrs vs' → ConeRoEq vs0 vs' → ConeGuOk h0 vs0 vs' →
      ConeSwRefsOk h0 vs0 vs' sw_n → ConeInv F0 F_cur h0 vs0 h vs' nv lim →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' → wp Γ Q X k_done m') :
    wp Γ Q X (coneExitGu4Expr h0.glue_used k_done) m := by
  have hh := hcone.hhdr; have hptrs := hh.ptrs
  have hgu_len := cone_len_gu hlen
  have h5_bd : 5 < vs.glue_used.length := by omega
  have h4_bd : 4 < vs.glue_used.length := by omega
  rw [ArrSet.extract (a := .glue_used) (by decide : .glue_used ∈ sweepConeArrs)] at hm
  dsimp only [arrAtom] at hm
  simp only [sep_assoc] at hm
  rw [← hptrs.2.2.2.2.2.2.2.2.2.2.1]; unfold coneExitGu4Expr
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (_, ()) m' => ∃ vs',
    ArrLensOk h0 sweepConeArrs vs' ∧ ConeRoEq vs0 vs' ∧ ConeGuOk h0 vs0 vs' ∧
    ConeSwRefsOk h0 vs0 vs' sw_n ∧ ConeInv F0 F_cur h0 vs0 h vs' nv lim ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m')
    (fun _ ⟨_, ⟨⟩⟩ m' ⟨vs', hl', hr', hg', hs', hc', hm'⟩ =>
      hDone vs' m' hl' hr' hg' hs' hc' hm') ?_
  intro Jg hJg
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_join_group (ts := [i32]) (fun (k, ()) m1 => 1 ≤ k.toNat ∧ m = m1) ?_
        (fun _ _ => by sym => fsteps_nogrp <;> ftactic =>
          first | exact rfl | exact ⟨by decide, rfl⟩ |
            exact ⟨(by
              have hne : vs.glue_used[4]'h4_bd ≠ 0#32 := ‹_›
              have hnz : (vs.glue_used[4]'h4_bd).toNat ≠ 0 := fun h0 =>
                hne (BitVec.eq_of_toNat_eq h0)
              omega), rfl⟩)
      rintro _ ⟨k0, ⟨⟩⟩ m1 ⟨hk0_pos, rfl⟩
      refine wp_loop_inv (ts := [i32]) (fun (kw, ()) mw => 1 ≤ kw.toNat ∧ m = mw)
        (fun (kw, ()) _ => 0x80000000 - kw.toNat)
        (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨hk0_pos, rfl⟩) ?_
      rintro Jw ⟨kw, ⟨⟩⟩ mw ⟨hkw_pos, rfl⟩ ih
      refine wp_join0 (fun m2 => m = m2) (fun _ m2 hm2 => by
        subst hm2; sym => fsteps_nogrp; ftactic =>
        rename_i m3 pk_g hpk_g _ hm3_raw
        let gu' := vs.glue_used.set 4 kw
        let vs' := vs.set .glue_used gu'
        have hlen' : ArrLensOk h0 sweepConeArrs vs' :=
          arrLensOk_set hlen .glue_used gu' ((List.length_set).trans hgu_len)
        have hro' : ConeRoEq vs0 vs' := coneRoEq_set hro .glue_used (by decide)
          ⟨by decide, by decide, by decide, by decide⟩ gu'
        have hgu33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? :=
          List.getElem?_set_ne (by decide)
        have hgu35 : gu'[swpGuImported]? = vs.glue_used[swpGuImported]? :=
          List.getElem?_set_ne (by decide)
        have hgu' : ConeGuOk h0 vs0 vs' :=
          ⟨(List.length_set).trans hgu_len,
           fun i hi h0' h1 h2 h3 h4 h5 h33 h35 => by
             dsimp only [vs', ArrVals.set, gu']
             rw [List.getElem?_set_ne (Ne.symm h4)]
             exact hgu.gu_other i hi h0' h1 h2 h3 h4 h5 h33 h35,
           by dsimp only [vs', ArrVals.set]; rw [hgu33]; exact hgu.hwm_clean,
           by dsimp only [vs', ArrVals.set]; rw [hgu33, hgu35]; exact hgu.hwm_ge⟩
        have hdense' : SweepDenseInvW F0 F_cur h vs' :=
          sweepDenseInvW_congr hcone.hdense rfl rfl rfl rfl hcone.hdense.cur_level_zero rfl
            hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hcone.hdense.lit_marks_clear
        have hcone' : ConeInv F0 F_cur h0 vs0 h vs' nv lim :=
          { hcone with
            hdense := hdense'
            nimp_le_maxV := by dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.nimp_le_maxV
            nimp_le_cv := by dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.nimp_le_cv
            k_inv := by dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.k_inv
            k_bdd := by dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.k_bdd
            k_trl_bdd := by dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.k_trl_bdd
            kimp_ok := fun i hi => by
              dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.kimp_ok i hi
            kext_lt := fun ki hki => by
              dsimp only [vs', ArrVals.set] at hki ⊢; rw [hgu35] at hki; exact hcone.kext_lt ki hki
            kext_nodup := fun a ha b hb' hab => by
              dsimp only [vs', ArrVals.set] at ha hb' ⊢; rw [hgu35] at ha hb'
              exact hcone.kext_nodup a ha b hb' hab
            kimp_live := fun hlf => by
              dsimp only [vs', ArrVals.set]; rw [hgu35]; exact hcone.kimp_live hlf }
        have hm3 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m3 := by
          have hrest :
              ArrSet h (sweepConeArrs.erase .glue_used) vs' =
              ArrSet h (sweepConeArrs.erase .glue_used) vs :=
            ArrSet.congr_vals fun a ha => by
              cases a <;> first | exact absurd ha (by decide) | rfl
          rw [ArrSet.extract (h := h) (a := .glue_used)
            (by decide : .glue_used ∈ sweepConeArrs), hrest]
          simp only [arrAtom, show vs'.glue_used = gu' from rfl]
          dsimp only [FullHdr.At, gu']; rw [← hpk_g]
          exact sep_cast hm3_raw (by ac_rfl)
        exact ⟨vs', hlen', hro', hgu', ⟨hsw.le_max, hsw.mem_refs⟩, hcone', hm3⟩) ?_
      intro JwExit hJwExit
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : kw.toNat < 2147483648 := ‹_›
          have hsh : (kw <<< (1 : Nat)).toNat = 2 * kw.toNat := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
              Nat.mod_eq_of_lt (by omega)]; omega
          rw [hsh]; omega
      · ftactic =>
          have hlt : kw.toNat < 2147483648 := ‹_›
          have hsh : (kw <<< (1 : Nat)).toNat = 2 * kw.toNat := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
              Nat.mod_eq_of_lt (by omega)]; omega
          exact ⟨by rw [hsh]; omega, rfl⟩
      · ftactic => rfl
      · ftactic => rfl
  · ftactic =>
      refine ⟨vs, hlen, hro, hgu, hsw, hcone, ?_⟩
      rw [ArrSet.extract (a := .glue_used) (by decide : .glue_used ∈ sweepConeArrs)]
      dsimp only [arrAtom]; exact sep_cast hm (by ac_rfl)

private def coneExitShrinkExpr (pGu pK : Val i64) (k_done : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  eLdS32 pGu (Arg.imm 35) fun nImp =>
  eLd32 pK (Arg.imm 4) fun te =>
  ePtr32 pK (Arg.imm 0) fun pk0 =>
  Expr.store (Arg.var nImp) (Arg.var pk0) <|
  ePtr32 pK (Arg.imm 5) fun pk5 =>
  Expr.group (fun _ => Blocks.cons (fun pua : Tup Val [i32] =>
    Expr.store (Arg.var pua.fst) (Arg.var pk5) <|
    Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] => k_done) Blocks.nil) fun Jf =>
    eIf32 .eq (Arg.var nImp) (Arg.imm 0)
     (ePtr32 pK (Arg.imm 7) fun pk7 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pk7) <|
      ePtr32 pK (Arg.imm 8) fun pk8 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pk8) <|
      ePtr32 pK (Arg.imm 9) fun pk9 => Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pk9) <|
      ePtr32 pK (Arg.imm 10) fun pk10 => Expr.store (t := i32) (Arg.imm 0) (Arg.var pk10) <|
      Expr.jump Jf.fst ())
     (eLd32 pK (Arg.imm 21) fun kmv =>
      Expr.let_ (Op.mk (.mul i32) (Arg.imm 3, Arg.var kmv, ())) fun p3m =>
      Expr.let_ (Op.mk (.add i32) (Arg.imm 32, Arg.var p3m.fst, ())) fun pqo =>
      ePtr32 pK (Arg.var pqo.fst) fun qn =>
      ePtr32 pK (Arg.imm 8) fun pk8 =>
      Expr.let_ (Op.mk (.sub i32) (Arg.var nImp, Arg.imm 1, ())) fun nm1a =>
      Expr.store (Arg.var nm1a.fst) (Arg.var pk8) <|
      ePtr32 pK (Arg.imm 9) fun pk9 =>
      Expr.let_ (Op.mk (.sub i32) (Arg.var nImp, Arg.imm 1, ())) fun nm1b =>
      Expr.store (Arg.var nm1b.fst) (Arg.var pk9) <|
      ePtr32 pK (Arg.imm 10) fun pk10 =>
      Expr.store (Arg.var nImp) (Arg.var pk10) <|
      Expr.let_ (Op.mk (.sub i32) (Arg.var nImp, Arg.imm 1, ())) fun nm1c =>
      ePtr32 qn (Arg.var nm1c.fst) fun pqe =>
      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var pqe) (Expr.jump Jf.fst ())))
    Blocks.nil) fun Jua =>
  eIf32 .ule (Arg.var te) (Arg.var nImp)
    (Expr.let_ (Op.mk (.sub i32) (Arg.var nImp, Arg.var te, ())) fun sub =>
     Expr.jump Jua.fst (Arg.var sub.fst, ()))
    (Expr.jump Jua.fst (Arg.imm 0, ()))

private theorem cone_exit_shrink_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pK : BitVec 64}
    {vs0 vs : ArrVals} {nv : Nat} {sw_n : BitVec 64} {lim : Bool}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k_done : Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hgu : ConeGuOk h0 vs0 vs) (hsw : ConeSwRefsOk h0 vs0 vs sw_n)
    (hcone : ConeInv F0 F_cur h0 vs0 h vs nv lim)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hDone : ∀ vs' m', ArrLensOk h0 sweepConeArrs vs' → ConeRoEq vs0 vs' →
      ConeSwRefsOk h0 vs0 vs' sw_n →
      arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      SweepDenseInvW F0 F_cur h vs' → SweepConeOk F_cur h vs' nv →
      SweepHwmOk h vs'.glue_used vs'.scratch_buf →
      (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
        i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs0.glue_used[i]?) →
      (∀ v < h0.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
        ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' → wp Γ Q X k_done m') :
    wp Γ Q X (coneExitShrinkExpr h0.glue_used pK k_done) m := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr := kittenLayoutOfCap_scrLen hmin
  have hh := hcone.hhdr; have hptrs := hh.ptrs
  have hgu_len := cone_len_gu hlen
  have hscr_L : vs.scratch_buf.length = L.scrLen := hcone.scr_len.trans hL_scr.symm
  have h35_bd : 35 < vs.glue_used.length := by omega
  have hscr_bd : ∀ j ≤ 21, L.k6Base + j < vs.scratch_buf.length := fun j hj => by
    rw [hscr_L]; unfold KittenLayout.scrLen KittenLayout.k6Fixed; omega
  have hk : ∀ j ≤ 32, pK + BitVec.ofNat 64 (4 * j) =
      h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + j)) := fun j hj => by
    rw [hpK, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact cone_k_elem_ptr L hL h0.scratch_buf j hj
  have hx4 := (cone_scr_get_hdr hL hscr_L (idx := 4) (by decide)).2
  let n_imp := vs.glue_used[35]'h35_bd
  have hn_eq : vs.glue_used[swpGuImported]?.getD 0#32 = n_imp := by
    unfold swpGuImported n_imp; rw [List.getElem?_eq_getElem h35_bd, Option.getD_some]
  have hte_eq : vs.scratch_buf[L.k6Base + 4]'(hscr_bd 4 (by decide)) =
      (kittenStateOfScratch L vs.scratch_buf).trl_end := by
    simpa [kittenStateOfScratch, KittenState.ofSlab, KittenState.ofSlabAt] using hx4
  have hte_le := cone_trl_end_le_nimp hcone; rw [hn_eq] at hte_le
  rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs) [.glue_used, .scratch_buf]
    (by decide) sweepConeArrs_nodup (by decide)] at hm
  simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm
  rw [← hptrs.2.2.2.2.2.2.2.2.2.2.1]; unfold coneExitShrinkExpr
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 4 * 4 : BitVec 64) = 16#64 from rfl, hk 4 (by decide)]
  sym => fsteps_nogrp; ftactic =>
  dsimp only; rw [show (BitVec.ofNat 64 0 * 4 : BitVec 64) = 0#64 from rfl, hk 0 (by decide)]
  sym => fsteps_nogrp; ftactic =>
  rename_i m1 pk0 hpk0 _ hm1; rw [hpk0] at hm1
  refine wp_join_group (ts := [i32]) (fun (ua, ()) mu =>
      ua = n_imp - (kittenStateOfScratch L vs.scratch_buf).trl_end ∧ mu = m1) ?_
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨congrArg (n_imp - ·) hte_eq, rfl⟩)
  rintro Jua ⟨ua, ⟨⟩⟩ mu ⟨hua, rfl⟩
  rw [Blocks.get_here]; dsimp only
  rw [show (BitVec.ofNat 64 5 * 4 : BitVec 64) = 20#64 from rfl, hk 5 (by decide)]
  have h5_bd1 : L.k6Base + 5 < (vs.scratch_buf.set L.k6Base n_imp).length := by
    rw [List.length_set]; exact hscr_bd 5 (by decide)
  sym => fsteps_nogrp; ftactic =>
  rename_i m2 pk5 hpk5 _ hm2; rw [hpk5, hua] at hm2
  let scr0e := (vs.scratch_buf.set (L.k6Base + 0) n_imp).set (L.k6Base + 5)
    (n_imp - (kittenStateOfScratch L vs.scratch_buf).trl_end)
  change (Eq (h.toBytes.At hp) ⋆ (array (t := i32) h.glue_used vs.glue_used ⋆
    (array (t := i32) h.scratch_buf scr0e ⋆
    (ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs ⋆ R)))) m2 at hm2
  have hscr0e_len : scr0e.length = vs.scratch_buf.length := by simp [scr0e]
  have hscr0e_21 : L.k6Base + 21 < scr0e.length := hscr0e_len ▸ hscr_bd 21 (by decide)
  refine wp_join0 (fun mf => ∃ scr_f,
      let vs' := vs.set .scratch_buf scr_f
      ArrLensOk h0 sweepConeArrs vs' ∧ SweepConeOk F_cur h vs' nv ∧
      SweepHwmOk h vs'.glue_used vs'.scratch_buf ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) mf) ?_ ?_
  · rintro _ mf ⟨scr_f, hlen', hco', hhwm', hmf⟩
    let vs' := vs.set .scratch_buf scr_f
    have hro' : ConeRoEq vs0 vs' := coneRoEq_set hro .scratch_buf (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ scr_f
    have hdense' : SweepDenseInvW F0 F_cur h vs' :=
      sweepDenseInvW_congr hcone.hdense rfl rfl rfl rfl hcone.hdense.cur_level_zero rfl
        hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hcone.hdense.lit_marks_clear
    exact hDone vs' mf hlen' hro' ⟨hsw.le_max, hsw.mem_refs⟩ hcone.hrefs hdense' hco' hhwm'
      hgu.gu_other
      (fun v hv hnz => (hcone.rev v hv).elim (fun hz => absurd hz hnz) fun ⟨i, hi, hw, _⟩ =>
        ⟨i, hi, hw⟩)
      hmf
  intro Jf hJf
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hn0_bv : n_imp = 0#32 := ‹_›
      obtain ⟨hte0, hlen', hco', hhwm'⟩ := cone_exit_shrink_nv0 hb hmin hlen hgu hcone
        (hn_eq.trans hn0_bv)
      have hscr0e_eq :
          scr0e = (vs.scratch_buf.set (L.k6Base + 0) 0#32).set (L.k6Base + 5) 0#32 := by
        dsimp only [scr0e]; rw [hn0_bv, hte0]; rfl
      dsimp only; rw [show (BitVec.ofNat 64 7 * 4 : BitVec 64) = 28#64 from rfl, hk 7 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [show (BitVec.ofNat 64 8 * 4 : BitVec 64) = 32#64 from rfl, hk 8 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [show (BitVec.ofNat 64 9 * 4 : BitVec 64) = 36#64 from rfl, hk 9 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [show (BitVec.ofNat 64 10 * 4 : BitVec 64) = 40#64 from rfl, hk 10 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      rename_i _ pk7 hpk7 _ _ _ pk8 hpk8 _ _ _ pk9 hpk9 _ _ mf pk10 hpk10 _ hmf
      let scr1 := (((((vs.scratch_buf.set (L.k6Base + 0) 0#32).set (L.k6Base + 5) 0#32).set
        (L.k6Base + 7) 0xFFFFFFFF#32).set (L.k6Base + 8) 0xFFFFFFFF#32).set
        (L.k6Base + 9) 0xFFFFFFFF#32).set (L.k6Base + 10) 0#32
      have hpk_eq : pk10 = scr1 := by rw [hpk10, hpk9, hpk8, hpk7, hscr0e_eq]
      refine ⟨scr1, hlen', hco', hhwm', ?_⟩
      let vs' := vs.set .scratch_buf scr1
      have hrest :
          ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs' =
          ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs :=
        ArrSet.congr_vals fun a ha => by
          cases a <;> first | exact absurd ha (by decide) | rfl
      rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs') [.glue_used, .scratch_buf]
        (by decide) sweepConeArrs_nodup (by decide), hrest]
      simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
        show vs'.glue_used = vs.glue_used from rfl, show vs'.scratch_buf = scr1 from rfl, ← hpk_eq]
      exact hmf
  · ftactic =>
      have hn_nz : n_imp ≠ 0#32 := ‹_›
      have hn_pos : 1 ≤ (vs.glue_used[swpGuImported]?.getD 0#32).toNat := by
        rw [hn_eq]; have : n_imp.toNat ≠ 0 := fun h0 => hn_nz (BitVec.eq_of_toNat_eq h0); omega
      obtain ⟨hqn_lt, hlen', hco', hhwm'⟩ := cone_exit_shrink_nv_pos hb hmin hlen hgu hcone hn_pos
      let ks := kittenStateOfScratch L vs.scratch_buf
      let E := kittenSubOf L ks.max_v.toNat
      have hE := kittenSubOf_valid hL ks.max_v.toNat
      have hE_cap : E.cap = L := by dsimp only [E, kittenSubOf]; split <;> rfl
      have hE_le : E.effV ≤ L.maxV := hE_cap ▸ hE.2.2.1
      have h21_bd : L.k6Base + 21 < scr0e.length := hscr0e_len ▸ hscr_bd 21 (by decide)
      have h21_eq : scr0e[L.k6Base + 21]'h21_bd = ks.max_v := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem h21_bd]; dsimp only [scr0e]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        have hx21 := (cone_scr_get_hdr hL hscr_L (idx := 21) (by decide)).2
        have h21_orig : L.k6Base + 21 < vs.scratch_buf.length := hscr_bd 21 (by decide)
        rw [List.getElem?_eq_getElem h21_orig]
        exact congrArg some (by simpa [ks, kittenStateOfScratch, KittenState.ofSlab,
          KittenState.ofSlabAt] using hx21)
      have hn_eff : n_imp.toNat ≤ E.effV := by
        have hmv_nat := kittenLayout_mv32_toNat hL
        have h1 : n_imp.toNat ≤ L.maxV := hn_eq ▸ hcone.nimp_le_maxV
        have h2 := hcone.k_inv.clauses.nv_le
        rw [hcone.k_nv, hmv_nat] at h2; exact Nat.le_trans h1 h2
      have hqn_ptr := cone_qnext_elem_ptr hL hE_cap hE_le h0.scratch_buf
        (kittenSubOf_effV hcone.k_inv.heff).symm (hn_eq ▸ hn_pos) hn_eff
      dsimp only; rw [show (BitVec.ofNat 64 21 * 4 : BitVec 64) = 84#64 from rfl, hk 21 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [show (BitVec.ofNat 64 8 * 4 : BitVec 64) = 32#64 from rfl, hk 8 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [show (BitVec.ofNat 64 9 * 4 : BitVec 64) = 36#64 from rfl, hk 9 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      dsimp only; rw [show (BitVec.ofNat 64 10 * 4 : BitVec 64) = 40#64 from rfl, hk 10 (by decide)]
      sym => fsteps_nogrp; ftactic =>
      rename_i _ pk8 hpk8 hlen8 _ _ pk9 hpk9 hlen9 _ _ pk10 hpk10 hlen10 _
      have hqn_bd : L.k6Base + E.oQNext + (n_imp.toNat - 1) < pk10.length := by
        rw [hlen10, hlen9, hlen8, hscr0e_len]; rwa [hn_eq] at hqn_lt
      dsimp only; rw [h21_eq, hpK,
        show L.kPtr h0.scratch_buf + BitVec.setWidth 64 (32 + 3 * ks.max_v) * 4 +
          BitVec.setWidth 64 (n_imp - 1) * 4 =
          h0.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + E.oQNext + (n_imp.toNat - 1)))
          from hqn_ptr, ← hptrs.2.2.2.2.2.2.2.2.2.2.2]
      sym => fsteps_nogrp; ftactic =>
      rename_i mf pk_q hpk_q _ hmf
      let scr1 := ((((vs.scratch_buf.set (L.k6Base + 0) n_imp).set
        (L.k6Base + 5) (n_imp - ks.trl_end)).set (L.k6Base + 8) (n_imp - 1#32)).set
        (L.k6Base + 9) (n_imp - 1#32)).set (L.k6Base + 10) n_imp
      let scr2 := scr1.set (L.k6Base + E.oQNext + (n_imp.toNat - 1)) 0xFFFFFFFF#32
      have hpk_eq : pk_q = scr2 := by rw [hpk_q, hpk10, hpk9, hpk8]
      refine ⟨scr2, by simpa only [hn_eq] using hlen', by simpa only [hn_eq] using hco',
        by simpa only [hn_eq] using hhwm', ?_⟩
      let vs' := vs.set .scratch_buf scr2
      have hrest :
          ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs' =
          ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf])) vs :=
        ArrSet.congr_vals fun a ha => by
          cases a <;> first | exact absurd ha (by decide) | rfl
      rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs') [.glue_used, .scratch_buf]
        (by decide) sweepConeArrs_nodup (by decide), hrest]
      simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
        show vs'.glue_used = vs.glue_used from rfl, show vs'.scratch_buf = scr2 from rfl, ← hpk_eq]
      exact hmf

private def coneExitSweptExpr (pH pAr pSwRefs : Val i64) (aSwN : Arg Val i64)
    (aSwOvf : Arg Val .bool) (k_done : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] => k_done) Blocks.nil) fun Jdone =>
  Expr.jnz aSwOvf
    (Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [i64] => Expr.jump Jdone.fst ())
      Blocks.nil) fun Jbrk =>
     Expr.group (fun Jcp => Blocks.cons (fun pcp : Tup Val [i64] =>
       Expr.let_ (Op.mk (.add i64) (Arg.var pH, Arg.imm 48, ())) fun pal =>
       Expr.load i64 (Arg.var pal.fst) fun al =>
       Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var pcp.fst, Arg.var al, ())) fun hlt =>
       Expr.jnz (Arg.var hlt.fst)
         (Expr.let_ (Op.mk (.mul i64) (Arg.var pcp.fst, Arg.imm 4, ())) fun pm1 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var pm1.fst, ())) fun pa1 =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var pcp.fst, Arg.imm 4, ())) fun pm2 =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pAr, Arg.var pm2.fst, ())) fun pa2 =>
          Expr.load i32 (Arg.var pa2.fst) fun hdr =>
          Expr.let_ (Op.mk (.not i32) (Arg.imm 67108864, ())) fun nmsk =>
          Expr.let_ (Op.mk (.and i32) (Arg.var hdr, Arg.var nmsk.fst, ())) fun nhdr =>
          Expr.store (Arg.var nhdr.fst) (Arg.var pa1.fst) <|
          Expr.let_ (Op.mk (.trunc 64 32) (Arg.var pcp.fst, ())) fun cp32 =>
          Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
            (Arg.var pH, Arg.var cp32.fst, ()) fun np32 =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var np32.fst, ())) fun np64 =>
          Expr.let_ (Op.mk (.cmp .ule i64 .bool rfl) (Arg.var np64.fst, Arg.var pcp.fst, ()))
            fun hle =>
          Expr.jnz (Arg.var hle.fst)
            (Expr.jump Jbrk.fst (Arg.var pcp.fst, ()))
            (Expr.jump Jcp.fst (Arg.var np64.fst, ())))
         (Expr.jump Jbrk.fst (Arg.var pcp.fst, ()))) Blocks.nil) fun Jcp =>
     Expr.jump Jcp.fst (Arg.imm 0, ()))
    (Expr.group (fun Jsi => Blocks.cons (fun psi : Tup Val [i64] =>
       Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var psi.fst, aSwN, ())) fun hlt =>
       Expr.jnz (Arg.var hlt.fst)
         (Expr.let_ (Op.mk (.mul i64) (Arg.var psi.fst, Arg.imm 4, ())) fun psm =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pSwRefs, Arg.var psm.fst, ())) fun psa =>
          Expr.load i32 (Arg.var psa.fst) fun cr =>
          ePtr32 pAr (Arg.var cr) fun pa1 =>
          eLd32 pAr (Arg.var cr) fun hdr =>
          Expr.let_ (Op.mk (.not i32) (Arg.imm 67108864, ())) fun nmsk =>
          Expr.let_ (Op.mk (.and i32) (Arg.var hdr, Arg.var nmsk.fst, ())) fun nhdr =>
          Expr.store (Arg.var nhdr.fst) (Arg.var pa1) <|
          Expr.let_ (Op.mk (.add i64) (Arg.var psi.fst, Arg.imm 1, ())) fun si1 =>
          Expr.jump Jsi.fst (Arg.var si1.fst, ()))
         (Expr.jump Jdone.fst ())) Blocks.nil) fun Jsi =>
     Expr.jump Jsi.fst (Arg.imm 0, ()))

private theorem cone_exit_swept_wp {Γ : Env}
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp sw_n : BitVec 64}
    {sw_ovf : Bool} {aSwN : Arg Val i64} {aSwOvf : Arg Val .bool}
    {vs0 vs : ArrVals} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_done : Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h)
    (haSwN : aSwN.val = sw_n) (_haSwOvf : aSwOvf.val = sw_ovf)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hsw : ConeSwRefsOk h0 vs0 vs sw_n)
    (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs) (hco : SweepConeOk F_cur h vs nv)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (hgu_o : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
      i ≠ swpGuHwm → i ≠ swpGuImported → vs.glue_used[i]? = vs0.glue_used[i]?)
    (htmk_rev : ∀ v < h0.cur_vars.toNat, vs.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
      ∃ i < nv, (vs.work_stk1[i]?.getD 0#32).toNat = v)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hDone : ∀ vs' m', ArrLensOk h0 sweepConeArrs vs' → ConeRoEq vs0 vs' →
      arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
      SweepDenseInvW F0 F_cur h vs' → SweepConeOk F_cur h vs' nv →
      SweepHwmOk h vs'.glue_used vs'.scratch_buf →
      (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
        i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs0.glue_used[i]?) →
      (∀ v < h0.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
        ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' → wp Γ Q X k_done m') :
    wp Γ Q X (coneExitSweptExpr hp h0.arena h0.shrink_stk aSwN aSwOvf k_done) m := by
  have hptrs := hh.ptrs
  have hac_lt := hb.dense.arena_cap_lt; have hal_le := hb.dense.arena_len_le
  have hmv_lt := hb.dense.max_vars_lt; unfold dimacsBound at hac_lt hmv_lt
  rw [← hptrs.2.2.2.2.2.1, ← hptrs.2.2.2.2.2.2.2.1]; unfold coneExitSweptExpr
  let PostP : Mem 64 → Prop := fun m' => ∃ vs',
    ArrLensOk h0 sweepConeArrs vs' ∧ ConeRoEq vs0 vs' ∧
    arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    SweepDenseInvW F0 F_cur h vs' ∧ SweepConeOk F_cur h vs' nv ∧
    SweepHwmOk h vs'.glue_used vs'.scratch_buf ∧
    (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
      i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs0.glue_used[i]?) ∧
    (∀ v < h0.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
      ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m'
  refine wp_join0 PostP (fun _ m' ⟨vs', hl', hr', ha', hd', hc', hw', hgo', ht', hm'⟩ =>
    hDone vs' m' hl' hr' ha' hd' hc' hw' hgo' ht' hm') ?_
  intro Jdone hJdone
  sym =>
  fsteps_nogrp
  · ftactic =>
      refine wp_join_group (ts := [i64]) (fun (_, ()) mb => PostP mb)
        (fun _ ⟨_, ⟨⟩⟩ mb hmb => by sym => fsteps_nogrp; ftactic => exact hmb) ?_
      intro Jbrk hJbrk
      refine wp_loop_inv (ts := [i64])
        (fun (cp, ()) mc =>
          (cp.toNat < h0.arena_len.toNat →
            cp.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
          ∃ vs_c, ArrLensOk h0 sweepConeArrs vs_c ∧ ConeRoEq vs0 vs_c ∧
            arenaClauseRefs vs_c.arena h0.arena_len.toNat =
              arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
            SweepDenseInvW F0 F_cur h vs_c ∧ vs_c.work_stk1 = vs.work_stk1 ∧
            vs_c.tarjan_mark = vs.tarjan_mark ∧ vs_c.glue_used = vs.glue_used ∧
            vs_c.scratch_buf = vs.scratch_buf ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_c ⋆ R) mc)
        (fun (cp, ()) _ => h0.arena_len.toNat - cp.toNat)
        (fun _ _ => by
          sym => fsteps_nogrp; ftactic =>
          refine ⟨fun hpos => ?_, vs, hlen, hro, hrefs, hdense, rfl, rfl, rfl, rfl, hm⟩
          have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
            rw [← hh.cur_vars, ← hh.arena_len]; exact hdense.witness.arena
          exact hrefs ▸ arenaClauseRefs_zero_mem ha0 hpos) ?_
      rintro Jcp ⟨cp, ⟨⟩⟩ mc ⟨hcp_ref, vs_c, hl_c, hr_c, href_c, hd_c, hws_c, htm_c, hgu_c, hsc_c,
        hm_c⟩ ih
      rw [ArrSet.extract (a := .arena) (by decide : .arena ∈ sweepConeArrs)] at hm_c
      dsimp only [arrAtom] at hm_c
      simp only [sep_assoc] at hm_c
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hcp_lt : cp.toNat < h0.arena_len.toNat := by rw [← hh.arena_len]; assumption
          have hcp32 : (BitVec.setWidth 32 cp).toNat = cp.toNat := by bv_omega
          have hcp_in : (BitVec.setWidth 32 cp).toNat ∈
              arenaClauseRefs vs0.arena h0.arena_len.toNat := hcp32 ▸ hcp_ref hcp_lt
          obtain ⟨hbd_c, hl', href', hd'⟩ := cone_update_swept_dense false hb hh hl_c hd_c href_c
            hcp_in
          simp only [Bool.false_eq_true, ite_false] at hl' href' hd'
          have hcp_bd : cp.toNat < vs_c.arena.length := by rwa [hcp32] at hbd_c
          sym => fsteps_nogrp; ftactic =>
          rename_i m1 pk1 hpk1 _ hm1_raw
          let ar' := vs_c.arena.set cp.toNat (arenaHdr vs_c.arena cp.toNat &&& ~~~0x04000000#32)
          let vs' := vs_c.set .arena ar'
          have hpk_eq : pk1 = ar' := by
            rw [hpk1]; dsimp only [ar', arenaHdr]
            rw [List.getElem?_eq_getElem hcp_bd, Option.getD_some]
          have hro' : ConeRoEq vs0 vs' := coneRoEq_set hr_c .arena (by decide)
            ⟨by decide, by decide, by decide, by decide⟩ ar'
          have hm1_ex : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
              ArrSet h (sweepConeArrs.erase .arena) vs_c ⋆ R) m1 := by
            rw [← hpk_eq]; exact sep_cast hm1_raw (by ac_rfl)
          have hrest :
              ArrSet h (sweepConeArrs.erase .arena) vs' =
              ArrSet h (sweepConeArrs.erase .arena) vs_c :=
            ArrSet.congr_vals fun a ha => by
              cases a <;> first | exact absurd ha (by decide) | rfl
          have hm1 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m1 := by
            rw [ArrSet.extract (h := h) (a := .arena) (by decide : .arena ∈ sweepConeArrs), hrest]
            simp only [arrAtom, show vs'.arena = ar' from rfl]
            exact sep_cast hm1_ex (by ac_rfl)
          have har'_len : ar'.length = h.arena_cap.toNat := by
            rw [hh.arena_cap, List.length_set, cone_len_ar hl_c]
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hArenaNext
          refine ⟨h, ar', ArrSet h (sweepConeArrs.erase .arena) vs_c ⋆ R,
            ⟨by rw [hh.arena_len, hh.arena_cap]; exact hal_le, har'_len,
             by rw [hh.arena_cap]; omega⟩,
            sep_cast hm1_ex (by simp only [sep_assoc]), ?_⟩
          have href'' : arenaClauseRefs ar' h0.arena_len.toNat =
              arenaClauseRefs vs0.arena h0.arena_len.toNat := by
            simpa only [vs', ArrVals.set, hcp32] using href'
          have ha' : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat ar' := by
            rw [← hh.cur_vars, ← hh.arena_len]
            simpa only [vs', ArrVals.set, hcp32] using hd'.witness.arena
          have hnext_le : arenaNextOff ar' h.arena_len.toNat (BitVec.setWidth 32 cp).toNat ≤
              h0.arena_len.toNat := by
            rw [hh.arena_len, hcp32]
            rcases arenaClauseRefs_next_mem ha' (href''.symm ▸ hcp_ref hcp_lt) with heq | hmem
            · omega
            · have := (ha'.refs_wf _ hmem).1; omega
          have hnext_to : (BitVec.setWidth 64 (BitVec.ofNat 32
              (arenaNextOff ar' h.arena_len.toNat (BitVec.setWidth 32 cp).toNat))).toNat =
              arenaNextOff ar' h0.arena_len.toNat cp.toNat := by
            have hn_le := hnext_le; rw [hh.arena_len, hcp32] at hn_le
            rw [cone_sw64, BitVec.toNat_ofNat, hh.arena_len, hcp32,
              Nat.mod_eq_of_lt (by omega)]
          sym =>
          fsteps_nogrp
          · ftactic =>
              refine ⟨vs', by simpa only [hcp32] using hl', hro', by simpa only [hcp32] using href',
                by simpa only [hcp32] using hd', ?_, ?_, hgu_c ▸ hgu_o, ?_, hm1⟩
              · exact { hco with
                  cone_lt := (by dsimp only [vs', ArrVals.set]; rw [hws_c]; exact hco.cone_lt)
                  cone_nodup := (by dsimp only [vs', ArrVals.set]; rw [hws_c]; exact hco.cone_nodup)
                  kimp_ok := (by
                    dsimp only [vs', ArrVals.set]; rw [hws_c, hsc_c]; exact hco.kimp_ok)
                  kext_lt := (by dsimp only [vs', ArrVals.set]; rw [hsc_c]; exact hco.kext_lt)
                  kext_nodup := (by dsimp only [vs', ArrVals.set]; rw [hsc_c]; exact hco.kext_nodup)
                  inv := (by dsimp only [vs', ArrVals.set]; rw [hsc_c]; exact hco.inv)
                  ks_nv_le_cv := (by
                    dsimp only [vs', ArrVals.set]; rw [hsc_c]; exact hco.ks_nv_le_cv) }
              · unfold SweepHwmOk; dsimp only [vs', ArrVals.set]; rw [hgu_c, hsc_c]; exact hhwm
              · dsimp only [vs', ArrVals.set]; rw [htm_c, hws_c]; exact htmk_rev
          · ftactic =>
              rw [hnext_to]
              have hle_f : ¬ arenaNextOff ar' h.arena_len.toNat (cp.toNat % 2 ^ 32) % 2 ^ 32 %
                  2 ^ 64 ≤ cp.toNat := ‹_›
              rw [hh.arena_len, show cp.toNat % 2 ^ 32 = cp.toNat from Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by rw [hh.arena_len, hcp32] at hnext_le; omega),
                Nat.mod_eq_of_lt (by rw [hh.arena_len, hcp32] at hnext_le; omega)] at hle_f
              omega
          · ftactic =>
              refine ⟨fun hlt_n => ?_, vs', by simpa only [hcp32] using hl', hro',
                by simpa only [hcp32] using href', by simpa only [hcp32] using hd',
                hws_c, htm_c, hgu_c, hsc_c, hm1⟩
              rw [hnext_to] at hlt_n ⊢
              rcases arenaClauseRefs_next_mem ha' (href''.symm ▸ hcp_ref hcp_lt) with heq | hmem
              · omega
              · exact href'' ▸ hmem
      · ftactic =>
          refine ⟨vs_c, hl_c, hr_c, href_c, hd_c, ?_, ?_, hgu_c ▸ hgu_o, ?_, ?_⟩
          · exact { hco with
              cone_lt := (by rw [hws_c]; exact hco.cone_lt)
              cone_nodup := (by rw [hws_c]; exact hco.cone_nodup)
              kimp_ok := (by rw [hws_c, hsc_c]; exact hco.kimp_ok)
              kext_lt := (by rw [hsc_c]; exact hco.kext_lt)
              kext_nodup := (by rw [hsc_c]; exact hco.kext_nodup)
              inv := (by rw [hsc_c]; exact hco.inv)
              ks_nv_le_cv := (by rw [hsc_c]; exact hco.ks_nv_le_cv) }
          · unfold SweepHwmOk; rw [hgu_c, hsc_c]; exact hhwm
          · rw [htm_c, hws_c]; exact htmk_rev
          · rw [ArrSet.extract (a := .arena) (by decide : .arena ∈ sweepConeArrs)]
            dsimp only [arrAtom]; exact sep_cast hm_c (by ac_rfl)
  · ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (si, ()) ms => si.toNat ≤ sw_n.toNat ∧
          ∃ vs_s, ArrLensOk h0 sweepConeArrs vs_s ∧ ConeRoEq vs0 vs_s ∧
            arenaClauseRefs vs_s.arena h0.arena_len.toNat =
              arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
            SweepDenseInvW F0 F_cur h vs_s ∧ vs_s.shrink_stk = vs.shrink_stk ∧
            vs_s.work_stk1 = vs.work_stk1 ∧ vs_s.tarjan_mark = vs.tarjan_mark ∧
            vs_s.glue_used = vs.glue_used ∧ vs_s.scratch_buf = vs.scratch_buf ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_s ⋆ R) ms)
        (fun (si, ()) _ => sw_n.toNat - si.toNat)
        (fun _ _ => by
          sym => fsteps_nogrp; ftactic =>
          exact ⟨Nat.zero_le _, vs, hlen, hro, hrefs, hdense, rfl, rfl, rfl, rfl, rfl, hm⟩) ?_
      rintro Jsi ⟨si, ⟨⟩⟩ ms ⟨hsi_le, vs_s, hl_s, hr_s, href_s, hd_s, hsh_s, hws_s, htm_s, hgu_s,
        hsc_s, hm_s⟩ ih
      rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_s) [.shrink_stk, .arena]
        (by decide) sweepConeArrs_nodup (by decide)] at hm_s
      simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc] at hm_s
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hsi_lt : si.toNat < sw_n.toNat := by rw [← haSwN]; assumption
          have hsi_bd : si.toNat < vs_s.shrink_stk.length := by
            rw [cone_len_shrk hl_s]; have := hsw.le_max; omega
          let cr := vs_s.shrink_stk[si.toNat]'hsi_bd
          have hcr_in : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat := by
            have := hsw.mem_refs si.toNat hsi_lt
            rwa [← hsh_s, List.getElem?_eq_getElem hsi_bd, Option.getD_some] at this
          obtain ⟨hcr_bd, hl', href', hd'⟩ := cone_update_swept_dense false hb hh hl_s hd_s href_s
            hcr_in
          simp only [Bool.false_eq_true, ite_false] at hl' href' hd'
          have hcr_bd64 : (BitVec.setWidth 64 cr).toNat < vs_s.arena.length := by
            rw [cone_sw64]; exact hcr_bd
          have hsi1 : (si + 1#64).toNat = si.toNat + 1 := by
            have := hsw.le_max; bv_omega
          sym =>
          fsteps_nogrp
          · ftactic => rw [show (si + 1 : BitVec 64) = si + 1#64 from rfl, hsi1]; omega
          · ftactic =>
              rename_i m1 pk1 hpk1 _ hm1_raw
              let ar' := vs_s.arena.set cr.toNat (arenaHdr vs_s.arena cr.toNat &&& ~~~0x04000000#32)
              let vs' := vs_s.set .arena ar'
              have hpk_eq : pk1 = ar' := by
                rw [hpk1]; dsimp only [ar', arenaHdr]
                rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
              have hro' : ConeRoEq vs0 vs' := coneRoEq_set hr_s .arena (by decide)
                ⟨by decide, by decide, by decide, by decide⟩ ar'
              have hm1 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m1 := by
                have hrest :
                    ArrSet h (sweepConeArrs.filter (· ∉ [.shrink_stk, .arena])) vs' =
                    ArrSet h (sweepConeArrs.filter (· ∉ [.shrink_stk, .arena])) vs_s :=
                  ArrSet.congr_vals fun a ha => by
                    cases a <;> first | exact absurd ha (by decide) | rfl
                rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs') [.shrink_stk, .arena]
                  (by decide) sweepConeArrs_nodup (by decide), hrest]
                simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc,
                  show vs'.shrink_stk = vs_s.shrink_stk from rfl, show vs'.arena = ar' from rfl,
                  ← hpk_eq]
                exact hm1_raw
              exact ⟨by rw [show (si + 1 : BitVec 64) = si + 1#64 from rfl, hsi1]; omega,
                vs', hl', hro', href', hd', hsh_s, hws_s, htm_s, hgu_s, hsc_s, hm1⟩
      · ftactic =>
          refine ⟨vs_s, hl_s, hr_s, href_s, hd_s, ?_, ?_, hgu_s ▸ hgu_o, ?_, ?_⟩
          · exact { hco with
              cone_lt := (by rw [hws_s]; exact hco.cone_lt)
              cone_nodup := (by rw [hws_s]; exact hco.cone_nodup)
              kimp_ok := (by rw [hws_s, hsc_s]; exact hco.kimp_ok)
              kext_lt := (by rw [hsc_s]; exact hco.kext_lt)
              kext_nodup := (by rw [hsc_s]; exact hco.kext_nodup)
              inv := (by rw [hsc_s]; exact hco.inv)
              ks_nv_le_cv := (by rw [hsc_s]; exact hco.ks_nv_le_cv) }
          · unfold SweepHwmOk; rw [hgu_s, hsc_s]; exact hhwm
          · rw [htm_s, hws_s]; exact htmk_rev
          · rw [ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_s) [.shrink_stk, .arena]
              (by decide) sweepConeArrs_nodup (by decide)]
            simp only [ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]; exact hm_s

private def coneJdLoopExpr
    (pH pGu pVals pFl pRepr pTmk pTmp pWs pSwRefs pWvec pWstk pAr pKimp pK : Val i64)
    (aSwMax : Arg Val i64) (mvAlloc dlim mvC mcC : Val i32) : Expr Val Cont [i64] :=
  Expr.group (fun Jd => Blocks.cons
    (fun pd : Tup Val [i64, .bool, i32, i32, i32, i32, .bool] =>
    Expr.group (fun _ => Blocks.cons (fun _ : Tup Val [] =>
      coneExitGu4Expr pGu <|
      coneExitShrinkExpr pGu pK <|
      coneExitSweptExpr pH pAr pSwRefs (Arg.var pd.fst) (Arg.var pd.snd.fst) <|
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var pd.snd.snd.fst, ())) fun p13 =>
      Expr.let_ (Op.mk (.zext 32 64) (Arg.var pd.snd.snd.snd.fst, ())) fun p14 =>
      Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 16, ())) fun p15 =>
      Expr.let_ (Op.mk (.shl i64) (Arg.var p14.fst, Arg.var p15.fst, ())) fun p16 =>
      Expr.let_ (Op.mk (.or i64) (Arg.var p13.fst, Arg.var p16.fst, ())) fun p17 =>
      Expr.ret (Arg.var p17.fst, ())) Blocks.nil) fun Jex =>
    eIf32 .ult (Arg.var pd.snd.snd.snd.snd.fst) (Arg.var pd.snd.snd.fst)
     (eIf32 .ult (Arg.var pd.snd.snd.snd.snd.snd.fst) (Arg.var dlim)
       (Expr.jnz (Arg.var pd.snd.snd.snd.snd.snd.snd.fst) (Expr.jump Jex.fst ())
         (eIf32 .ult (Arg.var pd.snd.snd.snd.fst) (Arg.var mcC)
           (Expr.let_ (Op.mk (.add i32) (Arg.var pd.snd.snd.snd.snd.snd.fst, Arg.imm 1, ()))
              fun dep1 =>
            coneLayerLoopExpr pH pVals pFl pRepr pTmk pTmp pWs pSwRefs pWvec pWstk pAr pKimp pK
              aSwMax (Arg.var mvAlloc) (Arg.var mvC) (Arg.var pd.snd.snd.snd.snd.fst)
              mcC pd.snd.snd.fst pd.fst pd.snd.fst pd.snd.snd.fst pd.snd.snd.snd.fst
              pd.snd.snd.snd.snd.fst pd.snd.snd.snd.snd.snd.snd.fst
              (fun sN' sO' nv' nc' qi' lim' =>
                Expr.jump Jd.fst (Arg.var sN', Arg.var sO', Arg.var nv', Arg.var nc',
                  Arg.var qi', Arg.var dep1.fst, Arg.var lim', ())))
           (Expr.jump Jex.fst ())))
       (Expr.jump Jex.fst ()))
     (Expr.jump Jex.fst ())) Blocks.nil) fun Jd =>
  Expr.jump Jd.fst (Arg.imm 0, Arg.imm false, Arg.imm 1, Arg.imm 0, Arg.imm 0, Arg.imm 0,
    Arg.imm false, ())

private theorem cone_jd_loop_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {hp pKimp pK : BitVec 64}
    {mvAlloc dlim mvC mcC : BitVec 32} {aSwMax : Arg Val i64}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m_d : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hdw : DenseWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax.val = h0.max_vars)
    (hmvA : mvAlloc.toNat = kittenMaxVars h0.scratch_cap.toNat) (hdlim_le : dlim.toNat ≤ 3)
    (hlen1 : ArrLensOk h0 sweepConeArrs vs1) (hro1 : ConeRoEq vs0 vs1)
    (hgu1 : ConeGuOk h0 vs0 vs1) (hsw1 : ConeSwRefsOk h0 vs0 vs1 0#64)
    (hcone1 : ConeInv F0 F_cur h0 vs0 h0 vs1 1 false)
    (hm1 : (Eq (h0.At hp) ⋆ ArrSet h0 sweepConeArrs vs1 ⋆ R) m_d)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      let nv := (r &&& 0xFFFF#64).toNat
      let nc := (r >>> 16).toNat
      SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.wlen = h0.wlen →
      h'.fuel = h0.fuel → h'.trail_end = h0.trail_end → h'.propagated = h0.propagated →
      h'.inconsistent = h0.inconsistent → h'.oom = h0.oom →
      SweepHdrBounds h' →
      (∀ a : ArrayFieldTag, a ∉ sweepConeArrs → vs' a = vs0 a) →
      vs'.values = vs0.values → vs'.watch_vec = vs0.watch_vec →
      vs'.watch_stk = vs0.watch_stk → vs'.repr = vs0.repr →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepConeArrs vs' →
      SweepConeOk F_cur h' vs' nv → r.toNat = nv + nc * 2 ^ 16 →
      (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
        i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs0.glue_used[i]?) →
      SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
      (∀ v < h0.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
        ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (coneJdLoopExpr hp h0.glue_used h0.values h0.flags h0.repr h0.tarjan_mark h0.tmp_lits
      h0.work_stk1 h0.shrink_stk h0.watch_vec h0.watch_stk h0.arena pKimp pK aSwMax mvAlloc dlim
      mvC mcC) m_d := by
  unfold coneJdLoopExpr
  let JdSt := BitVec 64 × Bool × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Bool
  let JdInv : JdSt → Mem 64 → Prop := fun st md =>
    st.2.2.2.2.1.toNat ≤ st.2.2.1.toNat ∧ st.2.2.2.2.2.1.toNat ≤ dlim.toNat ∧
    ∃ h_d vs_d, ArrLensOk h0 sweepConeArrs vs_d ∧ ConeRoEq vs0 vs_d ∧ ConeGuOk h0 vs0 vs_d ∧
      ConeSwRefsOk h0 vs0 vs_d st.1 ∧
      ConeInv F0 F_cur h0 vs0 h_d vs_d st.2.2.1.toNat st.2.2.2.2.2.2 ∧
      (Eq (h_d.At hp) ⋆ ArrSet h_d sweepConeArrs vs_d ⋆ R) md
  refine wp_while_record_mem
    (fun s : JdSt =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2, ()))
    (fun st => dlim.toNat - st.2.2.2.2.2.1.toNat) JdInv ?_ ?_
  · exact fun Jd hJd => hJd (0#64, false, 1#32, 0#32, 0#32, 0#32, false) m_d
      ⟨by decide, Nat.zero_le _, h0, vs1, hlen1, hro1, hgu1, hsw1, hcone1, hm1⟩
  rintro Jd ⟨swN, swOvf, nv, nc, qi, depth, lim⟩ md
    ⟨hqi_nv, hdep_le, h_d, vs_d, hlen, hro, hgu, hsw, hcone, hmd⟩ ih
  dsimp only
  refine wp_join0 (fun mx => ∃ h_x vs_x, ArrLensOk h0 sweepConeArrs vs_x ∧ ConeRoEq vs0 vs_x ∧
      ConeGuOk h0 vs0 vs_x ∧ ConeSwRefsOk h0 vs0 vs_x swN ∧
      ConeInv F0 F_cur h0 vs0 h_x vs_x nv.toNat lim ∧
      (Eq (h_x.At hp) ⋆ ArrSet h_x sweepConeArrs vs_x ⋆ R) mx) ?_ fun _ _ => by
    sym =>
    fsteps_nogrp
    · ftactic => exact ⟨h_d, vs_d, hlen, hro, hgu, hsw, hcone, hmd⟩
    · ftactic =>
        have hdep_lt : depth.toNat < dlim.toNat := ‹_›
        have hdep1_le : (depth + 1#32).toNat ≤ dlim.toNat := by bv_omega
        have hdep_dec : dlim.toNat - (depth + 1#32).toNat < dlim.toNat - depth.toNat := by bv_omega
        refine cone_layer_loop_wp hAddImp hFwdMark hb hmin hlen0 hdw hpKimp hpK haSwMax hmvA
          hqi_nv hlen hro hgu hsw hcone hmd
          fun h' sN' sO' nv' nc' qi' lim' vs' m' hqi' hl' hr' hg' hs' hc' hm' =>
            ih (sN', sO', nv', nc', qi', depth + 1#32, lim') m' hdep_dec
              ⟨hqi', hdep1_le, h', vs', hl', hr', hg', hs', hc', hm'⟩
    all_goals ftactic => exact ⟨h_d, vs_d, hlen, hro, hgu, hsw, hcone, hmd⟩
  rintro _ mx ⟨h_x, vs_x, hlenx, hrox, hgux, hswx, hconex, hmx⟩
  have hhx := hconex.hhdr
  have hnv_16 : nv.toNat < 2 ^ 16 := by
    have := hconex.nv_le_maxV; have := (kittenMaxVars_bounds hmin).2.1; omega
  refine cone_exit_gu4_wp hlenx hrox hgux hswx hconex hmx fun vs_g m_g hlg hrg hgg hsg hcg hmg =>
    cone_exit_shrink_wp hb hmin hpK hlg hrg hgg hsg hcg hmg
      fun vs_s m_s hls hrs hss hrefs hds hcos hhwms hgos htmks hms =>
        cone_exit_swept_wp hArenaNext hb hhx rfl rfl hls hrs hss hrefs hds hcos hhwms hgos htmks
          hms fun vs_f m_f hlf hrf hreff hdf hcof hhwmf hgof htmkf hmf => by
            sym => fsteps_nogrp; ftactic =>
            let r : BitVec 64 := BitVec.setWidth 64 nv ||| BitVec.setWidth 64 nc <<< (16 : Nat)
            have hr_nv : (r &&& 0xFFFF#64).toNat = nv.toNat := by
              have hlo : (BitVec.setWidth 64 nv &&& 0xFFFF#64) = BitVec.setWidth 64 nv := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod, cone_sw64, Nat.mod_eq_of_lt hnv_16]
              have h16 : (BitVec.setWidth 64 nc <<< (16 : Nat)).toNat = nc.toNat * 2 ^ 16 := by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, cone_sw64,
                  Nat.mod_eq_of_lt (by have := nc.isLt; omega)]
              have hhi : (BitVec.setWidth 64 nc <<< (16 : Nat) &&& 0xFFFF#64) = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
                  Nat.and_two_pow_sub_one_eq_mod, h16, Nat.mul_mod_left]; rfl
              dsimp only [r]
              rw [BitVec.and_or_distrib_right, hlo, hhi, BitVec.or_zero, cone_sw64]
            have hr_eq : r.toNat = (r &&& 0xFFFF#64).toNat + (r >>> 16).toNat * 2 ^ 16 := by
              rw [BitVec.toNat_and, show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              omega
            have hl0 : h0.cur_level = 0#64 := by
              rw [← hhx.cur_level]; exact hdf.cur_level_zero
            exact hQ r h_x vs_f m_f (hhx.denseFrame hl0) hhx.cur_vars hhx.wlen hhx.fuel
              hhx.trail_end hhx.propagated hhx.inconsistent hhx.oom (hhx.hdrBounds hb)
              hrf.2.2.2.2 hrf.1 hrf.2.1 hrf.2.2.1 hrf.2.2.2.1
              (by rw [hhx.arena_len]; exact hreff) hdf ((hhx.arrLens_iff _ _).mpr hlf)
              (hr_nv.symm ▸ hcof) hr_eq hgof hhwmf (hr_nv.symm ▸ htmkf) hmf

/-! ## 6. Top-Level WP Soundness Proof (`kissat_sweep_add_cone_wp`) -/

private theorem cone_init_post_beta {Γ : Env} {Q : Post [i64]} {X : XPost} {e : Expr Val Cont [i64]}
    {m : Mem 64} (h : wp Γ Q X e m) : wp Γ Q X ((fun _ : Tup Val [] => e) ()) m := h

private theorem cone_kitten_max_vars_use {k : Tup Val [i64] → Expr Val Cont [i64]} {Γ : Env}
    {Q : Post [i64]} {X : XPost} {cap : BitVec 64} {m : Mem 64}
    (h : wp Γ Q X (k (BitVec.ofNat 64 (kittenMaxVars cap.toNat), ())) m) :
    kittenMaxVarsSpec (cap, ()) m (fun r m' => wp Γ Q X (k r) m') X := h

private theorem cone_e_let {V L rs ts} {op₁ op₂ : Op V ts} {k₁ k₂ : Tup V ts → Expr V L rs}
    (ho : op₁ = op₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.let_ op₁ k₁ = Expr.let_ op₂ k₂ := by
  subst ho; exact congrArg (Expr.let_ op₁) (funext hk)
private theorem cone_e_load {V L rs t} {a₁ a₂ : Arg V i64} {k₁ k₂ : V t → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.load t a₁ k₁ = Expr.load t a₂ k₂ := by
  subst ha; exact congrArg (Expr.load t a₁) (funext hk)
private theorem cone_e_store {V L rs t} {v₁ v₂ : Arg V t} {a₁ a₂ : Arg V i64}
    {k₁ k₂ : Expr V L rs} (hv : v₁ = v₂) (ha : a₁ = a₂) (hk : k₁ = k₂) :
    Expr.store v₁ a₁ k₁ = Expr.store v₂ a₂ k₂ := by subst hv; subst ha; subst hk; rfl
private theorem cone_e_call {V L rs} (f : Sym) {as bs : List Ty}
    {a₁ a₂ : Tup (Arg V) as} {k₁ k₂ : Tup V bs → Expr V L rs}
    (ha : a₁ = a₂) (hk : ∀ x, k₁ x = k₂ x) : Expr.call f a₁ k₁ = Expr.call f a₂ k₂ := by
  subst ha; exact congrArg (Expr.call f a₁) (funext hk)
private theorem cone_e_jnz {V L rs} {c₁ c₂ : Arg V Ty.bool} {t₁ t₂ e₁ e₂ : Expr V L rs}
    (hc : c₁ = c₂) (ht : t₁ = t₂) (he : e₁ = e₂) : Expr.jnz c₁ t₁ e₁ = Expr.jnz c₂ t₂ e₂ := by
  subst hc; subst ht; subst he; rfl
private theorem cone_e_grp {V L rs sig} {b₁ b₂ : Tup L sig → Blocks V L rs sig}
    {k₁ k₂ : Tup L sig → Expr V L rs} (hb : ∀ j, b₁ j = b₂ j) (hk : ∀ j, k₁ j = k₂ j) :
    Expr.group b₁ k₁ = Expr.group b₂ k₂ := by rw [funext hb, funext hk]
private theorem cone_e_cons {V L rs ts sig} {h₁ h₂ : Tup V ts → Expr V L rs}
    {t₁ t₂ : Blocks V L rs sig} (hh : ∀ x, h₁ x = h₂ x) (ht : t₁ = t₂) :
    Blocks.cons h₁ t₁ = Blocks.cons h₂ t₂ := by rw [funext hh, ht]

local syntax "cone_p1" : tactic
local macro_rules
  | `(tactic| cone_p1) => `(tactic| first
      | refine cone_e_let rfl (fun _ => ?_) | refine cone_e_load rfl (fun _ => ?_)
      | refine cone_e_store rfl rfl ?_ | refine cone_e_call _ rfl (fun _ => ?_)
      | refine cone_e_jnz rfl ?_ ?_ | refine cone_e_grp (fun _ => ?_) (fun _ => ?_)
      | refine cone_e_cons (fun _ => ?_) ?_ | exact rfl)
local syntax "cone_p4" : tactic
local macro_rules | `(tactic| cone_p4) => `(tactic|
  (all_goals try cone_p1); (all_goals try cone_p1);
  (all_goals try cone_p1); (all_goals try cone_p1))
local syntax "cone_p16" : tactic
local macro_rules | `(tactic| cone_p16) => `(tactic| cone_p4; cone_p4; cone_p4; cone_p4)
local syntax "cone_p64" : tactic
local macro_rules | `(tactic| cone_p64) => `(tactic| cone_p16; cone_p16; cone_p16; cone_p16)

private def coneEntryExpr (hp : Val i64) (root_v : Val i32) : Expr Val Cont [i64] :=
  let o64 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64) := Op.mk c (a, b, ())
  let sx (a : Arg Val i32) := Op.mk (.sext 32 64) (a, ())
  let zx (a : Arg Val i32) := Op.mk (.zext 32 64) (a, ())
  let tr (a : Val i64) := Op.mk (.trunc 64 32) (.var a, ())
  let c32 (op : CmpOp) (a b : Arg Val i32) := Op.mk (.cmp op i32 .bool rfl) (a, b, ())
  let fld (t : Ty) (off : BitVec 64) (k : Val t → Expr Val Cont [i64]) :=
    .let_ (o64 (.add i64) (.var hp) (.imm off)) fun x => .load t (.var x.1) k
  let idxS (b : Val i64) (i : BitVec 32) (k : Val i64 → Expr Val Cont [i64]) :=
    .let_ (sx (.imm i)) fun p => .let_ (o64 (.mul i64) (.var p.1) (.imm 4)) fun q =>
    .let_ (o64 (.add i64) (.var b) (.var q.1)) fun r => k r.1
  let idxZ (b : Val i64) (a : Arg Val i32) (k : Val i64 → Expr Val Cont [i64]) :=
    .let_ (zx a) fun p => .let_ (o64 (.mul i64) (.var p.1) (.imm 4)) fun q =>
    .let_ (o64 (.add i64) (.var b) (.var q.1)) fun r => k r.1
  let sel (c : CmpOp) (a b t e : Arg Val i32) (k : Val i32 → Expr Val Cont [i64]) :=
    .group (sig := [[i32]]) (fun _J => .cons (fun v => k v.1) .nil) fun J =>
    .let_ (c32 c a b) fun p => .jnz (.var p.1) (.jump J.1 (t, ())) (.jump J.1 (e, ()))
  fld i64 928 fun ld1 =>
  .call (as := [i64]) (bs := [i64]) "kitten_max_vars" (.var ld1, ()) fun r2 =>
  .let_ (tr r2.1) fun x3 => .let_ (c32 .eq (.var x3.1) (.imm 0)) fun x4 =>
  .jnz (.var x4.1) (.ret (.imm 0, ()))
  (.let_ (Op.mk (.mul i32) (.var x3.1, .imm 3, ())) fun x6 =>
  fld i64 432 fun ld8 =>
  idxS ld8 0 fun x11 => .load i32 (.var x11) fun ld12 => .let_ (zx (.var ld12)) fun x13 =>
  idxS ld8 1 fun x16 => .load i32 (.var x16) fun ld17 => .let_ (zx (.var ld17)) fun x18 =>
  .let_ (sx (.imm 32)) fun x19 => .let_ (o64 (.shl i64) (.var x18.1) (.var x19.1)) fun x20 =>
  .let_ (o64 (.or i64) (.var x13.1) (.var x20.1)) fun x21 =>
  .let_ (o64 (.add i64) (.var x21.1) (.imm 1)) fun x22 =>
  idxS ld8 0 fun x25 => .let_ (tr x22.1) fun x26 => .store (.var x26.1) (.var x25)
  (idxS ld8 1 fun x30 => .let_ (sx (.imm 32)) fun x31 =>
    .let_ (o64 (.lshr i64) (.var x22.1) (.var x31.1)) fun x32 =>
    .let_ (tr x32.1) fun x33 => .store (.var x33.1) (.var x30)
  (idxS ld8 2 fun x37 => .let_ (tr x21.1) fun x38 => .store (.var x38.1) (.var x37)
  (idxS ld8 3 fun x42 => .let_ (sx (.imm 32)) fun x43 =>
    .let_ (o64 (.lshr i64) (.var x21.1) (.var x43.1)) fun x44 =>
    .let_ (tr x44.1) fun x45 => .store (.var x45.1) (.var x42)
  (idxZ ld8 (.imm 28) fun x49 => .load i32 (.var x49) fun ld50 =>
  sel .ugt (.var ld50) (.imm 5) (.imm 5) (.var ld50) fun v51 =>
  .let_ (Op.mk (.shl i32) (.imm 256, .var v51, ())) fun x52 =>
  .let_ (Op.mk (.shl i32) (.imm 1024, .var v51, ())) fun x53 =>
  sel .ugt (.var v51) (.imm 0) (.imm 3) (.imm 2) fun v54 =>
  fld i64 848 fun ld56 => fld i64 864 fun ld58 => fld i64 416 fun ld60 =>
  fld i64 768 fun ld62 => fld i64 104 fun ld64 => fld i64 120 fun ld66 =>
  fld i64 112 fun ld68 => fld i64 64 fun ld70 => fld i64 136 fun ld72 =>
  fld i64 800 fun ld74 => fld i64 816 fun ld76 =>
  sel .ult (.var x3.1) (.var x52.1) (.var x3.1) (.var x52.1) fun v77 =>
  sel .ult (.var x6.1) (.var x53.1) (.var x6.1) (.var x53.1) fun v78 =>
  .call (as := [i64, i32]) (bs := []) "kitten_init" (.var hp, .var x3.1, ()) fun _ =>
  fld i64 920 fun ld81 => .let_ (Op.mk (.shl i32) (.var x3.1, .imm 1, ())) fun x82 =>
  .let_ (Op.mk (.add i32) (.imm 1280, .var x82.1, ())) fun x83 =>
  idxZ ld81 (.var x83.1) fun x86 => idxS x86 25 fun x89 => .store (t := i32) (.imm 0) (.var x89)
  (fld i64 920 fun ld92 => idxZ ld92 (.imm 1280) fun x95 =>
  idxS ld8 35 fun x98 => .store (t := i32) (.imm 0) (.var x98)
  (idxS ld56 0 fun x102 => .store (.var root_v) (.var x102)
  (idxS x95 0 fun x106 => .store (t := i32) (.imm 4294967295) (.var x106)
  (idxZ ld58 (.var root_v) fun x110 => .store (t := i32) (.imm 1) (.var x110)
  (coneJdLoopExpr hp ld8 ld70 ld74 ld76 ld58 ld72 ld56 ld60 ld64 ld66 ld68 x95 x86
    (.var ld62) x3.1 v54 v77 v78))))))))))

local syntax "cone_unfold1" : tactic
local macro_rules | `(tactic| cone_unfold1) => `(tactic| first
  | rw [coneJdLoopExpr.eq_def] | rw [coneExitGu4Expr.eq_def] | rw [coneExitShrinkExpr.eq_def]
  | rw [coneExitSweptExpr.eq_def] | rw [coneLayerLoopExpr.eq_def] | rw [coneWatchLoopExpr.eq_def]
  | rw [coneOccWatchBodyExpr.eq_def] | rw [coneOccClauseExpr.eq_def] | rw [coneOccScanExpr.eq_def]
  | rw [coneOccDropGarbExpr.eq_def] | rw [coneBinWatchBodyExpr.eq_def]
  | rw [coneBinWatchAdd2Expr.eq_def] | rw [coneBinUnitCallExpr.eq_def]
  | rw [coneAddClauseBlockExpr.eq_def] | rw [coneOccAddClauseBlockExpr.eq_def]
  | rw [coneRollbackLoopExpr.eq_def])

private theorem cone_body_eq (hp : Val i64) (root_v : Val i32) :
    kissat_sweep_add_cone_body Val Cont (hp, root_v, ()) = coneEntryExpr hp root_v := by
  rw [kissat_sweep_add_cone_body.eq_def, coneEntryExpr.eq_def]
  repeat (first | cone_p1 | cone_unfold1)

/-- FrameCalc WP soundness proof for `kissat_sweep_add_cone`. -/
public theorem kissat_sweep_add_cone_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hInit : Γ.Has "kitten_init" sweepKittenInitSpec)
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ args m Q X, sweepConeSpec args m Q X →
      Func.wp Γ kissat_sweep_add_cone_body args m Q X := by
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
  unfold Func.wp; rw [cone_body_eq]; dsimp only [coneEntryExpr]; sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
  apply cone_kitten_max_vars_use
  have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    intro h0; have h1 := congrArg BitVec.toNat h0; have := hmv_bounds.1
    rw [hmv_eq, hmv_nat, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1; omega
  rw [ArrSet.extract (a := .glue_used) (by decide : .glue_used ∈ sweepConeArrs)] at hm0
  dsimp only [arrAtom] at hm0; simp only [sep_assoc] at hm0
  sym => fsteps_nogrp; ftactic =>
  rename_i _ pk0 hpk0 hlen0' _ _ pk1 hpk1 hlen1' _ _ pk2 hpk2 hlen2' _ m_gu gu0 hgu0_def hgu0_len
    hm_gu
  have hgu0_len64 : gu0.length = 64 := by
    rw [hgu0_len, hlen2', hlen1', hlen0', hgu_len0]
  have hgu0_oth : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → gu0[i]? = vs0.glue_used[i]? := by
    intro i _ h0' h1' h2' h3'; rw [hgu0_def, hpk2, hpk1, hpk0]
    simp only [List.getElem?_set_ne (Ne.symm h3'), List.getElem?_set_ne (Ne.symm h2'),
      List.getElem?_set_ne (Ne.symm h1'), List.getElem?_set_ne (Ne.symm h0')]
  have hclean_gu0 : KittenHwmClean L (gu0[33]?.getD 0#32)
      (kittenStateOfScratch L vs0.scratch_buf) := by
    rw [hgu0_oth 33 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hclean0
  refine wp_join_group (ts := [i32]) (fun (_, ()) m1 => m1 = m_gu) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)
  rintro _ ⟨comp, ⟨⟩⟩ m1 rfl; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (dlim, ()) m2 => dlim.toNat ≤ 3 ∧ m2 = m_gu) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => first | exact rfl | exact ⟨by decide, rfl⟩)
  rintro _ ⟨dlim, ⟨⟩⟩ m2 ⟨hdlim_le, rfl⟩; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (_, ()) m3 => m3 = m_gu) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)
  rintro _ ⟨mvC, ⟨⟩⟩ m3 rfl; sym => fsteps_nogrp; ftactic =>
  refine wp_join_group (ts := [i32]) (fun (_, ()) m4 => m4 = m_gu) ?_
    (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)
  rintro _ ⟨mcC, ⟨⟩⟩ m4 rfl
  let vs_gu0 := vs0.set .glue_used gu0
  have hrest_gu : ArrSet h (sweepConeArrs.erase .glue_used) vs_gu0 =
      ArrSet h (sweepConeArrs.erase .glue_used) vs0 :=
    ArrSet.congr_vals fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl
  have hm_gu_full : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_gu0 ⋆ R) m_gu := by
    rw [ArrSet.extract (h := h) (a := .glue_used) (by decide : .glue_used ∈ sweepConeArrs),
      hrest_gu]
    simp only [arrAtom, show vs_gu0.glue_used = gu0 from rfl]; exact sep_cast hm_gu (by ac_rfl)
  clear hm_gu
  rw [cone_arrSet_carve_init h vs_gu0] at hm_gu_full
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hInit
  refine ⟨h, gu0, vs0.scratch_buf,
    ArrSet h [.values, .flags, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk,
      .shrink_stk, .work_stk1, .tarjan_mark] vs_gu0 ⋆ R,
    hgu0_len64, hscr_len0, hb.scratch_cap_lt, hmin, by rw [hmv_eq, hmv_nat]; exact le_refl _,
    hclean_gu0,
    sep_cast hm_gu_full (by
      dsimp only [FullHdr.At]
      simp only [show vs_gu0.glue_used = gu0 from rfl,
        show vs_gu0.scratch_buf = vs0.scratch_buf from rfl]; ac_rfl), ?_⟩
  intro gu1 scr1 m1 hinit hm1
  have hinit' : KittenInitFullPost h L.mv32 gu0 vs0.scratch_buf gu1 scr1 := by
    simpa only [hmv_eq] using hinit
  obtain ⟨h25_lt, h1280_lt, hlen1, hro1, hgu1, hsw1, hcone1⟩ :=
    cone_init_ok hb hmin hdense hlen0 hroot htmk0 hgu0_len64 hgu0_oth hinit'
  let scr2 := (scr1.set (L.k6Base + 25) 0#32).set 1280 0xFFFFFFFF#32
  let gu2 := gu1.set 35 0#32
  let vs1 : ArrVals :=
    (((vs0.set .work_stk1 (vs0.work_stk1.set 0 root_v)).set .tarjan_mark
      (vs0.tarjan_mark.set root_v.toNat 1#32)).set .glue_used gu2).set .scratch_buf scr2
  have hk_raw : h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + ((BitVec.ofNat 64
      (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 <<< (1 : Nat))) * 4 =
      L.kPtr h.scratch_buf := hmv_eq ▸ hkPtr
  have hk25_raw := hk_raw ▸ cone_k_elem_ptr L hL h.scratch_buf 25 (by decide)
  have h0_ws : (BitVec.signExtend 64 (0 : BitVec 32)).toNat < vs0.work_stk1.length := by
    rw [hws_len0]; have := hroot; have := hb.dense.cur_vars_le; simp; omega
  have hrt_tm : (BitVec.setWidth 64 root_v).toNat < vs0.tarjan_mark.length := by
    rw [htm_len0, cone_sw64]; have := hroot; have := hb.dense.cur_vars_le; simp; omega
  have h35_gu1 : 35 < gu1.length := by rw [hinit.gu_len]; decide
  have hm1_u : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs
      ((vs0.set .glue_used gu1).set .scratch_buf scr1) ⋆ R) m1 := by
    have hrest2 :
        ArrSet h [.values, .flags, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk,
          .shrink_stk, .work_stk1, .tarjan_mark] ((vs0.set .glue_used gu1).set .scratch_buf scr1) =
        ArrSet h [.values, .flags, .tmp_lits, .watch_vec, .repr, .arena, .watch_stk,
          .shrink_stk, .work_stk1, .tarjan_mark] vs_gu0 :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | exact absurd ha (by decide) | rfl
    rw [cone_arrSet_carve_init, hrest2]
    exact sep_cast hm1 (by simp only [ArrVals.set, sep_assoc])
  clear hm1
  rw [cone_arrSet_unfold] at hm1_u; dsimp only [ArrVals.set] at hm1_u
  have h25_scr := h25_lt; have h1280_scr : 1280 < (scr1.set (L.k6Base + 25) 0#32).length := by
    rw [List.length_set]; exact h1280_lt
  apply cone_init_post_beta
  sym => fsteps_nogrp; ftactic =>
  rename_i _ pk_s1 hpk_s1 _ _ _ pk_g2 hpk_g2 _ _ _ pk_ws hpk_ws _ _ _ pk_s2 hpk_s2 _ _
    m_d pk_tm hpk_tm _ hm_d
  have hmd_full : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m_d := by
    rw [cone_arrSet_unfold]
    dsimp only [FullHdr.At, vs1, ArrVals.set, scr2, gu2, L, KittenLayout.k6Base, kittenLayoutOfCap]
    rw [hpk_s1] at hpk_s2
    rw [← hpk_tm, ← hpk_ws, ← hpk_g2, ← hpk_s2]
    exact sep_cast hm_d (by simp only [sep_assoc])
  have hjd := cone_jd_loop_wp (Q := Q) (X := X) (aSwMax := .var h.max_vars)
    (mvC := mvC) (mcC := mcC) hAddImp hFwdMark hArenaNext hb hmin hlen0 hdwatches rfl hk_raw rfl
    (hmv_eq ▸ hmv_nat) hdlim_le hlen1 hro1 hgu1 hsw1 hcone1 hmd_full hQ
  refine Eq.mpr (congrArg (fun e : Expr Val Cont [i64] => wp Γ Q X e m_d) ?_) hjd
  rw [hk_raw]; rfl

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
