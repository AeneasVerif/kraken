/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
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
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_add_cone` (`Proofs.Sweep.kissat_sweep_add_cone`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
  LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
  LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Kitten
  LeanQbe.T.Examples.Kissat.Spec.Sweep LeanQbe.T.Examples.Kissat.Src.Sweep
  LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Kitten
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

private c0_subexpr_slice! coneEntrySlice from kissat_sweep_add_cone_body at []
  cut [k_mv at [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_group, body 0, body 0]]
private c0_subexpr! coneFromMvSub from kissat_sweep_add_cone_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_group, body 0, body 0]
private c0_subexpr! conePostMvSub from coneFromMvSub at
  [to_group, body 0, to_group, body 0, body 0, body 0, body 0]
private c0_subexpr_slice! conePreInitSlice from conePostMvSub at []
  cut [k_after_init at [to_call "kitten_init", callSkip]]
private c0_subexpr! coneAfterInitSub from conePostMvSub at [to_call "kitten_init", callSkip]
private c0_subexpr_slice! coneAfterInitSlice from coneAfterInitSub at [] cut [k_jd at [to_group]]
private c0_subexpr! coneJdLoopSub from coneAfterInitSub at [to_group]
private c0_subexpr_slice! coneJdLoopSlice from coneJdLoopSub at []
  cut [k_gu4 at [body 0, body 0],
       k_ll at [body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT, to_group]]
private c0_subexpr_slice! coneExitGu4Slice from coneJdLoopSub at [body 0, body 0]
  cut [k_done at [to_group, body 0]]
private c0_subexpr_slice! coneExitShrinkSlice from coneJdLoopSub at [body 0, body 0, to_group,
  body 0] cut [k_done at [to_group, body 0, to_group, body 0]]
private c0_subexpr! coneExitSweptSub from coneJdLoopSub at
  [body 0, body 0, to_group, body 0, to_group, body 0, to_group, body 0]
private c0_subexpr_slice! coneExitSweptSlice from coneExitSweptSub at []
  cut [k_done at [body 0], k_ovf at [entry, to_jnz, jnzT], k_fast at [entry, to_jnz, jnzF]]
private c0_subexpr! coneExitSweptOvfSub from coneExitSweptSub at [entry, to_jnz, jnzT]
private c0_subexpr! coneExitSweptFastSub from coneExitSweptSub at [entry, to_jnz, jnzF]
private c0_subexpr! coneExitRetSub from coneExitSweptSub at [body 0]
private c0_subexpr! coneLayerLoopSub from coneJdLoopSub at
  [body 0, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT, to_group]
private c0_subexpr_slice! coneLayerLoopSlice from coneLayerLoopSub at []
  cut [k_d1 at [body 0, to_jnz, jnzT, to_jnz, jnzT],
       k_d2 at [body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF],
       k_d3 at [body 0, to_jnz, jnzF],
       k_wl at [body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT,
         to_jnz, jnzF, to_group]]
private c0_subexpr! coneWatchLoopSub from coneLayerLoopSub at
  [body 0, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT, to_group, body 0, to_jnz, jnzT, to_jnz, jnzF,
    to_group]
private c0_subexpr_slice! coneWatchLoopSlice from coneWatchLoopSub at []
  cut [k_exit at [body 0],
       k_bin at [entry, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
       k_occ at [entry, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]]
private c0_subexpr! coneOccWatchBodySub from coneWatchLoopSub at
  [entry, body 0, to_jnz, jnzT, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]
private c0_subexpr_slice! coneOccWatchBodySlice from coneOccWatchBodySub at []
  cut [k_brk at [to_jnz, jnzT], k_c1 at [to_jnz, jnzF, to_jnz, jnzT],
       k_c2 at [to_jnz 2, jnzF, to_jnz, jnzT], k_c3 at [to_jnz 3, jnzF, to_jnz, jnzT],
       k_c4 at [to_jnz 4, jnzF, to_jnz, jnzT], k_occ at [to_jnz 5, jnzF]]
private c0_subexpr! coneOccClauseSub from coneOccWatchBodySub at [to_jnz 5, jnzF]
private c0_subexpr_slice! coneOccClauseSlice from coneOccClauseSub at []
  cut [k_drop at [body 0, to_jnz, jnzT, body 0, to_jnz, jnzF],
       k_add at [body 0, to_jnz, jnzF, body 0], k_scan at [entry]]
private c0_subexpr! coneOccScanSub from coneOccClauseSub at [entry]
private c0_subexpr_slice! coneOccScanLoopSlice from coneOccScanSub at []
  cut [k_iter at [body 0, to_jnz, jnzT], k_done at [body 0, to_jnz, jnzF]]
private c0_subexpr! coneOccScanIterSub from coneOccScanSub at [body 0, to_jnz, jnzT]
private c0_subexpr_slice! coneOccScanValSlice from coneOccScanIterSub at []
  cut [k_garb at [to_jnz, jnzT], k_nonpos at [to_jnz, jnzF]]
private c0_subexpr_slice! coneOccDropGarbSlice from coneOccScanIterSub at [to_jnz, jnzT]
  cut [k_done at [to_group, body 0]]
private c0_subexpr! coneOccScanNonposSub from coneOccScanIterSub at [to_jnz, jnzF]
private c0_subexpr_slice! coneOccScanNonposSlice from coneOccScanNonposSub at []
  cut [k_drop2 at [entry, to_jnz, jnzT, to_jnz, jnzT],
       k_drop3 at [entry, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT],
       k_var at [entry, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]]
private c0_subexpr! coneOccScanVarSub from coneOccScanNonposSub at
  [entry, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_group]
private c0_subexpr_slice! coneOccScanVarSlice from coneOccScanVarSub at []
  cut [k_tmp at [body 0], k_drop4 at [entry, to_jnz, jnzT, to_jnz, jnzT],
       k_push at [entry, to_jnz, jnzT, to_jnz, jnzF]]
private c0_subexpr! coneOccScanTmpSub from coneOccScanVarSub at [body 0]
private c0_subexpr! coneOccScanPushSub from coneOccScanVarSub at [entry, to_jnz, jnzT, to_jnz, jnzF]
private theorem coneOccScanVarSub_decomp (pWs pTmk pTmp : Val i64) (mvAlloc : Val i32)
    (pKimp : Val i64) (limW : Val .bool) (Jcl : Tup Cont [[i32, .bool, .bool, i32, i32]])
    (nv cnt idx lit_k : Val i32) (Jn : Tup Cont [[i32, .bool, .bool, i32]]) (lv tm : Val i32) :
    coneOccScanVarSub pWs pTmk pTmp mvAlloc pKimp limW Jcl nv cnt idx lit_k Jn lv tm =
      coneOccScanVarSlice mvAlloc limW nv tm (fun nv_u lim_u drop_u =>
          coneOccScanTmpSub pTmk pTmp cnt lit_k Jn lv nv_u lim_u drop_u)
        (Expr.jump Jcl.1 (Arg.var nv, Arg.imm true, Arg.imm true, Arg.var cnt, Arg.var idx, ()))
        (fun Ju => coneOccScanPushSub pWs pTmk pKimp limW nv lv Ju) := rfl
private theorem coneOccScanNonposSub_decomp (pWs pTmk pTmp pFl pRepr : Val i64)
    (mvAlloc : Val i32) (pKimp : Val i64) (limW : Val .bool)
    (Jcl : Tup Cont [[i32, .bool, .bool, i32, i32]]) (Jscan : Tup Cont [[i32, i32, i32]])
    (nv cnt idx lit_k : Val i32) (v : Val i8) :
    coneOccScanNonposSub pWs pTmk pTmp pFl pRepr mvAlloc pKimp limW Jcl Jscan nv cnt idx lit_k v =
      coneOccScanNonposSlice pTmk pFl pRepr limW Jscan nv cnt idx lit_k v
        (Expr.jump Jcl.1 (Arg.var nv, Arg.var limW, Arg.imm true, Arg.var cnt, Arg.var idx, ()))
        (Expr.jump Jcl.1 (Arg.var nv, Arg.var limW, Arg.imm true, Arg.var cnt, Arg.var idx, ()))
        (fun Jn lv tm =>
          coneOccScanVarSub pWs pTmk pTmp mvAlloc pKimp limW Jcl nv cnt idx lit_k Jn lv tm) := rfl
private theorem coneOccScanIterSub_decomp
    (pH pWs pTmk pAr pVals pTmp pFl pRepr : Val i64) (mvAlloc : Val i32) (pKimp : Val i64)
    (limW : Val .bool) (cr sz : Val i32)
    (Jcl : Tup Cont [[i32, .bool, .bool, i32, i32]]) (Jscan : Tup Cont [[i32, i32, i32]])
    (nv cnt idx : Val i32) :
    coneOccScanIterSub pH pWs pTmk pAr pVals pTmp pFl pRepr mvAlloc pKimp limW cr sz Jcl Jscan
        nv cnt idx = coneOccScanValSlice pAr pVals cr idx (coneOccDropGarbSlice pH pAr cr sz
          (Expr.jump Jcl.1 (Arg.var nv, Arg.var limW, Arg.imm true, Arg.var cnt, Arg.var idx, ())))
        (fun lit_k v => coneOccScanNonposSub pWs pTmk pTmp pFl pRepr mvAlloc pKimp limW Jcl Jscan
            nv cnt idx lit_k v) := rfl
private theorem coneOccScanSub_decomp (pH pWs pTmk pAr pVals pTmp pFl pRepr : Val i64)
    (mvAlloc : Val i32) (pKimp : Val i64) (nvW : Val i32) (limW : Val .bool) (cr sz : Val i32)
    (Jcl : Tup Cont [[i32, .bool, .bool, i32, i32]]) :
    coneOccScanSub pH pWs pTmk pAr pVals pTmp pFl pRepr mvAlloc pKimp nvW limW cr sz Jcl =
      coneOccScanLoopSlice nvW sz (fun Jscan nv cnt idx =>
          coneOccScanIterSub pH pWs pTmk pAr pVals pTmp pFl pRepr mvAlloc pKimp limW cr sz
            Jcl Jscan nv cnt idx) (fun nv cnt idx =>
          Expr.jump Jcl.1 (Arg.var nv, Arg.var limW, Arg.imm false, Arg.var cnt, Arg.var idx,
            ())) := rfl
private theorem coneOccClauseSub_decomp
    (pH pWs pTmk pSwRefs swMax pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mvAlloc : Val i32) (pK pKimp : Val i64)
    (Jw : Tup Cont [[i64, .bool, i32, i32, .bool, i64]])
    (swN : Val i64) (swOvf : Val .bool) (nvW ncW : Val i32) (limW : Val .bool)
    (Jc : Tup Cont [[i64, .bool, i32, i32, .bool, i64]])
    (cr : Val i32) (p2 : Val i64) (sz : Val i32) :
    coneOccClauseSub pH pWs pTmk pSwRefs swMax pAr pVals pTmp pFl pRepr mvC mvAlloc pK pKimp
      Jw swN swOvf nvW ncW limW Jc cr p2 sz =
    coneOccClauseSlice pH pWs pTmk pSwRefs swMax pAr pTmp mvC pK swN swOvf nvW ncW cr
      (fun lim' nvr => Expr.jump Jw.1 (Arg.var swN, Arg.var swOvf, Arg.var nvr, Arg.var ncW,
        Arg.var lim', Arg.var p2, ()))
      (fun swN' swOvf' nv' nc' lim' => Expr.jump Jc.1 (Arg.var swN', Arg.var swOvf', Arg.var nv',
        Arg.var nc', Arg.var lim', Arg.var p2, ()))
      (fun Jcl => coneOccScanSub pH pWs pTmk pAr pVals pTmp pFl pRepr mvAlloc pKimp nvW limW cr
        sz Jcl) := rfl
private theorem coneOccWatchBodySub_decomp
    (pH pWs pTmk pSwRefs swMax pWstk pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mvAlloc : Val i32) (pK pKimp pWEnd : Val i64)
    (Jwe Jw : Tup Cont [[i64, .bool, i32, i32, .bool, i64]])
    (swN : Val i64) (swOvf : Val .bool) (nvW ncW : Val i32) (limW : Val .bool) (p1 : Val i64)
    (Jc : Tup Cont [[i64, .bool, i32, i32, .bool, i64]]) :
    coneOccWatchBodySub pH pWs pTmk pSwRefs swMax pWstk pAr pVals pTmp pFl pRepr mvC mvAlloc pK
      pKimp pWEnd Jwe Jw swN swOvf nvW ncW limW p1 Jc = coneOccWatchBodySlice pH pWstk pAr pWEnd p1
      (Expr.jump Jwe.1 (Arg.var swN, Arg.var swOvf, Arg.var nvW, Arg.var ncW, Arg.var limW,
        Arg.var p1, ()))
      (fun p2 => Expr.jump Jw.1 (Arg.var swN, Arg.var swOvf, Arg.var nvW, Arg.var ncW,
        Arg.var limW, Arg.var p2, ()))
      (fun p2 => Expr.jump Jw.1 (Arg.var swN, Arg.var swOvf, Arg.var nvW, Arg.var ncW,
        Arg.var limW, Arg.var p2, ()))
      (fun p2 => Expr.jump Jw.1 (Arg.var swN, Arg.var swOvf, Arg.var nvW, Arg.var ncW,
        Arg.var limW, Arg.var p2, ()))
      (fun p2 => Expr.jump Jw.1 (Arg.var swN, Arg.var swOvf, Arg.var nvW, Arg.var ncW,
        Arg.var limW, Arg.var p2, ()))
      (fun cr p2 sz => coneOccClauseSub pH pWs pTmk pSwRefs swMax pAr pVals pTmp pFl pRepr
        mvC mvAlloc pK pKimp Jw swN swOvf nvW ncW limW Jc cr p2 sz) := rfl
private theorem coneWatchLoopSub_decomp
    (pH pWs pTmk pSwRefs swMax pWstk pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mvAlloc : Val i32) (pK pKimp : Val i64)
    (layerStart cv curTmk : Val i32) (Jpol : Tup Cont [[i64, .bool, i32, i32, .bool, i32]])
    (swN0 : Val i64) (swOvf0 : Val .bool) (nv0 nc0 : Val i32) (lim0 : Val .bool)
    (pol lit : Val i32) (pOff pWEnd : Val i64) :
    coneWatchLoopSub pH pWs pTmk pSwRefs swMax pWstk pAr pVals pTmp pFl pRepr mvC mvAlloc pK
      pKimp layerStart cv curTmk Jpol swN0 swOvf0 nv0 nc0 lim0 pol lit pOff pWEnd =
    coneWatchLoopSlice pWstk swN0 swOvf0 nv0 nc0 lim0 pOff pWEnd (fun sN' sO' nv' nc' lim' =>
        Expr.let_ (Op.mk (.add i32) (Arg.var pol, Arg.imm 1, ())) fun pol1 =>
        Expr.jump Jpol.1 (Arg.var sN', Arg.var sO', Arg.var nv', Arg.var nc', Arg.var lim',
          Arg.var pol1.1, ())) (fun Jwe Jw sN sO nv nc lim w0 p1 Jc =>
        coneBinWatchBodyExpr pH pVals pFl pRepr pTmk pTmp pWs pKimp pK w0 p1
          (Arg.var pol) (Arg.var lit) (Arg.var cv) (Arg.var curTmk) (Arg.var mvAlloc)
          (Arg.var mvC) (Arg.var layerStart) nv nc lim
          (fun nv' nc' lim' => Expr.jump Jw.1 (Arg.var sN, Arg.var sO, Arg.var nv', Arg.var nc',
            Arg.var lim', Arg.var p1, ()))
          (fun nv' nc' lim' => Expr.jump Jc.1 (Arg.var sN, Arg.var sO, Arg.var nv', Arg.var nc',
            Arg.var lim', Arg.var p1, ()))
          (fun nv' nc' => Expr.jump Jwe.1 (Arg.var sN, Arg.var sO, Arg.var nv', Arg.var nc',
            Arg.imm true, Arg.var p1, ()))) (fun Jwe Jw sN sO nv nc lim p1 Jc =>
        coneOccWatchBodySub pH pWs pTmk pSwRefs swMax pWstk pAr pVals pTmp pFl pRepr
          mvC mvAlloc pK pKimp pWEnd Jwe Jw sN sO nv nc lim p1 Jc) := rfl
private theorem coneLayerLoopSub_decomp
    (pH pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mcC mvAlloc : Val i32) (pK pKimp : Val i64)
    (Jd : Tup Cont [[i64, .bool, i32, i32, i32, i32, .bool]])
    (swN0 : Val i64) (swOvf0 : Val .bool) (nv0 nc0 qi0 : Val i32) (lim0 : Val .bool)
    (dep1 : Val i32) :
    coneLayerLoopSub pH pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr
      mvC mcC mvAlloc pK pKimp Jd swN0 swOvf0 nv0 nc0 qi0 lim0 dep1 =
    coneLayerLoopSlice pWs pTmk pWvec mcC swN0 swOvf0 nv0 nc0 qi0 lim0
      (fun sN' sO' nv' nc' qi' lim' =>
        Expr.jump Jd.1 (Arg.var sN', Arg.var sO', Arg.var nv', Arg.var nc', Arg.var qi',
          Arg.var dep1, Arg.var lim', ())) (fun sN' sO' nv' nc' qi' lim' =>
        Expr.jump Jd.1 (Arg.var sN', Arg.var sO', Arg.var nv', Arg.var nc', Arg.var qi',
          Arg.var dep1, Arg.var lim', ())) (fun sN' sO' nv' nc' qi' lim' =>
        Expr.jump Jd.1 (Arg.var sN', Arg.var sO', Arg.var nv', Arg.var nc', Arg.var qi',
          Arg.var dep1, Arg.var lim', ())) (fun cv curTmk Jpol sN sO nv nc lim pol lit wOff wEnd =>
        coneWatchLoopSub pH pWs pTmk pSwRefs swMax pWstk pAr pVals pTmp pFl pRepr
          mvC mvAlloc pK pKimp qi0 cv curTmk Jpol sN sO nv nc lim pol lit wOff wEnd) := rfl
private theorem coneExitSweptSub_decomp (pH pSwRefs pAr swN : Val i64) (swOvf : Val .bool)
    (nv nc : Val i32) : coneExitSweptSub pH pSwRefs pAr swN swOvf nv nc =
      coneExitSweptSlice swOvf (coneExitRetSub nv nc)
        (fun Jdone => coneExitSweptOvfSub pH pAr Jdone)
        (fun Jdone => coneExitSweptFastSub pSwRefs pAr swN Jdone) := rfl
private theorem coneJdLoopSub_decomp (pH pGu : Val i64) (dlim : Val i32)
    (pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mcC mvAlloc : Val i32) (pK pKimp : Val i64) :
    coneJdLoopSub pH pGu dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr
      mvC mcC mvAlloc pK pKimp = coneJdLoopSlice dlim mcC (fun swN swOvf nv nc =>
        coneExitGu4Slice pGu <| coneExitShrinkSlice pGu pK <|
        coneExitSweptSub pH pSwRefs pAr swN swOvf nv nc) (fun Jd swN swOvf nv nc qi lim dep1 =>
        coneLayerLoopSub pH pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr
          mvC mcC mvAlloc pK pKimp Jd swN swOvf nv nc qi lim dep1) := rfl
private theorem coneAfterInitSub_decomp (hp : Val i64) (root_v mv : Val i32) (pGu : Val i64)
    (dlim : Val i32) (pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mcC mvAlloc : Val i32) :
    coneAfterInitSub hp root_v mv pGu dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp
        pFl pRepr mvC mcC mvAlloc = coneAfterInitSlice hp root_v mv pGu pWs pTmk fun pK pKimp =>
        coneJdLoopSub hp pGu dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr
          mvC mcC mvAlloc pK pKimp := rfl
private theorem conePostMvSub_decomp (hp : Val i64) (root_v mv : Val i32) (pGu : Val i64)
    (dlim : Val i32) (pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr : Val i64)
    (mvC mcC mvAlloc : Val i32) :
    conePostMvSub hp root_v mv pGu dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp
        pFl pRepr mvC mcC mvAlloc = conePreInitSlice hp mvAlloc
        (coneAfterInitSub hp root_v mv pGu dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals
          pTmp pFl pRepr mvC mcC mvAlloc) := rfl
private theorem cone_body_eq (hp : Val i64) (root_v : Val i32) :
    kissat_sweep_add_cone_body Val Cont (hp, root_v, ()) =
      coneEntrySlice hp (fun mv pGu vlim dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals
        pTmp pFl pRepr mvC mcC => coneMvAllocExpr hp mv vlim fun mvAlloc =>
          conePostMvSub hp root_v mv pGu dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals
            pTmp pFl pRepr mvC mcC mvAlloc) := by
  refine (coneEntrySlice_eq hp root_v).trans (congrArg (coneEntrySlice hp) ?_)
  funext mv pGu vlim dlim pWs pTmk pSwRefs swMax pWvec pWstk pAr pVals pTmp pFl pRepr mvC mcC
  dsimp only; rfl
set_option allowUnsafeReducibility true in
attribute [irreducible] coneOccScanVarSub coneOccScanNonposSub coneOccScanIterSub coneOccScanSub
  coneOccClauseSub coneOccWatchBodySub coneWatchLoopSub coneLayerLoopSub coneExitSweptSub
  coneJdLoopSub coneAfterInitSub conePostMvSub coneFromMvSub

/-! ## 2. `O(1)` Direct `wp` Combinators & Occurrence Scan Pure Helpers -/

private theorem cn_lt31_db {x mv : Nat} (hx : x < mv) (hmv : mv < 2 * dimacsBound) : x < 2 ^ 31 :=
  Nat.lt_trans hx (Nat.lt_trans hmv (by decide))
private theorem cn_lt61_db {x mv : Nat} (hx : x < mv) (hmv : mv < 2 * dimacsBound) : x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans hmv (by decide))
private theorem cn_lt61_dim {x cap : Nat} (hx : x < cap) (hcap : cap < dimacsBound) : x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans hcap (by decide))
private theorem cn_sub_lt_sub {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1
private theorem cn_2mul_add_div2 (a b : Nat) (hb : b < 2) : (2 * a + b) / 2 = a := by
  rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hb, Nat.add_zero]
private theorem cn_2mul_add_mod2 (a b : Nat) (hb : b < 2) : (2 * a + b) % 2 = b := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
private theorem cn_2mul_lt_of_lt {a b : Nat} (h : a < b) (c : Nat) (hc : c < 2) :
    2 * a + c < 2 * b :=
  Nat.lt_of_lt_of_le ((Nat.mul_add 2 a 1).symm ▸ Nat.add_lt_add_left hc (2 * a))
    (Nat.mul_le_mul_left 2 h)
private theorem cn_bv32_shl1 {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx Nat.zero_lt_two)
      (by decide : 2 * 2 ^ 31 ≤ 2 ^ 32))]
private theorem cn_lt_2mv {x mv : Nat} (h : x < mv) : x < 2 * mv :=
  Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_left mv Nat.zero_lt_two)
private theorem cn_bv64_shl1_32 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat := by
  rw [show BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 = BitVec.setWidth 64 x <<< (1 : Nat)
      from rfl, BitVec.toNat_shiftLeft, Proofs.Common.bv32_setWidth64_toNat, Nat.shiftLeft_eq,
    Nat.mul_comm, Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) (by decide))]
private theorem cn_bv64_shl1_32_add1 (x : BitVec 32) :
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_add, cn_bv64_shl1_32, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left x.isLt Nat.zero_lt_two) 1) (by decide))]
private theorem cn_bv32_ne0_pos {x : BitVec 32} (h : x ≠ 0#32) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (BitVec.eq_of_toNat_eq h0)
private theorem cn_bv32_add1_of_lt {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h y.isLt)]
private theorem cn_bv32_add1_le {x y : BitVec 32} (h : x.toNat < y.toNat) :
    (x + 1#32).toNat ≤ y.toNat := cn_bv32_add1_of_lt h ▸ h
private theorem cn_bv32_add1_dec {x y : BitVec 32} (h : x.toNat < y.toNat) :
    y.toNat - (x + 1#32).toNat < y.toNat - x.toNat :=
  cn_bv32_add1_of_lt h ▸ cn_sub_lt_sub (Nat.lt_succ_self _) h
private theorem cn_bv64_add1_of_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h y.isLt)]
private theorem cn_2l1_lt {l cv mv : Nat} (hl : l < 2 * cv) (hcv : cv ≤ mv) :
    2 * l + 1 < 4 * mv := by
  have h1 : 2 * l + 2 = 2 * (l + 1) := (Nat.mul_add 2 l 1).symm
  exact Nat.lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left (by decide : 1 < 2) (2 * l))
    (by rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv)))
private theorem cn_4mv_lt61 {x mv : Nat} (hx : x < 4 * mv) (hmv : mv < 2 * dimacsBound) :
    x < 2 ^ 61 :=
  Nat.lt_trans hx (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmv (by decide)) (by decide))
private theorem cone_carve1 (tag : ArrayFieldTag) (hmem : tag ∈ sweepConeArrs)
    (h : FullHdr) (vs : ArrVals) : ArrSet h sweepConeArrs vs =
      (arrAtom h tag vs ⋆ ArrSet h (sweepConeArrs.filter (· ≠ tag)) vs) := by
  simpa only [ArrSet.cons, ArrSet.nil, sep_emp, List.mem_singleton] using
    ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs) [tag]
      (by simp [hmem]) sweepConeArrs_nodup (by simp)
private theorem cone_addr_u64 (p i : BitVec 64) {idx : Nat} (hi : i.toNat = idx) :
    p + i * 4#64 = p + BitVec.ofNat 64 (4 * idx) := by
  rw [← hi, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_mul_ofNat]
private theorem cone_addr_u32 (p : BitVec 64) (i : BitVec 32) {idx : Nat} (hi : i.toNat = idx) :
    p + BitVec.setWidth 64 i * 4#64 = p + BitVec.ofNat 64 (4 * idx) := by
  rw [← hi, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, c0_u32_mul_ofNat]
private theorem arrVals_set_ne_eq {vs : ArrVals} {b : ArrayFieldTag} {xs ys : List (Val b.elemTy)}
    {a : ArrayFieldTag} (h : a ≠ b) : (vs.set b xs).get a = (vs.set b ys).get a := by
  rw [ArrVals.get_set_ne vs h, ArrVals.get_set_ne vs h]
private theorem arrVals_set_ne_inner {vs vs' : ArrVals} {b : ArrayFieldTag}
    {xs : List (Val b.elemTy)} {a : ArrayFieldTag} (h : a ≠ b → vs'.get a = vs.get a) :
    (vs'.set b xs).get a = (vs.set b xs).get a := by
  by_cases hb : a = b
  · subst hb; rw [ArrVals.get_set_self, ArrVals.get_set_self]
  · rw [ArrVals.get_set_ne vs' hb, ArrVals.get_set_ne vs hb]; exact h hb
private theorem wp_ld_hdr64_c {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.load i64 (.var (hp + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hblen.symm ▸ hoff) (hblen.symm ▸ (by decide))
  rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h sweepConeArrs vs ⋆ R)) m := by
    fperm [FullHdr.At, bytes] hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_of (loadVal_cell64 hm1) hk
private theorem wp_st_hdr64_c {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h h' : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {off : Nat}
    {v : Arg Val i64} {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152) (hcfg : h.CfgEq h')
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i64) v (.var (hp + BitVec.ofNat 64 off)) k) m := by
  have hblen := FullHdr.toBytes_length h
  have hlen : off + 8 ≤ h.toBytes.length := hblen.symm ▸ hoff
  have hm1 : (bytes hp h.toBytes ⋆ (ArrSet h sweepConeArrs vs ⋆ R)) m := by
    fperm [FullHdr.At, bytes] hm
  rw [bytes_slice hp h.toBytes off 8 hlen (hblen.symm ▸ (by decide)), sep_assoc] at hm1
  have hsliceLen : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hlen)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X 64 8 v (.var (hp + BitVec.ofNat 64 off)) k m rfl
    (FC.C0Stepper.storeOk_of_sep hm1 hsliceLen (by decide)) (hk _ ?_)
  have hpost : (bytes hp h'.toBytes ⋆ (ArrSet h sweepConeArrs vs ⋆ R))
      (m.storeInt (hp + BitVec.ofNat 64 off) 8 v.val.toInt) := by
    rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
      (Int.toBytes_length _ _) (hblen.symm ▸ (by decide)), sep_assoc]
    exact Mem.storeInt_sep (hp + BitVec.ofNat 64 off) 8 ((h.toBytes.drop off).take 8) _ m
      ⟨hm1, hsliceLen⟩ v.val.toInt
  rw [ArrSet.congr_hdr hcfg] at hpost
  change (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs ⋆ R)
    (m.storeInt (hp + BitVec.ofNat 64 off) 8 v.val.toInt)
  fperm [FullHdr.At, bytes] hpost
private theorem wp_ld8_c {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp i : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop} {idx : Nat}
    {k : Val i8 → Expr Val Cont [i64]} (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hidx : i.toNat = idx) (hi : idx < vs.values.length) (hk : wp Γ Q X (k (vs.values[idx]'hi)) m) :
    wp Γ Q X (.load i8 (.var (h.values + i)) k) m := by
  rw [cone_carve1 .values (by decide)] at hm
  have hm1 : (array (t := i8) h.values vs.values ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepConeArrs.filter (· ≠ .values)) vs ⋆ R)) m := by
    fperm [arrAtom] hm
  have hi' : i.toNat < vs.values.length := hidx ▸ hi; have hld := c0_load_array8 hm1 hi'
  have hget : vs.values[i.toNat]'hi' = vs.values[idx]'hi := by congr 1
  rw [hget] at hld; exact wp_load_of hld hk
private theorem wp_ld32_c {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr p : BitVec 64} {vs : ArrVals} {xs : List (BitVec 32)}
    {R : Mem 64 → Prop} {idx : Nat} {k : Val i32 → Expr Val Cont [i64]}
    (tag : ArrayFieldTag) (hmem : tag ∈ sweepConeArrs)
    (hatom : arrAtom h tag vs = array (t := i32) p xs)
    (haddr : addr = p + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m) (hi : idx < xs.length)
    (hidx61 : idx < 2 ^ 61) (hk : wp Γ Q X (k (xs[idx]'hi)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m := by
  rw [cone_carve1 tag hmem, hatom] at hm
  have hm1 : (array (t := i32) p xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepConeArrs.filter (· ≠ tag)) vs ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have hld := c0_load_array (t := i32) hm1 hi' rfl (by decide)
  have hget : xs[(BitVec.ofNat 64 idx).toNat]'hi' = xs[idx]'hi := by congr 1
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hget, hmul, ← haddr] at hld; exact wp_load_of hld hk
private theorem wp_st32_c {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr p : BitVec 64} {v : Arg Val i32} {vs vs' : ArrVals}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [i64]}
    (tag : ArrayFieldTag) (hmem : tag ∈ sweepConeArrs)
    (hatom : arrAtom h tag vs = array (t := i32) p xs)
    (hatom' : arrAtom h tag vs' = array (t := i32) p (xs.set idx v.val))
    (hother : ∀ a, a ≠ tag → vs'.get a = vs.get a)
    (haddr : addr = p + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m) (hi : idx < xs.length)
    (hidx61 : idx < 2 ^ 61)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v (.var addr) k) m := by
  rw [cone_carve1 tag hmem, hatom] at hm
  have hm1 : (array (t := i32) p xs ⋆
      (Eq (h.At hp) ⋆ ArrSet h (sweepConeArrs.filter (· ≠ tag)) vs ⋆ R)) m := by fperm hm
  have hidx_eq : (BitVec.ofNat 64 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hidx61 (by decide))]
  have hi' : (BitVec.ofNat 64 idx).toNat < xs.length := by rw [hidx_eq]; exact hi
  have ⟨hok, hm'⟩ := c0_store_array (t := i32) v.val hm1 hi' rfl (by decide)
  have hmul : BitVec.ofNat 64 idx * BitVec.ofNat 64 i32.bytes = BitVec.ofNat 64 (4 * idx) := by
    rw [show i32.bytes = 4 from rfl, c0_mul_ofNat, hidx_eq]
  rw [hmul, ← haddr] at hok hm'; rw [hidx_eq] at hm'
  refine ⟨hok, hk _ ?_⟩; rw [cone_carve1 tag hmem, hatom']
  have hrest : ArrSet h (sweepConeArrs.filter (· ≠ tag)) vs' =
      ArrSet h (sweepConeArrs.filter (· ≠ tag)) vs :=
    ArrSet.congr_vals fun a ha => hother a (of_decide_eq_true (List.mem_filter.mp ha).2)
  rw [hrest]
  change (Eq (h.At hp) ⋆ (array (t := i32) p (xs.set idx v.val) ⋆
      ArrSet h (sweepConeArrs.filter (· ≠ tag)) vs) ⋆ R) (storeMem m i32 addr v.val)
  fperm hm'
private theorem wp_st32_scr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {h : FullHdr} {hp addr : BitVec 64} {v : Arg Val i32} {vs : ArrVals}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {idx : Nat} {k : Expr Val Cont [i64]}
    (haddr : addr = h.scratch_buf + BitVec.ofNat 64 (4 * idx))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs (vs.set .scratch_buf xs) ⋆ R) m)
    (hi : idx < xs.length) (hidx61 : idx < 2 ^ 61)
    (hk : ∀ m', (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs (vs.set .scratch_buf (xs.set idx v.val)) ⋆ R)
      m' → wp Γ Q X k m') : wp Γ Q X (.store (t := i32) v (.var addr) k) m :=
  wp_st32_c (vs' := vs.set .scratch_buf (xs.set idx v.val)) .scratch_buf (by decide) rfl rfl
    (fun _ hne => arrVals_set_ne_eq hne) haddr hm hi hidx61 hk
private theorem cone_occ_scan_tmp_step {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {cv qi_l savedNv nv_k nv_u cr sz cnt idx lit_k : BitVec 32} {sw_n : BitVec 64}
    {vs0 vs_k vs_u : ArrVals} {ws0 ar0 : List (BitVec 32)} {ilv : Nat} (hb : SweepHdrBounds h0)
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
  have hidx_mv : idx.toNat < h0.max_vars.toNat :=
    Nat.lt_of_lt_of_le hidx_lt (Nat.le_trans hsz_cv hcv_le)
  have hcnt_mv : cnt.toNat < h0.max_vars.toNat := Nat.lt_of_le_of_lt hcnt_le hidx_mv
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 :=
    cn_bv32_add1_of_lt (Nat.lt_of_le_of_lt hcnt_le hidx_lt)
  have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 := cn_bv32_add1_of_lt hidx_lt
  have hilv_lt31 : ilv < 2 ^ 31 :=
    cn_lt31_db (Nat.lt_of_lt_of_le hilv_lt (Nat.le_trans hsu.hcone.nv_le_cv hcv_le)) hdb
  have hm1 : BitVec.ofNat 32 (ilv + 1) - 1#32 = BitVec.ofNat 32 ilv := by
    have hlt1 : ilv + 1 < 2 ^ 32 := Nat.lt_trans (Nat.succ_lt_succ hilv_lt31) (by decide)
    have hle1 : (1#32 : BitVec 32).toNat ≤ (BitVec.ofNat 32 (ilv + 1)).toNat := by
      rw [show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
      exact Nat.succ_le_succ (Nat.zero_le _)
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle1),
      show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hlt1), Nat.add_sub_cancel]
  have hnew_n : new_l.toNat = 2 * ilv + lit_k.toNat % 2 := by
    dsimp only [new_l]; rw [hilv_tmk, hm1]
    have hbv : (BitVec.ofNat 32 ilv).toNat = ilv :=
      Nat.mod_eq_of_lt (Nat.lt_trans hilv_lt31 (by decide))
    simpa only [hbv, show (1#32 : BitVec 32) = 1 from rfl] using
      cone_bv32_shl1_or_and1 (BitVec.ofNat 32 ilv) lit_k (hbv.symm ▸ hilv_lt31)
  have hnew_div2 : new_l.toNat / 2 = ilv :=
    hnew_n.symm ▸ cn_2mul_add_div2 ilv (lit_k.toNat % 2) (Nat.mod_lt _ Nat.zero_lt_two)
  have hnew_lift : coneLift vs_u'.work_stk1 new_l.toNat = lit_k.toNat := by
    change coneLift vs_u.work_stk1 new_l.toNat = lit_k.toNat; unfold coneLift
    rw [hnew_div2, hnew_n, cn_2mul_add_mod2 ilv _ (Nat.mod_lt _ Nat.zero_lt_two), hilv_ws]
    exact Nat.div_add_mod lit_k.toNat 2
  have hcnt_le_u : cnt.toNat < vs_u.tmp_lits.length := htmp_u.symm ▸ hcnt_mv
  have htake_u' : vs_u'.tmp_lits.take (cnt + 1#32).toNat =
      vs_u.tmp_lits.take cnt.toNat ++ [new_l] := by
    have hlt : (vs_u.tmp_lits.take cnt.toNat).length = cnt.toNat :=
      List.length_take_of_le (Nat.le_of_lt hcnt_le_u)
    rw [hcnt1]; dsimp only [vs_u', ArrVals.set]; apply List.ext_getElem
    · rw [List.length_take_of_le (by rw [List.length_set]; exact hcnt_le_u),
        List.length_append, hlt, List.length_singleton]
    intro j hj1 _
    have hj_c : j < cnt.toNat + 1 :=
      Nat.lt_of_lt_of_le (by rwa [List.length_take] at hj1) (Nat.min_le_left _ _)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_c with hlt2 | rfl
    · rw [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hlt2),
        List.getElem_append_left (hlt.symm ▸ hlt2), List.getElem_take]
    · simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, hlt]
  have hcl_vlen : ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length = sz.toNat := by
    unfold arenaClauseLits; rw [List.length_map, List.length_map, List.length_take,
      List.length_drop, ← hsz_eq]; exact Nat.min_eq_left (Nat.le_sub_of_add_le' har_len)
  have har_map : ∀ i (hi : i < sz.toNat)
      (hi_v : i < ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length),
      ((arenaClauseLits ar0 cr.toNat).map (· / 2))[i]'hi_v =
        (ar0[cr.toNat + 3 + i]?.getD 0#32).toNat / 2 := fun i hi hi_v => by
    have hi_bd : cr.toNat + 3 + i < ar0.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) har_len
    refine Option.some.inj ?_; rw [← List.getElem?_eq_getElem hi_v]; unfold arenaClauseLits
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt (hsz_eq ▸ hi),
      List.getElem?_drop, List.getElem?_eq_getElem hi_bd]; simp
  have hne_prev : ∀ j < cnt.toNat, (vs_k.tmp_lits[j]?.getD 0#32).toNat / 2 ≠ ilv :=
    fun j hj heq => by
    obtain ⟨p, hp_lt, hpeq⟩ := hsb.hvars j hj; have hj_lt := hsb.hlts j hj
    have hwk_p := hws_eq _ (Nat.div_lt_of_lt_mul hj_lt); rw [heq] at hwk_p hpeq
    have hvar_eq : (ar0[cr.toNat + 3 + p]?.getD 0#32).toNat / 2 = lit_k.toNat / 2 := by
      rw [← hpeq, ← hwk_p, hilv_ws]
    have hp_sz : p < sz.toNat := Nat.lt_trans hp_lt hidx_lt
    have hp_v : p < ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length := hcl_vlen.symm ▸ hp_sz
    have hk_v : idx.toNat < ((arenaClauseLits ar0 cr.toNat).map (· / 2)).length :=
      hcl_vlen.symm ▸ hidx_lt
    have hgp := har_map p hp_sz hp_v; have hgk := har_map idx.toNat hidx_lt hk_v
    rw [hlit_at] at hgk
    have hp_eq := k1_list_nodup_getElem_inj hnodup hp_v hk_v (by rw [hgp, hgk, hvar_eq])
    exact Nat.ne_of_lt hp_lt hp_eq
  have hsu' := cone_set_tmp_saved (tmp' := vs_u.tmp_lits.set cnt.toNat new_l) hsu List.length_set
  refine ⟨hcnt1, hidx1, hsu', har_u, fun j hj => ?_, fun i hi => ?_, fun j hj => ?_,
    fun j1 j2 hj1 hj2 hne => ?_⟩
  · rw [hcnt1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> dsimp only [vs_u', ArrVals.set]
    · rw [List.getElem?_set_ne (Nat.ne_of_gt hlt), htmp_eq]
      exact Nat.lt_of_lt_of_le (hsb.hlts j hlt) (Nat.mul_le_mul_left 2 hnv_le)
    · rw [List.getElem?_set_self hcnt_le_u, Option.getD_some, hnew_n]
      exact cn_2mul_lt_of_lt hilv_lt _ (Nat.mod_lt _ Nat.zero_lt_two)
  · rw [hidx1] at hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rcases hsb.hcov i hlt with hfals | hmem
      · exact Or.inl hfals
      · right; rw [htake_u', List.map_append]; apply List.mem_append_left
        rcases List.mem_map.mp hmem with ⟨x, hx, heq_l⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj_cnt : j < cnt.toNat :=
          Nat.lt_of_lt_of_le (by rwa [List.length_take] at hj) (Nat.min_le_left _ _)
        have hx_lt := hsb.hlts j hj_cnt
        have hju : j < vs_u.tmp_lits.length := Nat.lt_trans hj_cnt hcnt_le_u
        have hjk : j < vs_k.tmp_lits.length := htmp_eq ▸ hju
        rw [List.getElem?_eq_getElem hjk, Option.getD_some] at hx_lt
        have hwk_eq_x := hws_eq _ (Nat.div_lt_of_lt_mul hx_lt)
        refine List.mem_map.mpr ⟨vs_u.tmp_lits[j]'hju, ?_, ?_⟩
        · have hm' : (vs_u.tmp_lits.take cnt.toNat)[j]'(by
              rw [List.length_take_of_le (Nat.le_of_lt hcnt_le_u)]; exact hj_cnt) ∈
              vs_u.tmp_lits.take cnt.toNat := List.getElem_mem _; rwa [List.getElem_take] at hm'
        · rw [List.getElem_take] at heq_l; dsimp only [coneLift, vs_u', ArrVals.set] at heq_l ⊢
          rw [show vs_u.tmp_lits[j]'hju = vs_k.tmp_lits[j]'hjk by simp only [htmp_eq], hwk_eq_x]
          exact heq_l
    · right; rw [htake_u', List.map_append]
      exact List.mem_append_right _ (by simp [hlit_at, hnew_lift])
  · rw [hcnt1] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> dsimp only [vs_u', ArrVals.set]
    · obtain ⟨p, hp_lt, hpeq⟩ := hsb.hvars j hlt; have hj_lt := hsb.hlts j hlt
      refine ⟨p, hidx1.symm ▸ Nat.lt_succ_of_lt hp_lt, ?_⟩
      rw [List.getElem?_set_ne (Nat.ne_of_gt hlt), htmp_eq,
        hws_eq _ (Nat.div_lt_of_lt_mul hj_lt)]; exact hpeq
    · refine ⟨idx.toNat, hidx1.symm ▸ Nat.lt_succ_self _, ?_⟩
      rw [List.getElem?_set_self hcnt_le_u, Option.getD_some, hnew_div2, hilv_ws, hlit_at]
  · rw [hcnt1] at hj1 hj2; rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with h1 | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h2 | rfl <;> dsimp only [vs_u', ArrVals.set]
    · rw [List.getElem?_set_ne (Nat.ne_of_gt h1),
        List.getElem?_set_ne (Nat.ne_of_gt h2), htmp_eq]; exact hsb.hnd j1 j2 h1 h2 hne
    · rw [List.getElem?_set_ne (Nat.ne_of_gt h1), List.getElem?_set_self hcnt_le_u,
        Option.getD_some, htmp_eq, hnew_div2]; exact hne_prev j1 h1
    · rw [List.getElem?_set_ne (Nat.ne_of_gt h2), List.getElem?_set_self hcnt_le_u,
        Option.getD_some, htmp_eq, hnew_div2]; exact (hne_prev j2 h2).symm
    · exact False.elim (hne rfl)
private theorem cone_occ_scan_skip_step {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr}
    {cv qi_l savedNv nv_k cr sz cnt idx : BitVec 32} {sw_n : BitVec 64}
    {vs0 vs_k : ArrVals} {ws0 ar0 : List (BitVec 32)}
    (hsb : ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 ar0 cr nv_k.toNat sw_n
      cnt.toNat idx.toNat) (hidx_lt : idx.toNat < sz.toNat) (_hsz_lt31 : sz.toNat < 2 ^ 31)
    (hfal : vs0.values[(ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat]?.getD 0#8 = 255#8) :
    (idx + 1#32).toNat = idx.toNat + 1 ∧
      ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 ar0 cr
        nv_k.toNat sw_n cnt.toNat (idx + 1#32).toNat := by
  have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 := cn_bv32_add1_of_lt hidx_lt
  refine ⟨hidx1, hsb.toSaved, hsb.har, hsb.hlts, fun i hi => ?_, fun j hj => ?_, hsb.hnd⟩
  · rw [hidx1] at hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hsb.hcov i hlt
    · exact Or.inl hfal
  · obtain ⟨p, hp_lt, hpe⟩ := hsb.hvars j hj; exact ⟨p, hidx1.symm ▸ Nat.lt_succ_of_lt hp_lt, hpe⟩
private theorem cone_occ_drop_garb_wp {Γ : Env}
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {cv qi_l savedNv nv_k cr sz : BitVec 32} {sw_n : BitVec 64}
    {aCr aSz : Val i32} {vs0 vs_k : ArrVals} {ws0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mk : Mem 64} {Q : Post [i64]} {X : XPost} {k_done : Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (haCr : aCr = cr) (_haSz : aSz = sz)
    (hsb_k : ConeSavedBase F0 F_cur h0 vs0 h vs_k cv qi_l savedNv ws0 nv_k.toNat sw_n false)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hsz_eq : sz.toNat = arenaClauseSize vs_k.arena cr.toNat)
    (hcr3_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat)
    (hmk : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (hDone : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ConeSavedBase F0 F_cur h0 vs0 h' vs' cv qi_l savedNv ws0 nv_k.toNat sw_n false →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' → wp Γ Q X k_done m') :
    wp Γ Q X (coneOccDropGarbSlice hp h.arena aCr aSz k_done) mk := by
  have hh := hsb_k.hcone.hhdr; have har_len := cone_len_ar hsb_k.hlen
  have hvl_len := cone_len_vals hsb_k.hlen; have hfl_len := cone_len_fl hsb_k.hlen
  have hmv_lt := hb.dense.max_vars_lt; have hac_lt := hb.dense.arena_cap_lt
  have hcv_le := hb.dense.cur_vars_le; have hal_le := hb.dense.arena_len_le
  have hcr2_ac : cr.toNat + 2 < h0.arena_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ sz.toNat) hcr3_al) hal_le)
  have hcr_ac : cr.toNat < h0.arena_cap.toNat :=
    Nat.lt_of_le_of_lt (Nat.le_add_right cr.toNat 2) hcr2_ac
  have hcr_61 : cr.toNat < 2 ^ 61 := cn_lt61_db hcr_ac hac_lt
  have hcrv : ArrSet h sweepConeArrs vs_k =
      (array (t := i32) h.arena vs_k.arena ⋆ array (t := i8) h.values vs_k.values ⋆
       array (t := i32) h.flags vs_k.flags ⋆
       ArrSet h (sweepConeArrs.filter (· ∉ [.arena, .values, .flags])) vs_k) := by
    have hc := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs_k)
      [.arena, .values, .flags] (by decide) sweepConeArrs_nodup (by decide)
    rw [hc]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm
  rw [hcrv] at hmk
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals]; simp only [Arg.val_var]; apply hFwdMark
  refine ⟨h, vs_k.arena, vs_k.values, vs_k.flags, _,
    hh.max_vars.symm ▸ hmv_lt, hh.arena_cap.symm ▸ hac_lt,
    by rw [hh.cur_vars, hh.max_vars]; exact hcv_le,
    by rw [hh.arena_len, hh.arena_cap]; exact hal_le,
    by rw [hh.arena_cap]; exact har_len, by rw [hh.max_vars]; exact hvl_len,
    by rw [hh.max_vars]; exact hfl_len, by rw [haCr, har_len]; exact hcr2_ac,
    fun _ => by
      rw [haCr, hh.arena_len]
      change cr.toNat + 3 + arenaClauseSize vs_k.arena cr.toNat ≤ h0.arena_len.toNat
      rw [← hsz_eq]; exact hcr3_al,
    by fperm hmk, ?_⟩
  intro fl' m1 hfl_eq _ hm1; let vs1 := vs_k.set .flags fl'
  have hsb1 := cone_set_flags_saved hsb_k hfl_eq
  have hm1_full : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m1 := by
    have hc := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs1)
      [.arena, .values, .flags] (by decide) sweepConeArrs_nodup (by decide)
    have hrest : ArrSet h (sweepConeArrs.filter (· ∉ [.arena, .values, .flags])) vs1 =
        ArrSet h (sweepConeArrs.filter (· ∉ [.arena, .values, .flags])) vs_k := by arr_congr
    rw [hc, hrest]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, vs1]; fperm hm1
  have hcr_lt : cr.toNat < vs1.arena.length := by
    dsimp only [vs1, ArrVals.set]; rw [cone_len_ar hsb_k.hlen]; exact hcr_ac
  c0_hfast_nogrp_nobound
  refine wp_ld32_c .arena (by decide) rfl (cone_addr_u32 h.arena aCr (by rw [haCr])) hm1_full
    hcr_lt hcr_61 ?_; c0_hfast_nogrp_nobound
  let ar2 := vs1.arena.set cr.toNat (arenaHdr vs1.arena cr.toNat ||| 0x00080000#32)
  let vs2 := vs1.set .arena ar2
  have hhdr_eq : vs1.arena[cr.toNat]'hcr_lt = arenaHdr vs1.arena cr.toNat := by
    dsimp only [arenaHdr]; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  refine wp_st32_c (vs' := vs2) .arena (by decide) rfl
    (by dsimp only [vs2, ar2, arrAtom, ArrVals.set, Arg.val]; rw [hhdr_eq]; rfl)
    (fun _ hne => ArrVals.get_set_ne vs1 hne _) (cone_addr_u32 h.arena aCr (by rw [haCr]))
    hm1_full hcr_lt hcr_61 fun m2a hm2a => ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_c (off := 472) (by decide) (FullHdr.slice_arena_garbage h) hm2a ?_
  c0_hfast_nogrp_nobound
  let ag' := h.arena_garbage + 3#64 + BitVec.setWidth 64 aSz
  let h1 := h.set_arena_garbage ag'; have hh1 : ConeHdrState h0 h1 := hh.set_arena_garbage ag'
  refine wp_st_hdr64_c (off := 472) (h' := h.set_arena_garbage _) (by decide)
    (by cases h; rfl) (FullHdr.set_arena_garbage_toBytes h _) hm2a fun m2 hm2_full => ?_
  c0_hfast_nogrp_nobound; change wp Γ Q X _ m2
  have hm2_h1 : (Eq (h1.At hp) ⋆ ArrSet h1 sweepConeArrs vs2 ⋆ R) m2 := hm2_full
  refine wp_join_group (ts := []) (fun () mf => ∃ h' : FullHdr, ConeHdrState h0 h' ∧
    (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs2 ⋆ R) mf) ?_ ?_
  · rintro _ ⟨⟩ mf ⟨h', hh', hmf⟩
    exact hDone h' vs2 mf (cone_mark_garb_saved hb hh' hsb1 hcr_ref).2 hmf
  · intro _ hJni; c0_hfast_nogrp_nobound
    refine wp_ld_hdr64_c (off := 488) (by decide) (FullHdr.slice_num_irred h1) hm2_h1 ?_
    c0_hfast_nogrp_nobound
    · refine wp_ld_hdr64_c (off := 488) (by decide) (FullHdr.slice_num_irred h1) hm2_h1 ?_
      c0_hfast_nogrp_nobound
      let h2 := h1.set_num_irred (h1.num_irred - 1#64)
      refine wp_st_hdr64_c (off := 488) (h' := h1.set_num_irred _) (by decide)
        (by cases h; rfl) (FullHdr.set_num_irred_toBytes h1 _) hm2_h1 fun m3 hm3 => ?_
      c0_hfast_nogrp_nobound; exact hJni () m3 ⟨h2, hh1.set_num_irred _, hm3⟩
    · exact hJni () m2 ⟨h1, hh1, hm2_h1⟩

/-! ## 3. Occurrence Scan, Clause, & Watch-Body WP Proofs -/

private theorem cone_occ_scan_tmp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : Val i64}
    {cv qi_l nvW nv_k nv_u cr sz cnt idx lit_k lv : BitVec 32} {sw_n : BitVec 64}
    {lim_u drop_u : Bool} {vs0 vs_k vs_u : ArrVals} {ws0 ar0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m_u : Mem 64} {ilv : Nat} {Jn : Tup Cont [[i32, .bool, .bool, i32]]}
    (hb : SweepHdrBounds h0) (hlv_eq : lv.toNat = lit_k.toNat / 2)
    (hs_k : ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l nvW ws0 ar0 cr nv_k.toNat sw_n
      cnt.toNat idx.toNat)
    (hs_u : ConeSavedBase F0 F_cur h0 vs0 h vs_u cv qi_l nvW ws0 nv_u.toNat sw_n false)
    (haru : vs_u.arena = ar0) (htmpu : vs_u.tmp_lits = vs_k.tmp_lits)
    (hwku : ∀ j < nv_k.toNat, vs_u.work_stk1[j]? = vs_k.work_stk1[j]?)
    (hnvku : nv_k.toNat ≤ nv_u.toNat) (hk_lt : idx.toNat < sz.toNat)
    (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat) (hcnt_le : cnt.toNat ≤ idx.toNat)
    (hlit_ar : (ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat)
    (hilv : ilv < nv_u.toNat) (hwlv : (vs_u.work_stk1[ilv]?.getD 0#32).toNat = lit_k.toNat / 2)
    (htlv : vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = BitVec.ofNat 32 (ilv + 1))
    (hnd_cl : ((arenaClauseLits ar0 cr.toNat).map (· / 2)).Nodup)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ ar0.length)
    (hsz_eq : sz.toNat = arenaClauseSize ar0 cr.toNat) (hlv_lt : lv.toNat < h0.cur_vars.toNat)
    (hk1 : (idx + 1).toNat = idx.toNat + 1) (hlim_u : lim_u = false) (hdrop_u : drop_u = false)
    (hmu : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u ⋆ R) m_u)
    (hJn : ∀ (cnt_u : BitVec 32) vs_u' m_u', cnt.toNat ≤ cnt_u.toNat → cnt_u.toNat ≤ idx.toNat + 1 →
      ConeScanBase F0 F_cur h0 vs0 h vs_u' cv qi_l nvW ws0 ar0 cr nv_u.toNat sw_n
        cnt_u.toNat (idx.toNat + 1) → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u' →
      Jn.1 (nv_u, false, false, cnt_u, ()) m_u') : wp Γ Q X
      (coneOccScanTmpSub h.tarjan_mark h.tmp_lits cnt lit_k Jn lv nv_u lim_u drop_u) m_u := by
  subst hlim_u hdrop_u; have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have htm_u := cone_len_tmk hs_u.hlen; have htmp_u := cone_len_tmp hs_u.hlen
  have hlv_mv : lv.toNat < h0.max_vars.toNat := Nat.lt_of_lt_of_le hlv_lt hcv_le
  have hcnt_mv : cnt.toNat < h0.max_vars.toNat :=
    Nat.lt_of_le_of_lt hcnt_le (Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hsz_cv hcv_le))
  have ht_bd : lv.toNat < vs_u.tarjan_mark.length := htm_u.symm ▸ cn_lt_2mv hlv_mv
  have ht_bd' : lit_k.toNat / 2 < vs_u.tarjan_mark.length := hlv_eq ▸ ht_bd
  have hcnt_bd : cnt.toNat < vs_u.tmp_lits.length := htmp_u.symm ▸ hcnt_mv
  obtain ⟨hc1, hkh1, hs_u'⟩ := cone_occ_scan_tmp_step hb hs_k hs_u haru htmpu hwku hnvku
    hk_lt hsz_cv hcnt_le hlit_ar hilv hwlv htlv hnd_cl hcr3_bd hsz_eq
  let nl := (vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 - 1#32) <<< 1 ||| lit_k &&& 1#32
  let vs_u' : ArrVals := vs_u.set .tmp_lits (vs_u.tmp_lits.set cnt.toNat nl)
  have hnl_eq : ((vs_u.tarjan_mark[lv.toNat]'ht_bd - 1#32) <<< 1 ||| lit_k &&& 1#32) = nl := by
    dsimp only [nl]
    rw [cone_getElem_congr hlv_eq ht_bd ht_bd', List.getElem?_eq_getElem ht_bd', Option.getD_some]
  unfold coneOccScanTmpSub; c0_hfast_nogrp_nobound
  refine wp_ld32_c .tarjan_mark (by decide) rfl (cone_addr_u32 h.tarjan_mark lv rfl) hmu
    ht_bd (cn_lt61_db hlv_mv hdb) ?_; c0_hfast_nogrp_nobound
  refine wp_st32_c (vs' := vs_u') .tmp_lits (by decide) rfl
    (by dsimp only [vs_u', arrAtom, ArrVals.set, Arg.val]
        rw [show (1 : BitVec 32) = 1#32 from rfl, hnl_eq])
    (fun _ hne => ArrVals.get_set_ne vs_u hne _) (cone_addr_u32 h.tmp_lits cnt rfl) hmu
    hcnt_bd (cn_lt61_db hcnt_mv hdb) fun m_u' hm_u'' => ?_; c0_hfast_nogrp_nobound
  simp only [show (1#32 : BitVec 32) = 1 from rfl] at hc1 hkh1 hs_u'; rw [hk1] at hs_u'
  exact hJn (cnt + 1) vs_u' m_u' (hc1 ▸ Nat.le_succ _) (hc1 ▸ Nat.add_le_add_right hcnt_le 1)
    hs_u' hm_u''
set_option allowUnsafeReducibility true in
attribute [irreducible] coneOccScanTmpSub
private theorem cone_occ_scan_push_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp : Val i64}
    {cv qi_l nvW nv_k lv : BitVec 32} {sw_n : BitVec 64} {aLimW : Val .bool}
    {vs0 vs_k : ArrVals} {ws0 ar0 : List (BitVec 32)} {R : Mem 64 → Prop} {mk : Mem 64}
    {Ju : Tup Cont [[i32, .bool, .bool]]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280)) (haLimW : aLimW = false)
    (hsb_k : ConeSavedBase F0 F_cur h0 vs0 h vs_k cv qi_l nvW ws0 nv_k.toNat sw_n false)
    (hae_k : vs_k.arena = ar0) (hlv_lt : lv.toNat < h0.cur_vars.toNat)
    (hmiss : vs_k.tarjan_mark[lv.toNat]?.getD 0#32 = 0#32)
    (hnv_lt_mvA : nv_k.toNat < sweepConeMvAlloc h0 vs0) (hqi_nv : qi_l.toNat < nvW.toNat)
    (hmk : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (hJu : ∀ (nv_u : BitVec 32) (ilv : Nat) vs_u m_u, nv_k.toNat ≤ nv_u.toNat → ilv < nv_u.toNat →
      ConeSavedBase F0 F_cur h0 vs0 h vs_u cv qi_l nvW ws0 nv_u.toNat sw_n false →
      vs_u.arena = ar0 → vs_u.tmp_lits = vs_k.tmp_lits →
      (∀ j < nv_k.toNat, vs_u.work_stk1[j]? = vs_k.work_stk1[j]?) →
      (vs_u.work_stk1[ilv]?.getD 0#32).toNat = lv.toNat →
      vs_u.tarjan_mark[lv.toNat]?.getD 0#32 = BitVec.ofNat 32 (ilv + 1) →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u ⋆ R) m_u → Ju.1 (nv_u, false, false, ()) m_u) :
    wp Γ Q X (coneOccScanPushSub h.work_stk1 h.tarjan_mark pKimp aLimW nv_k lv Ju) mk := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL : L.Valid := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hptrs := hsb_k.hcone.hhdr.ptrs
  have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have hws_k := cone_len_ws1 hsb_k.hlen; have htm_k := cone_len_tmk hsb_k.hlen
  have hlv_mv : lv.toNat < h0.max_vars.toNat := Nat.lt_of_lt_of_le hlv_lt hcv_le
  have htm_bd : lv.toNat < vs_k.tarjan_mark.length := htm_k.symm ▸ cn_lt_2mv hlv_mv
  have hnv_lt_mv : nv_k.toNat < kittenMaxVars h0.scratch_cap.toNat :=
    Nat.lt_of_lt_of_le hnv_lt_mvA (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
  obtain ⟨h1280_lt, _, hnv1, hsb_p, _⟩ := cone_push_var_ok hb hmin hsb_k hnv_lt_mvA
    hlv_lt hmiss (Nat.lt_of_lt_of_le hqi_nv hsb_k.hsav_le)
  have hnv_mv : nv_k.toNat < h0.max_vars.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
      have h := hsb_p.hcone.nv_le_cv; rwa [hnv1] at h)) hcv_le
  have hws_bd : nv_k.toNat < vs_k.work_stk1.length := hws_k.symm ▸ cn_lt_2mv hnv_mv
  have hscr_lt : 1280 + nv_k.toNat < vs_k.scratch_buf.length := h1280_lt
  have hkimp_addr : pKimp + BitVec.setWidth 64 nv_k * 4#64 =
      h.scratch_buf + BitVec.ofNat 64 (4 * (1280 + nv_k.toNat)) := by
    rw [hpKimp, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact cone_kImpPtr_add hL h0.scratch_buf hnv_lt_mv
  unfold coneOccScanPushSub; c0_hfast_nogrp_nobound
  let vs1 := vs_k.set .work_stk1 (vs_k.work_stk1.set nv_k.toNat lv)
  let vs2 := vs1.set .scratch_buf (vs1.scratch_buf.set (1280 + nv_k.toNat) 0xFFFFFFFF#32)
  let vs_p := vs2.set .tarjan_mark (vs2.tarjan_mark.set lv.toNat (nv_k + 1#32))
  refine wp_st32_c (vs' := vs1) .work_stk1 (by decide) rfl rfl
    (fun _ hne => ArrVals.get_set_ne vs_k hne _) (cone_addr_u32 h.work_stk1 nv_k rfl) hmk
    hws_bd (cn_lt61_db hnv_mv hdb) fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_c (vs' := vs2) .scratch_buf (by decide) rfl rfl
    (fun _ hne => ArrVals.get_set_ne vs1 hne _) hkimp_addr hm1 hscr_lt
    (cn_lt61_dim (hsb_k.hcone.scr_len ▸ hscr_lt) hb.scratch_cap_lt) fun m2 hm2 => ?_
  c0_hfast_nogrp_nobound
  refine wp_st32_c (vs' := vs_p) .tarjan_mark (by decide) rfl rfl
    (fun _ hne => ArrVals.get_set_ne vs2 hne _) (cone_addr_u32 h.tarjan_mark lv rfl) hm2
    htm_bd (cn_lt61_db hlv_mv hdb) fun m_p hm_p' => ?_; c0_hfast_nogrp_nobound
  let vs_p' : ArrVals :=
    { vs_k with
      work_stk1 := vs_k.work_stk1.set nv_k.toNat lv
      scratch_buf := vs_k.scratch_buf.set (1280 + nv_k.toNat) 0xFFFFFFFF#32
      tarjan_mark := vs_k.tarjan_mark.set lv.toNat (nv_k + 1) }
  have hvs_eq : ArrSet h sweepConeArrs vs_p = ArrSet h sweepConeArrs vs_p' := by arr_congr
  rw [hvs_eq] at hm_p'
  have hvs_p_tmk : vs_p'.tarjan_mark[lv.toNat]?.getD 0#32 = BitVec.ofNat 32 (nv_k.toNat + 1) := by
    dsimp only [vs_p']; rw [List.getElem?_set_self htm_bd, Option.getD_some,
      BitVec.ofNat_add, BitVec.ofNat_toNat]; rfl
  have hws_new : (vs_p'.work_stk1[nv_k.toNat]?.getD 0#32).toNat = lv.toNat := by
    dsimp only [vs_p']; rw [List.getElem?_set_self hws_bd, Option.getD_some]
  simp only [show (1#32 : BitVec 32) = 1 from rfl] at hnv1 hsb_p; rw [haLimW]
  have hnv_lt1 : nv_k.toNat < (nv_k + 1).toNat := hnv1.symm ▸ Nat.lt_succ_self _
  exact hJu (nv_k + 1) nv_k.toNat vs_p' m_p (hnv1 ▸ le_of_lt (Nat.lt_succ_self _)) hnv_lt1
    hsb_p hae_k rfl (fun _ hj => List.getElem?_set_ne (Nat.ne_of_gt hj)) hws_new hvs_p_tmk hm_p'
set_option allowUnsafeReducibility true in
attribute [irreducible] coneOccScanPushSub
private theorem cone_occ_scan_var_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {aMvAlloc nv_k tm : BitVec 32} {aLimW : Val .bool} {mk : Mem 64}
    {VarInv : BitVec 32 → Bool → Bool → Mem 64 → Prop}
    {k_tmp : Val i32 → Val .bool → Val .bool → Expr Val Cont [i64]} {k_drop4 : Expr Val Cont [i64]}
    {k_push : Tup Cont [[i32, .bool, .bool]] → Expr Val Cont [i64]} (haLimW : aLimW = false)
    (hTmp : ∀ nv_u lim_u drop_u m_u, VarInv nv_u lim_u drop_u m_u →
      wp Γ Q X (k_tmp nv_u lim_u drop_u) m_u)
    (hDrop4 : aMvAlloc.toNat ≤ nv_k.toNat → wp Γ Q X k_drop4 mk)
    (hPush : tm = 0#32 → ¬aMvAlloc.toNat ≤ nv_k.toNat → ∀ Ju : Tup Cont [[i32, .bool, .bool]],
        (∀ nv_u m_u, VarInv nv_u false false m_u → Ju.1 (nv_u, false, false, ()) m_u) →
        wp Γ Q X (k_push Ju) mk) (hHit : tm ≠ 0#32 → VarInv nv_k false false mk) :
    wp Γ Q X (coneOccScanVarSlice aMvAlloc aLimW nv_k tm k_tmp k_drop4 k_push) mk := by
  have hD4 : True ∧ _ := ⟨trivial, hDrop4⟩; clear hDrop4
  have hP : True ∧ _ := ⟨trivial, hPush⟩; clear hPush; unfold coneOccScanVarSlice
  refine wp_join_group (ts := [i32, .bool, .bool])
    (fun (nv_u, lim_u, drop_u, ()) m_u => VarInv nv_u lim_u drop_u m_u)
    (fun _ ⟨nv_u, lim_u, drop_u, ⟨⟩⟩ m_u hinv => hTmp nv_u lim_u drop_u m_u hinv) ?_
  intro Ju hJu; c0_hfast_nogrp_nobound
  · exact hD4.2 ‹_›
  · exact hP.2 ‹_› ‹_› (Ju, ()) (fun nv_u m_u hinv => hJu (nv_u, false, false, ()) m_u hinv)
  · rw [haLimW]; exact hJu (nv_k, false, false, ()) mk (hHit ‹_›)
private theorem cone_occ_scan_nonpos_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : Val i64}
    {cv qi_l nvW nv_k cr sz cnt idx lit_k : BitVec 32} {v : BitVec 8} {sw_n : BitVec 64}
    {aLimW : Val .bool} {vs0 vs_k : ArrVals} {ws0 ar0 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mk : Mem 64} {Jscan : Tup Cont [[i32, i32, i32]]}
    {k_drop2 k_drop3 : Expr Val Cont [i64]}
    {k_var : Tup Cont [[i32, .bool, .bool, i32]] → Val i32 → Val i32 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (haLimW : aLimW = false)
    (hng : arenaClauseGarb vs_k.arena cr.toNat = false)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hk_lt : idx.toNat < sz.toNat) (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat)
    (hcnt_le : cnt.toNat ≤ idx.toNat) (hk1 : (idx + 1).toNat = idx.toNat + 1)
    (hlit_ar : (ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat)
    (hl_in_cl : lit_k.toNat ∈ arenaClauseLits ar0 cr.toNat)
    (hnot_pos : (0#32 : BitVec 32).slt ((vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32) =
      true → False) (hv_eq : vs_k.values[lit_k.toNat]?.getD 0#8 = v)
    (hs_k : ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l nvW ws0 ar0 cr nv_k.toNat sw_n
      cnt.toNat idx.toNat) (hmk : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (hStep : ∀ (nv_u cnt_u : BitVec 32) vs_u' m_u', cnt_u.toNat ≤ (idx + 1).toNat →
      ConeScanBase F0 F_cur h0 vs0 h vs_u' cv qi_l nvW ws0 ar0 cr nv_u.toNat sw_n
        cnt_u.toNat (idx + 1).toNat → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u' →
      Jscan.1 (nv_u, cnt_u, idx + 1, ()) m_u') (hDrop2 : wp Γ Q X k_drop2 mk)
    (hDrop3 : wp Γ Q X k_drop3 mk)
    (hVar : ∀ (Jn : Tup Cont [[i32, .bool, .bool, i32]]) (lv tm : BitVec 32),
      lv = lit_k >>> (1 : Nat) → lv.toNat = lit_k.toNat / 2 → lv.toNat < h0.cur_vars.toNat →
      vs_k.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = tm → (∀ (nv_u cnt_u : BitVec 32) vs_u' m_u',
        cnt.toNat ≤ cnt_u.toNat → cnt_u.toNat ≤ idx.toNat + 1 →
        ConeScanBase F0 F_cur h0 vs0 h vs_u' cv qi_l nvW ws0 ar0 cr nv_u.toNat sw_n
          cnt_u.toNat (idx.toNat + 1) → (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u' →
        Jn.1 (nv_u, false, false, cnt_u, ()) m_u') → wp Γ Q X (k_var Jn lv tm) mk) :
    wp Γ Q X (coneOccScanNonposSlice h.tarjan_mark h.flags h.repr aLimW Jscan nv_k cnt idx
      lit_k v k_drop2 k_drop3 k_var) mk := by
  have hsb_k := hs_k.toSaved; have hh := hsb_k.hcone.hhdr
  have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have hfl_k := cone_len_fl hsb_k.hlen; have hrep_k := cone_len_repr hsb_k.hlen
  have htm_k := cone_len_tmk hsb_k.hlen; have hve_k : vs_k.values = vs0.values := hsb_k.hro.1
  have hl_lt_h := hsb_k.hcone.hdense.witness.arena.lits_lt cr.toNat (hs_k.har.symm ▸ hcr_ref) hng _
    (hs_k.har.symm ▸ hl_in_cl)
  have hl_lt_s : lit_k.toNat < 2 * h0.cur_vars.toNat := by rwa [hh.cur_vars] at hl_lt_h
  have hSt : True ∧ _ := ⟨trivial, hStep⟩; have hD2 : True ∧ _ := ⟨trivial, hDrop2⟩
  have hD3 : True ∧ _ := ⟨trivial, hDrop3⟩; have hV : True ∧ _ := ⟨trivial, hVar⟩
  clear hStep hDrop2 hDrop3 hVar; unfold coneOccScanNonposSlice
  refine wp_join_group (ts := [i32, .bool, .bool, i32]) (fun (nv_u, lim_u, drop_u, cnt_u, ()) m_u =>
    lim_u = false ∧ drop_u = false ∧ cnt.toNat ≤ cnt_u.toNat ∧ cnt_u.toNat ≤ idx.toNat + 1 ∧
      ∃ vs_u', ConeScanBase F0 F_cur h0 vs0 h vs_u' cv qi_l nvW ws0 ar0 cr
        nv_u.toNat sw_n cnt_u.toNat (idx.toNat + 1) ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u' ⋆ R) m_u) ?_ ?_
  · rintro _ ⟨nv_u, _, _, cnt_u, ⟨⟩⟩ m_u ⟨_, _, _, hc1, vs_u', hs_u', hmu'⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    exact hSt.2 nv_u cnt_u vs_u' m_u (hk1 ▸ hc1) (hk1 ▸ hs_u') hmu'
  intro Jn hJn
  have hlv_eq : (lit_k >>> (1 : Nat)).toNat = lit_k.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hlv_lt : (lit_k >>> (1 : Nat)).toNat < h0.cur_vars.toNat :=
    hlv_eq.symm ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm 2 _ ▸ hl_lt_s)
  have hlv_mv : lit_k.toNat / 2 < h0.max_vars.toNat := Nat.lt_of_lt_of_le (hlv_eq ▸ hlv_lt) hcv_le
  have hlv_31 : (lit_k >>> (1 : Nat)).toNat < 2 ^ 31 := cn_lt31_db (hlv_eq.symm ▸ hlv_mv) hdb
  have hlv_sh1 : ((lit_k >>> (1 : Nat)) <<< (1 : Nat)).toNat = 2 * (lit_k >>> (1 : Nat)).toNat :=
    cn_bv32_shl1 hlv_31
  have hfl_bd : lit_k.toNat / 2 < vs_k.flags.length := hfl_k.symm ▸ hlv_mv
  have hrep_bd : 2 * (lit_k.toNat / 2) < vs_k.repr.length :=
    hrep_k.symm ▸ Nat.mul_lt_mul_of_pos_left hlv_mv Nat.zero_lt_two
  have htm_bd : lit_k.toNat / 2 < vs_k.tarjan_mark.length := htm_k.symm ▸ cn_lt_2mv hlv_mv
  have hlv_61 : lit_k.toNat / 2 < 2 ^ 61 := cn_lt61_db hlv_mv hdb
  have hrep_61 : 2 * (lit_k.toNat / 2) < 2 ^ 61 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hlv_mv hdb) Nat.zero_lt_two) (by decide)
  c0_hfast_nogrp_nobound
  · refine wp_ld32_c .flags (by decide) rfl (cone_addr_u32 h.flags _ hlv_eq) hmk
      hfl_bd hlv_61 ?_; c0_hfast_nogrp_nobound
    · exact hD2.2
    · refine wp_ld32_c .repr (by decide) rfl
        (cone_addr_u32 h.repr _ (by rw [hlv_sh1, hlv_eq])) hmk hrep_bd hrep_61 ?_
      c0_hfast_nogrp_nobound
      · exact hD3.2
      · refine wp_ld32_c .tarjan_mark (by decide) rfl (cone_addr_u32 h.tarjan_mark _ hlv_eq) hmk
          htm_bd hlv_61 ?_
        have htm_get : vs_k.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 =
            vs_k.tarjan_mark[lit_k.toNat / 2]'htm_bd := by
          rw [List.getElem?_eq_getElem htm_bd, Option.getD_some]
        exact hV.2 (Jn, ()) (lit_k >>> (1 : Nat)) _ rfl hlv_eq hlv_lt htm_get
          (fun nv_u cnt_u vs_u' m_u' hc0 hc1 hs_u' hmu' =>
            hJn (nv_u, false, false, cnt_u, ()) m_u' ⟨rfl, rfl, hc0, hc1, vs_u', hs_u', hmu'⟩)
  · have hne0 : (vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32 ≠ 0#32 := hv_eq ▸ ‹_›
    have h255 : vs0.values[lit_k.toNat]?.getD 0#8 = 0xFF#8 :=
      hve_k ▸ cone_neg_lt_not_one hne0 hnot_pos
        (hsb_k.hcone.hdense.witness.vals_domain lit_k.toNat hl_lt_h)
    have hfal : vs0.values[(ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat]?.getD
        0#8 = 0xFF#8 := by simpa only [hlit_ar] using h255
    have hsz_lt31 : sz.toNat < 2 ^ 31 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hsz_cv hcv_le) (Nat.lt_trans hdb (by decide))
    obtain ⟨hidx1_s, hs_k'⟩ := cone_occ_scan_skip_step hs_k hk_lt hsz_lt31 hfal
    simp only [show (1#32 : BitVec 32) = 1 from rfl] at hidx1_s hs_k'
    rw [hk1] at hs_k' hidx1_s; rw [haLimW]
    exact hJn (nv_k, false, false, cnt, ()) mk
      ⟨rfl, rfl, le_refl _, Nat.le_succ_of_le hcnt_le, vs_k, hs_k', hmk⟩
private theorem cone_occ_scan_val_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : Val i64}
    {cv qi_l nvW nv_k cr sz cnt idx : BitVec 32} {aCr : Val i32} {sw_n : BitVec 64}
    {vs0 vs_k : ArrVals} {ws0 ar0 : List (BitVec 32)} {R : Mem 64 → Prop} {mk : Mem 64}
    {k_garb : Expr Val Cont [i64]} {k_nonpos : Val i32 → Val i8 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h0) (haCr : aCr = cr)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hng : arenaClauseGarb ar0 cr.toNat = false) (hsz_eq : sz.toNat = arenaClauseSize ar0 cr.toNat)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ ar0.length) (hk_lt : idx.toNat < sz.toNat)
    (hs_k : ConeScanBase F0 F_cur h0 vs0 h vs_k cv qi_l nvW ws0 ar0 cr nv_k.toNat sw_n
      cnt.toNat idx.toNat) (hmk : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (hGarb : wp Γ Q X k_garb mk) (hNonpos : ∀ (lit_k : BitVec 32) (v : BitVec 8),
      (ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat →
      lit_k.toNat ∈ arenaClauseLits ar0 cr.toNat → vs_k.values[lit_k.toNat]?.getD 0#8 = v →
      ((0#32 : BitVec 32).slt ((vs_k.values[lit_k.toNat]?.getD 0#8).signExtend 32) = true → False) →
      wp Γ Q X (k_nonpos lit_k v) mk) :
    wp Γ Q X (coneOccScanValSlice h.arena h.values aCr idx k_garb k_nonpos) mk := by
  have hsb_k := hs_k.toSaved; have hh := hsb_k.hcone.hhdr
  have hcv_le := hb.dense.cur_vars_le; have hacap := hb.dense.arena_cap_lt
  have hvals_k := cone_len_vals hsb_k.hlen; have hae_k : vs_k.arena = ar0 := hs_k.har
  have hidx_k : idx.toNat + aCr.toNat + 3 = cr.toNat + 3 + idx.toNat := by
    rw [haCr, Nat.add_comm idx.toNat cr.toNat, Nat.add_right_comm]
  have hlen_ar_idx : cr.toNat + 3 + idx.toNat < ar0.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk_lt _) hcr3_bd
  have hbd_k : cr.toNat + 3 + idx.toNat < vs_k.arena.length := hae_k ▸ hlen_ar_idx
  have hidx_bd : idx.toNat + aCr.toNat + 3 < vs_k.arena.length := hidx_k ▸ hbd_k
  let lit_k : BitVec 32 := vs_k.arena[idx.toNat + aCr.toNat + 3]'hidx_bd
  have hlit_ar_val : ar0[cr.toNat + 3 + idx.toNat]'hlen_ar_idx = lit_k := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem hlen_ar_idx, ← hae_k,
      List.getElem?_eq_getElem hbd_k]
    exact congrArg some (cone_getElem_congr hidx_k hidx_bd hbd_k).symm
  have hlit_ar : (ar0[cr.toNat + 3 + idx.toNat]?.getD 0#32).toNat = lit_k.toNat := by
    rw [List.getElem?_eq_getElem hlen_ar_idx, Option.getD_some, hlit_ar_val]
  have hl_in_cl : lit_k.toNat ∈ arenaClauseLits ar0 cr.toNat :=
    (cone_mem_arenaClauseLits_iff hsz_eq hcr3_bd _).mpr ⟨idx.toNat, hk_lt, hlit_ar⟩
  have hl_lt_h := hsb_k.hcone.hdense.witness.arena.lits_lt cr.toNat (hae_k.symm ▸ hcr_ref)
    (hae_k.symm ▸ hng) _ (hae_k.symm ▸ hl_in_cl)
  have hl_lt_s : lit_k.toNat < 2 * h0.cur_vars.toNat := by rwa [hh.cur_vars] at hl_lt_h
  have hval_bd : lit_k.toNat < vs_k.values.length :=
    hvals_k.symm ▸ Nat.lt_of_lt_of_le hl_lt_s (Nat.mul_le_mul_left 2 hcv_le)
  have hidx_lt64 : cr.toNat + 3 + idx.toNat < 2 ^ 64 := by
    have har_c := cone_len_ar hsb_k.hlen
    exact Nat.lt_trans (cn_lt61_db (har_c ▸ hbd_k) hacap) (by decide)
  have hidx_sum : (BitVec.setWidth 64 aCr + 3#64 + BitVec.setWidth 64 idx).toNat =
      cr.toNat + 3 + idx.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Proofs.Common.bv32_setWidth64_toNat,
      Proofs.Common.bv32_setWidth64_toNat, show (3#64 : BitVec 64).toNat = 3 from rfl, haCr,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ idx.toNat) hidx_lt64),
      Nat.mod_eq_of_lt hidx_lt64]
  have hG : True ∧ _ := ⟨trivial, hGarb⟩; have hNP : True ∧ _ := ⟨trivial, hNonpos⟩
  clear hGarb hNonpos; unfold coneOccScanValSlice; c0_hfast_nogrp_nobound
  refine wp_ld32_c .arena (by decide) rfl (cone_addr_u64 h.arena _ hidx_sum) hmk hbd_k
    (cn_lt61_db (cone_len_ar hsb_k.hlen ▸ hbd_k) hacap) ?_
  rw [(cone_getElem_congr hidx_k hidx_bd hbd_k).symm]; c0_hfast_nogrp_nobound
  refine wp_ld8_c hmk (Proofs.Common.bv32_setWidth64_toNat lit_k) hval_bd ?_; c0_hfast_nogrp_nobound
  · exact hG.2
  · have hc_slt : (0#32 : BitVec 32).slt ((vs_k.values[lit_k.toNat]'hval_bd).signExtend 32) =
        false := ‹_›
    have hv_eq : vs_k.values[lit_k.toNat]?.getD 0#8 = vs_k.values[lit_k.toNat]'hval_bd := by
      rw [List.getElem?_eq_getElem hval_bd, Option.getD_some]
    exact hNP.2 lit_k _ hlit_ar hl_in_cl hv_eq (by rw [hv_eq]; exact Bool.eq_false_iff.mp hc_slt)
private theorem cone_occ_scan_wp {Γ : Env}
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp : Val i64}
    {cr sz nvW qi_l cv : BitVec 32} {sw_n : BitVec 64}
    {aCr aSz aMvAlloc aNvW : Val i32} {limW : Bool} {aLimW : Val .bool}
    {vs0 vsW : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jcl : Tup Cont [[i32, .bool, .bool, i32, i32]]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (haCr : aCr = cr) (haSz : aSz = sz) (haMvAlloc : aMvAlloc.toNat = sweepConeMvAlloc h0 vs0)
    (haLimW : aLimW = limW) (haNvW : aNvW = nvW) (hlimW : limW = false)
    (hnd_cl : ((arenaClauseLits vsW.arena cr.toNat).map (· / 2)).Nodup)
    (hcr_ref0 : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vsW.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsW.arena cr.toNat) (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat)
    (hcr3_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ vsW.arena.length) (hqi_nv : qi_l.toNat < nvW.toNat)
    (hbW : ConeBase F0 F_cur h0 vs0 h vsW cv qi_l nvW.toNat sw_n false)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsW ⋆ R) m0)
    (hDrop : ∀ (hE : FullHdr) (nvE cntE idxE : BitVec 32) (limE : Bool) vsE mE,
      ConeSavedBase F0 F_cur h0 vs0 hE vsE cv qi_l nvW vsW.work_stk1 nvE.toNat sw_n limE →
      (Eq (hE.At hp) ⋆ ArrSet hE sweepConeArrs vsE ⋆ R) mE →
      Jcl.1 (nvE, limE, true, cntE, idxE, ()) mE) (hDone : ∀ (nvE cntE idxE : BitVec 32) vsE mE,
      ConeScanBase F0 F_cur h0 vs0 h vsE cv qi_l nvW vsW.work_stk1 vsW.arena cr
        nvE.toNat sw_n cntE.toNat idxE.toNat → idxE.toNat = sz.toNat → cntE.toNat ≤ idxE.toNat →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsE ⋆ R) mE →
      Jcl.1 (nvE, limW, false, cntE, idxE, ()) mE) :
    wp Γ Q X (coneOccScanSub hp h0.work_stk1 h0.tarjan_mark h0.arena h0.values h0.tmp_lits
      h0.flags h0.repr aMvAlloc pKimp aNvW aLimW aCr aSz Jcl) m0 := by
  have hh := hbW.hcone.hhdr; have hptrs := hh.ptrs; let ws0 := vsW.work_stk1; let ar0 := vsW.arena
  have hcv_le := hb.dense.cur_vars_le; have hdb := hb.dense.max_vars_lt
  have hcr_ref : cr.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat := by
    rw [hh.arena_len]; exact hbW.hcone.hrefs.symm ▸ hcr_ref0
  subst hlimW
  rw [coneOccScanSub_decomp, ← hptrs.2.2.2.2.2.1, ← hptrs.1, ← hptrs.2.1, ← hptrs.2.2.2.2.1,
    ← hptrs.2.2.2.2.2.2.2.2.2.1, ← hptrs.2.2.1, ← hptrs.2.2.2.2.2.2.2.2.1]
  unfold coneOccScanLoopSlice
  refine wp_loop_inv (ts := [i32, i32, i32]) (fun (nv_k, cnt, idx, ()) mk =>
    idx.toNat ≤ sz.toNat ∧ cnt.toNat ≤ idx.toNat ∧ ∃ vs_k, ConeScanBase F0 F_cur h0 vs0 h vs_k
      cv qi_l nvW ws0 ar0 cr nv_k.toNat sw_n cnt.toNat idx.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_k ⋆ R) mk)
    (fun (_, _, i, _) _ => sz.toNat - i.toNat) (fun Jscan hJs => by
      c0_hfast_nogrp_nobound
      exact hJs (aNvW, 0#32, 0#32, ()) m0 (by
        rw [haNvW]; exact ⟨Nat.zero_le _, Nat.zero_le _, vsW,
          ⟨ConeSavedBase.ofBase hbW, rfl, fun _ hj => by simp at hj,
           fun _ hi => by simp at hi, fun _ hj => by simp at hj,
           fun _ _ h => by simp at h⟩, hm0⟩)) ?_
  rintro Jscan ⟨nv_k, cnt, idx, ⟨⟩⟩ mk ⟨hik_le, hcnt_le, vs_k, hs_k, hmk⟩ ih
  dsimp only at hik_le hcnt_le hs_k ⊢
  have hsb_k := hs_k.toSaved; have hae_k : vs_k.arena = ar0 := hs_k.har
  have hDrop0 : wp Γ Q X
      (Expr.jump Jcl.1 (Arg.var nv_k, Arg.var aLimW, Arg.imm true, Arg.var cnt, Arg.var idx, ()))
      mk := haLimW ▸ hDrop h nv_k cnt idx false vs_k mk hsb_k hmk
  c0_hfast_nogrp_nobound
  · have hk_lt : idx.toNat < sz.toNat := by rw [← haSz]; assumption
    have hk1 : (idx + 1).toNat = idx.toNat + 1 := cn_bv32_add1_of_lt hk_lt
    rw [coneOccScanIterSub_decomp]
    refine cone_occ_scan_val_wp hb haCr hcr_ref hng hsz_eq hcr3_bd hk_lt hs_k hmk
      (cone_occ_drop_garb_wp hFwdMark hb haCr haSz hsb_k hcr_ref0 (hae_k ▸ hsz_eq) hcr3_al hmk
        fun hE vsE mE hsbE hmE => haLimW ▸ hDrop hE nv_k cnt idx false vsE mE hsbE hmE) ?_
    intro lit_k v hlit_ar hl_in_cl hv_eq hnot_pos; rw [coneOccScanNonposSub_decomp]
    refine cone_occ_scan_nonpos_wp hb haLimW (hae_k ▸ hng) hcr_ref hk_lt hsz_cv hcnt_le hk1
      hlit_ar hl_in_cl hnot_pos hv_eq hs_k hmk
      (fun nv_u cnt_u vs_u' m_u' hc1 hs_u' hmu' =>
        ih (nv_u, cnt_u, idx + 1, ()) m_u'
          (by dsimp only; rw [hk1]; exact cn_sub_lt_sub (Nat.lt_succ_self _) hk_lt)
          ⟨hk1 ▸ hk_lt, hc1, vs_u', hs_u', hmu'⟩) hDrop0 hDrop0 ?_
    intro Jn lv tm _ hlv_eq hlv_lt htm_get hJn; rw [coneOccScanVarSub_decomp]
    refine cone_occ_scan_var_wp
      (VarInv := fun nv_u lim_u drop_u m_u =>
        lim_u = false ∧ drop_u = false ∧ nv_k.toNat ≤ nv_u.toNat ∧ ∃ ilv, ilv < nv_u.toNat ∧ ∃ vs_u,
            ConeSavedBase F0 F_cur h0 vs0 h vs_u cv qi_l nvW ws0 nv_u.toNat sw_n false ∧
            vs_u.arena = ar0 ∧ vs_u.tmp_lits = vs_k.tmp_lits ∧
            (∀ j < nv_k.toNat, vs_u.work_stk1[j]? = vs_k.work_stk1[j]?) ∧
            (vs_u.work_stk1[ilv]?.getD 0#32).toNat = lit_k.toNat / 2 ∧
            vs_u.tarjan_mark[lit_k.toNat / 2]?.getD 0#32 = BitVec.ofNat 32 (ilv + 1) ∧
            (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_u ⋆ R) m_u) haLimW
      (fun nv_u lim_u drop_u m_u ⟨hlim_u, hdrop_u, hnvku, ilv, hilv, vs_u, hs_u, haru, htmpu,
          hwku, hwlv, htlv, hmu⟩ =>
        cone_occ_scan_tmp_wp hb hlv_eq hs_k hs_u haru htmpu hwku hnvku hk_lt hsz_cv hcnt_le
          hlit_ar hilv hwlv htlv hnd_cl hcr3_bd hsz_eq hlv_lt hk1 hlim_u hdrop_u hmu (hJn nv_u))
      (fun _ => hDrop h nv_k cnt idx true vs_k mk hsb_k.toLimTrue hmk)
      (fun htm0 hlt_mvA Ju hJu =>
        cone_occ_scan_push_wp hb hmin hpKimp haLimW hsb_k hae_k hlv_lt
          (by rw [hlv_eq, htm_get, htm0]) (haMvAlloc ▸ Nat.lt_of_not_ge hlt_mvA) hqi_nv hmk
          fun nv_u ilv vs_u m_u hnvku hilv hs_u haru htmpu hwku hwlv htlv hmu =>
            hJu nv_u m_u ⟨rfl, rfl, hnvku, ilv, hilv, vs_u, hs_u, haru, htmpu, hwku,
              hlv_eq ▸ hwlv, hlv_eq ▸ htlv, hmu⟩)
      (fun hne0 => by
        obtain ⟨ilv, hilv, hws_ilv, htm_ilv⟩ :=
          (hsb_k.hcone.rev (lit_k.toNat / 2) (by rw [← hlv_eq]; exact hlv_lt)).elim
            (fun h0 => absurd (htm_get.symm.trans h0) hne0) id
        exact ⟨rfl, rfl, le_refl _, ilv, hilv, vs_k, hsb_k, hae_k, rfl,
          fun _ _ => rfl, hws_ilv, htm_ilv, hmk⟩)
  · have hge : ¬ idx.toNat < sz.toNat := by rw [← haSz]; assumption
    exact haLimW ▸ hDone nv_k cnt idx vs_k mk hs_k
      (Nat.le_antisymm hik_le (Nat.le_of_not_lt hge)) hcnt_le hmk
private theorem cone_occ_clause_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp pK p2 : Val i64}
    {cr sz cv nvW ncW qi_l : BitVec 32} {sw_n : BitVec 64} {sw_ovf limW : Bool}
    {aSwMax aSwN : Val i64} {aSwOvf aLimW : Val .bool} {aCr aSz aMvAlloc aMvC aNvW : Val i32}
    {vs0 vsW : ArrVals} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jw Jc : Tup Cont [[i64, .bool, i32, i32, .bool, i64]]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax = h0.max_vars) (haSwN : aSwN = sw_n) (haSwOvf : aSwOvf = sw_ovf)
    (haCr : aCr = cr) (haSz : aSz = sz) (haMvAlloc : aMvAlloc.toNat = sweepConeMvAlloc h0 vs0)
    (haLimW : aLimW = limW) (haNvW : aNvW = nvW) (hlimW : limW = false)
    (hnd_cl : ((arenaClauseLits vsW.arena cr.toNat).map (· / 2)).Nodup)
    (hcr_ref0 : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng : arenaClauseGarb vsW.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsW.arena cr.toNat) (hsz_cv : sz.toNat ≤ h0.cur_vars.toNat)
    (hcr3_al : cr.toNat + 3 + sz.toNat ≤ h0.arena_len.toNat)
    (hcr3_bd : cr.toNat + 3 + sz.toNat ≤ vsW.arena.length) (hqi_nv : qi_l.toNat < nvW.toNat)
    (hbW : ConeBase F0 F_cur h0 vs0 h vsW cv qi_l nvW.toNat sw_n false)
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vsW ⋆ R) m0)
    (hk_drop : ∀ (h' : FullHdr) nv' nc' lim' vs' m', nvW.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat sw_n lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      Jw.1 (aSwN, aSwOvf, nv', nc', lim', p2, ()) m')
    (hk_add : ∀ (h' : FullHdr) swN' swOvf' nv' nc' lim' vs' m', nvW.toNat ≤ nv'.toNat →
      ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      Jc.1 (swN', swOvf', nv', nc', lim', p2, ()) m') :
    wp Γ Q X (coneOccClauseSub hp h0.work_stk1 h0.tarjan_mark h0.shrink_stk aSwMax h0.arena
      h0.values h0.tmp_lits h0.flags h0.repr aMvC aMvAlloc pK pKimp Jw aSwN aSwOvf aNvW ncW aLimW
      Jc aCr p2 aSz) m0 := by
  let ws0 := vsW.work_stk1; let ar0 := vsW.arena; rw [coneOccClauseSub_decomp]
  refine wp_join_group (ts := [i32, .bool, .bool, i32, i32]) (fun (nvE, limE, dropE, cntE, idxE,
      ()) mE => ∃ hE vsE, ConeSavedBase F0 F_cur h0 vs0 hE vsE cv qi_l nvW ws0 nvE.toNat sw_n limE ∧
      (dropE = false → hE = h ∧ limE = false ∧
        ConeScanBase F0 F_cur h0 vs0 h vsE cv qi_l nvW ws0 ar0 cr
          nvE.toNat sw_n cntE.toNat idxE.toNat ∧ idxE.toNat = sz.toNat ∧ cntE.toNat ≤ idxE.toNat) ∧
      (Eq (hE.At hp) ⋆ ArrSet hE sweepConeArrs vsE ⋆ R) mE) ?_
    (fun Jcl hJcl => cone_occ_scan_wp hFwdMark hb hmin hpKimp haCr haSz haMvAlloc haLimW haNvW hlimW
      hnd_cl hcr_ref0 hng hsz_eq hsz_cv hcr3_al hcr3_bd hqi_nv hbW hm0
      (fun hE nvE cntE idxE limE vsE mE hsE hmE =>
        hJcl (nvE, limE, true, cntE, idxE, ()) mE
          ⟨hE, vsE, hsE, fun h => absurd h (by decide), hmE⟩)
      (fun nvE cntE idxE vsE mE hsbE hik_eq hcnt_le hmE =>
        hJcl (nvE, limW, false, cntE, idxE, ()) mE ⟨h, vsE, hlimW.symm ▸ hsbE.toSaved,
            fun _ => ⟨rfl, hlimW, hsbE, hik_eq, hcnt_le⟩, hmE⟩))
  rintro _ ⟨nvE, limE, dropE, cntE, idxE, ⟨⟩⟩ mE ⟨hE, vsE, hsE, hndrop, hmE⟩
  have hsav_ge1 : 1 ≤ nvW.toNat := hbW.hcone.nv_ge1; c0_hfast_nogrp_nobound
  · refine cone_rollback_loop_wp (aSavedNv := Arg.var aNvW) (aNv := Arg.var nvE)
      (k_done := fun nvr => Expr.jump (ts := [i64, .bool, i32, i32, .bool, i64]) Jw.1
        (Arg.var aSwN, Arg.var aSwOvf, Arg.var nvr,
         Arg.var (ncW : Val i32), Arg.var limE, Arg.var p2, ())) haNvW rfl hb hmin hqi_nv
      hsav_ge1 hsE hmE
      fun vsR mR hsbR hmR => hk_drop hE nvW ncW limE vsR mR (le_refl _) hsbR.toConeBase hmR
  · obtain ⟨rfl, hlim_f, hsbE, hik_eq, _⟩ := hndrop (by assumption)
    have hcnt_le_nv := cone_cnt_le_nv hsbE.hlts hsbE.hnd
    have hmv_ub := (kittenMaxVars_bounds hmin).2.1
    have hcnt28 : cntE.toNat < 2 ^ 28 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hcnt_le_nv (Nat.le_trans hsE.hcone.nv_le_maxV hmv_ub))
        (by decide)
    have hcnt_tmp : cntE.toNat ≤ vsE.tmp_lits.length := (cone_len_tmp hsE.hlen).symm ▸
        Nat.le_trans hcnt_le_nv (Nat.le_trans hsE.hcone.nv_le_cv hb.dense.cur_vars_le)
    have hcr_refE : cr.toNat ∈ arenaClauseRefs vsE.arena h0.arena_len.toNat :=
      hsE.hcone.hrefs.symm ▸ hcr_ref0
    have hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((vsE.tmp_lits.take cntE.toNat).map
        fun l => 2 * (vsE.work_stk1[l.toNat / 2]?.getD 0#32).toNat + l.toNat % 2)) := by
      refine cone_occ_clause_entails_filtered hsE.hcone.hhdr hsE.hcone.hdense hsE.hro.1 hcr_refE
        (hsbE.har.symm ▸ hng) fun l hl => ?_
      rw [hsbE.har] at hl
      rw [cone_mem_arenaClauseLits_iff hsz_eq hcr3_bd] at hl; obtain ⟨i, hi, rfl⟩ := hl
      have hbi : cr.toNat + 3 + i < ar0.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hcr3_bd
      simpa [ar0, List.getElem?_eq_getElem hbi, Option.getD_some] using hsbE.hcov i (hik_eq ▸ hi)
    refine cone_occ_add_clause_block_wp
      (aSwMax := Arg.var aSwMax) (aSwN := Arg.var aSwN) (aSwOvf := Arg.var aSwOvf)
      (aCr := Arg.var aCr) (aSz := Arg.var cntE) (aSavedNv := Arg.var aNvW)
      (aNv := Arg.var nvE) (aNc := Arg.var (ncW : Val i32))
      (aMvC := Arg.var aMvC) (aLim := Arg.var limE)
      (k_done := fun swN' swOvf' nv' nc' lim' =>
        Expr.jump (ts := [i64, .bool, i32, i32, .bool, i64]) Jc.1
          (Arg.var swN', Arg.var swOvf', Arg.var nv', Arg.var nc', Arg.var lim', Arg.var p2, ()))
      hAddImp hb hmin hpK haSwMax haSwN haSwOvf haCr rfl haNvW
      rfl rfl rfl hcr_ref0 hsbE.toSaved hqi_nv hsav_ge1 hcnt28 hcnt_tmp hsbE.hlts hent hlim_f hmE
      fun swN' swOvf' nv' nc' lim' vs' m' hsav_le' hb' hm' =>
        hk_add _ swN' swOvf' nv' nc' lim' vs' m' hsav_le' hb' hm'
private theorem cone_occ_watch_body_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp pKimp pK pWEnd : BitVec 64}
    {cv nv_w nc_w layerEnd lit : BitVec 32} {sw_n : BitVec 64} {sw_ovf lim_w : Bool}
    {aSwMax : Val i64} {aMvAlloc aMvC : Val i32}
    {pw p1 : BitVec 64} {qi_l : BitVec 32} {vs0 vs_w : ArrVals} {R : Mem 64 → Prop}
    {mw : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jwe Jw Jc : Tup Cont [[i64, .bool, i32, i32, .bool, i64]]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax = h0.max_vars) (haMvAlloc : aMvAlloc.toNat = sweepConeMvAlloc h0 vs0)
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
      Jw.1 (swN', swOvf', nv', nc', lim', pw + 1#64 + 1#64, ()) m')
    (hAdd : ∀ (h' : FullHdr) swN' swOvf' nv' nc' lim' vs' m', layerEnd.toNat ≤ nv'.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs0.arena vs0.watch_stk
        lit.toNat (pw.toNat + 2) (pWEnd.toNat - (pw.toNat + 2)) →
      pw.toNat + 2 ≤ pWEnd.toNat → ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      Jc.1 (swN', swOvf', nv', nc', lim', pw + 1#64 + 1#64, ()) m')
    (_hBrk : Jwe.1 (sw_n, sw_ovf, nv_w, nc_w, lim_w, p1, ()) mw) :
    wp Γ Q X (coneOccWatchBodySub hp h0.work_stk1 h0.tarjan_mark h0.shrink_stk aSwMax
      h0.watch_stk h0.arena h0.values h0.tmp_lits h0.flags h0.repr aMvC aMvAlloc pK pKimp pWEnd
      Jwe Jw sw_n sw_ovf nv_w nc_w lim_w p1 Jc) mw := by
  have hh := hb_w.hcone.hhdr; have hptrs := hh.ptrs
  subst hlim_f; rw [hp1_eq, coneOccWatchBodySub_decomp]
  have hwstk_eq : vs_w.watch_stk = vs0.watch_stk := hb_w.hro.2.2.1
  have hp_wstk : pw.toNat < vs_w.watch_stk.length :=
    hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hp_lt hwEnd_ws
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
  unfold coneOccWatchBodySlice; c0_hfast_nogrp_nobound
  · rw [hp1_eq] at _hBrk; exact _hBrk
  · rw [hp1_eq] at hp1_nat; have hwcap := hb.dense.wcap_lt
    have hp1_lt : (pw + 1#64).toNat < pWEnd.toNat :=
      Nat.lt_of_not_ge ‹¬ pWEnd.toNat ≤ (pw + 1#64).toNat›
    have hp2_le : pw.toNat + 2 ≤ pWEnd.toNat := by rw [hp1_nat] at hp1_lt; exact hp1_lt
    have hws_len : vs_w.watch_stk.length = h0.wcap.toNat := hb_w.hlen .watch_stk (by decide)
    have hp1_wstk_n : pw.toNat + 1 < vs_w.watch_stk.length :=
      hwstk_eq.symm ▸ Nat.lt_of_lt_of_le (hp1_nat ▸ hp1_lt) hwEnd_ws
    have hcr_at : vs_w.watch_stk[pw.toNat + 1]'hp1_wstk_n = cr := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem hp1_wstk_n, hwstk_eq, hcr_s]
    have ha_w : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs_w.arena := by
      rw [← hh.cur_vars, ← hh.arena_len]; exact hb_w.hcone.hdense.witness.arena
    have hwf := ha_w.refs_wf cr.toNat hcr_ref; have har_s := cone_len_ar hb_w.hlen
    have hal_le := hb.dense.arena_len_le; have hacap := hb.dense.arena_cap_lt
    have hcr3_cap : cr.toNat + 3 ≤ h0.arena_cap.toNat := Nat.le_trans hwf.1 hal_le
    have har_cr2_bd : cr.toNat + 2 < vs_w.arena.length :=
      har_s.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat) hcr3_cap
    have har_cr_bd : cr.toNat < vs_w.arena.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 0 < 2) _) (Nat.le_of_lt har_cr2_bd)
    have hcr2_61 : cr.toNat + 2 < 2 ^ 61 := cn_lt61_db (har_s ▸ har_cr2_bd) hacap
    let sz : BitVec 32 := vs_w.arena[cr.toNat + 2]'har_cr2_bd
    have hsz_core : sz.toNat = arenaClauseSize vs_w.arena cr.toNat := by
      unfold arenaClauseSize; rw [List.getElem?_eq_getElem har_cr2_bd, Option.getD_some]
    rw [← hptrs.2.2.2.2.2.2.1, ← hptrs.2.2.2.2.2.1]
    refine wp_ld32_c .watch_stk (by decide) rfl (cone_addr_u64 h.watch_stk _ hp1_nat) hmw
      hp1_wstk_n (cn_lt61_db (hws_len ▸ hp1_wstk_n) hwcap) ?_; rw [hcr_at]; c0_hfast_nogrp_nobound
    have hC := hCont h sw_n sw_ovf nv_w nc_w false vs_w mw hnv_mono hslice2' hp2_le hb_w hmw
    refine wp_ld_hdr64_c (off := 48) (by decide) (FullHdr.slice_arena_len h) hmw ?_
    c0_hfast_nogrp_nobound; · exact hC
    · have hcr2_nat : (BitVec.setWidth 64 cr + 2#64).toNat = cr.toNat + 2 := by
        rw [BitVec.toNat_add, Proofs.Common.bv32_setWidth64_toNat,
          show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_trans hcr2_61 (by decide))]
      refine wp_ld32_c .arena (by decide) rfl (cone_addr_u64 h.arena _ hcr2_nat) hmw har_cr2_bd
        hcr2_61 ?_; c0_hfast_nogrp_nobound
      refine wp_ld32_c .arena (by decide) rfl (cone_addr_u32 h.arena cr rfl) hmw har_cr_bd
        (Nat.lt_of_le_of_lt (Nat.le_add_right cr.toNat 2) hcr2_61) ?_; c0_hfast_nogrp_nobound
      · exact hC
      · exact hC
      · refine wp_ld_hdr64_c (off := 48) (by decide) (FullHdr.slice_arena_len h) hmw ?_
        c0_hfast_nogrp_nobound; · exact hC
        · have hgr0' : vs_w.arena[cr.toNat]'har_cr_bd &&&
              ((0x00080000#32 ||| 0x00400000#32) ||| 0x04000000#32) = 0#32 := by assumption
          obtain ⟨hng, hcr3_bd, hsz_cv, hcr3_al⟩ :=
            cone_occ_hdr_ok har_cr_bd hb hh hb_w.hlen hb_w.hcone.hdense hcr_ref hsz_core hgr0'
          rw [hptrs.2.2.2.2.2.1]
          refine cone_occ_clause_wp hAddImp hFwdMark hb hmin hpKimp hpK haSwMax rfl rfl
            rfl rfl haMvAlloc rfl rfl rfl
            ((hh.arena_len ▸ hb_w.hcone.hdense.arena_nodup) cr.toNat hcr_ref hng) hcr_ref0 hng
            hsz_core hsz_cv hcr3_al hcr3_bd (Nat.lt_of_lt_of_le hqi_le hnv_mono) hb_w hmw
            (fun h' nv' nc' lim' vs' m' hnv'_le hb' hm' => hCont h' sw_n sw_ovf nv' nc' lim' vs' m'
              (Nat.le_trans hnv_mono hnv'_le) hslice2' hp2_le hb' hm')
            (fun h' swN' swOvf' nv' nc' lim' vs' m' hnv'_le hb' hm' => hAdd h' swN' swOvf' nv' nc'
              lim' vs' m' (Nat.le_trans hnv_mono hnv'_le) hslice2' hp2_le hb' hm')

/-! ## 4. Watch, Layer, & Exit Sub-Loop Expressions and WP Proofs -/

private theorem cone_k_elem_ptr (L : KittenLayout) (_hL : L.Valid) (pScr : BitVec 64) (j : Nat)
    (_hj : j ≤ 32) :
    L.kPtr pScr + BitVec.ofNat 64 (4 * j) = pScr + BitVec.ofNat 64 (4 * (L.k6Base + j)) := by
  unfold KittenLayout.kPtr; rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
private theorem cone_qnext_elem_ptr {L : KittenLayout} {E : KittenSub} (hL : L.Valid)
    (heff : E.effV ≤ L.maxV) (pScr : BitVec 64) {kmv nv : BitVec 32}
    (hkmv : kmv.toNat = E.effV) (hnv1 : 1 ≤ nv.toNat) (_hnv_eff : nv.toNat ≤ E.effV) :
    L.kPtr pScr + BitVec.setWidth 64 (32#32 + 3#32 * kmv) * 4#64 + BitVec.setWidth 64 (nv - 1#32)
      * 4#64 = pScr + BitVec.ofNat 64 (4 * (L.k6Base + E.oQNext + (nv.toNat - 1))) := by
  have h32k : 32 + 3 * E.effV < 2 ^ 32 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_trans heff hL.2.1)) 32) (by decide)
  have h1 : BitVec.setWidth 64 (32#32 + 3#32 * kmv) = BitVec.ofNat 64 E.oQNext := by
    apply BitVec.eq_of_toNat_eq; rw [Proofs.Common.bv32_setWidth64_toNat, BitVec.toNat_add,
      BitVec.toNat_mul, hkmv, show (32#32 : BitVec 32).toNat = 32 from rfl,
      show (3#32 : BitVec 32).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ 32) h32k), Nat.mod_eq_of_lt h32k,
      BitVec.toNat_ofNat, show E.oQNext = 32 + 3 * E.effV from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans h32k (by decide))]
  have h2 : BitVec.setWidth 64 (nv - 1#32) = BitVec.ofNat 64 (nv.toNat - 1) := by
    have hle1 : (1#32 : BitVec 32).toNat ≤ nv.toNat := hnv1
    apply BitVec.eq_of_toNat_eq; rw [Proofs.Common.bv32_setWidth64_toNat,
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle1),
      show (1#32 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.lt_trans nv.isLt (by decide)))]
  unfold KittenLayout.kPtr; rw [h1, h2, BitVec.add_assoc, BitVec.add_assoc]
  simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm _ 4,
    ← Nat.add_assoc, ← Nat.mul_add]
private theorem cone_watch_loop_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h_p : FullHdr} {hp pKimp pK pWEnd : BitVec 64}
    {cv qi_l curTmk layerEnd pol lit nv0 nc0 : BitVec 32} {swN0 pOff : BitVec 64}
    {swOvf0 lim0 : Bool}
    {aSwMax : Val i64} {aPol aLit aCv aCurTmk aMvAlloc aMvC aLayerStart : Val i32}
    {vs0 vs_p : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jpol : Tup Cont [[i64, .bool, i32, i32, .bool, i32]]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax = h0.max_vars) (haPol : aPol = pol) (haLit : aLit = lit) (haCv : aCv = cv)
    (haCurTmk : aCurTmk = curTmk) (haMvAlloc : aMvAlloc.toNat = sweepConeMvAlloc h0 vs0)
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
      Jpol.1 (swN', swOvf', nv', nc', lim', aPol + 1#32, ()) m') :
    wp Γ Q X (coneWatchLoopSub hp h0.work_stk1 h0.tarjan_mark h0.shrink_stk aSwMax h0.watch_stk
      h0.arena h0.values h0.tmp_lits h0.flags h0.repr aMvC aMvAlloc pK pKimp aLayerStart aCv
      aCurTmk Jpol swN0 swOvf0 nv0 nc0 lim0 aPol aLit pOff pWEnd) m := by
  rw [coneWatchLoopSub_decomp]
  refine wp_join_group (ts := [i64, .bool, i32, i32, .bool, i64])
    (fun (swN', swOvf', nv', nc', lim', _, ()) m' => layerEnd.toNat ≤ nv'.toNat ∧
      ∃ h' vs', ConeBase F0 F_cur h0 vs0 h' vs' cv qi_l nv'.toNat swN' lim' ∧
        (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m')
    (fun _ ⟨swN', swOvf', nv', nc', lim', _, ⟨⟩⟩ m' ⟨hle, h', vs', hsb', hm'⟩ => by
      rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      exact hExit h' swN' swOvf' nv' nc' lim' vs' m' hle hsb' hm') ?_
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
    (fun st => pWEnd.toNat - st.2.2.2.2.2.toNat) JwInv
    (fun Jw hJw => hJw (swN0, swOvf0, nv0, nc0, lim0, pOff) m
      ⟨hpOff_le, hle_nv0, hslice0, h_p, vs_p, hsb0, hm⟩) ?_
  rintro Jw ⟨swN_w, swOvf_w, nv_w, nc_w, lim_w, pw⟩ mw
    ⟨hpw_le, hle_nv_w, hslice_w, h_w, vs_w, hcb_w, hmw⟩ ih_w
  rw [Blocks.get_here]; dsimp only; c0_hfast_nogrp_nobound
  · exact hJwe (swN_w, swOvf_w, nv_w, nc_w, lim_w, pw, ()) mw ⟨hle_nv_w, h_w, vs_w, hcb_w, hmw⟩
  · have hpw_lt : pw.toNat < pWEnd.toNat := ‹_›; have hlim_f : lim_w = false := ‹_›; subst hlim_f
    have hh_w := hcb_w.hcone.hhdr; have hptrs_w := hh_w.ptrs
    have hwstk_eq : vs_w.watch_stk = vs0.watch_stk := hcb_w.hro.2.2.1
    have hpw_ws : pw.toNat < vs_w.watch_stk.length :=
      hwstk_eq.symm ▸ Nat.lt_of_lt_of_le hpw_lt hwEnd_ws
    have hwcap := hb.dense.wcap_lt; have hws_l := cone_len_wstk hlen0; rw [← hptrs_w.2.2.2.2.2.2.1]
    refine wp_ld32_c .watch_stk (by decide) rfl (cone_addr_u64 h_w.watch_stk pw rfl) hmw hpw_ws
      (cn_lt61_db (hws_l ▸ hwstk_eq ▸ hpw_ws) hwcap) ?_; c0_hfast_nogrp_nobound
    rw [hptrs_w.2.2.2.2.2.2.1]; let p1 := pw + 1#64
    have hp1_nat : p1.toNat = pw.toNat + 1 := cn_bv64_add1_of_lt hpw_lt
    have hdec1 : pWEnd.toNat - p1.toNat < pWEnd.toNat - pw.toNat :=
      hp1_nat.symm ▸ cn_sub_lt_sub (Nat.lt_succ_self _) hpw_lt
    have hp2 : (pw + 1#64 + 1#64).toNat = pw.toNat + 2 := by
      have hpw_cap : pw.toNat < h0.wcap.toNat := hws_l ▸ hwstk_eq ▸ hpw_ws
      rw [BitVec.toNat_add, hp1_nat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hpw_cap hwcap) 2)
          (by decide))]
    refine wp_join_group (ts := [i64, .bool, i32, i32, .bool, i64])
      (fun (sN', sO', nv', nc', lim', p', ()) m' =>
        pw.toNat < p'.toNat ∧ JwInv (sN', sO', nv', nc', lim', p') m')
      (fun _ ⟨sN', sO', nv', nc', lim', p', ⟨⟩⟩ m' ⟨hlt', hinv'⟩ =>
        ih_w (sN', sO', nv', nc', lim', p') m' (cn_sub_lt_sub hlt' hinv'.1) hinv') ?_
    intro Jc hJc
    have hcurTmk_w : curTmk = vs_w.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
      rw [hcb_w.htmk, ← hsb0.htmk, ← hcurTmk]
    c0_hfast_nogrp_nobound
    · have hw0_s : vs0.watch_stk[pw.toNat]? = some (vs_w.watch_stk[pw.toNat]'hpw_ws) :=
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
            ⟨hp1_nat.symm ▸ Nat.lt_succ_self _, by dsimp only; rw [hp1_nat]; exact hp1_le, hle1,
             by dsimp only; rw [hp1_nat]; exact hsl1, h_w, vs1, hcb1, hm1⟩)
        (hJwe (swN_w, swOvf_w, nv_w, nc_w, true, p1, ()) mw
          ⟨hle_nv_w, h_w, vs_w, hcb_w.toLimTrue, hmw⟩)
    · have hw0_occ : (vs0.watch_stk[pw.toNat]?.getD 0#32 &&& 0x80000000#32) = 0#32 := by
        rw [← hwstk_eq, List.getElem?_eq_getElem hpw_ws, Option.getD_some]; assumption
      refine cone_occ_watch_body_wp hAddImp hFwdMark hb hmin hpKimp hpK haSwMax haMvAlloc rfl
        rfl hpw_lt hp1_nat hwEnd_ws hslice_w hw0_occ hqi_le hle_nv_w hcb_w hmw
        (fun h' sN' sO' nv' nc' lim' vs' m' hle' hsl2 hp2_le hcb' hm' =>
          ih_w (sN', sO', nv', nc', lim', pw + 1#64 + 1#64) m'
            (by dsimp only; rw [hp2]
                exact cn_sub_lt_sub (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hp2_le)
            ⟨by rw [hp2]; exact hp2_le, hle', by rw [hp2]; exact hsl2, h', vs', hcb', hm'⟩)
        (fun h' sN' sO' nv' nc' lim' vs' m' hle' hsl2 hp2_le hcb' hm' =>
          hJc (sN', sO', nv', nc', lim', pw + 1#64 + 1#64, ()) m'
            ⟨hp2.symm ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _), by rw [hp2]; exact hp2_le, hle',
             by rw [hp2]; exact hsl2, h', vs', hcb', hm'⟩)
        (hJwe (swN_w, swOvf_w, nv_w, nc_w, false, p1, ()) mw ⟨hle_nv_w, h_w, vs_w, hcb_w, hmw⟩)
  · exact hJwe (swN_w, swOvf_w, nv_w, nc_w, lim_w, pw, ()) mw ⟨hle_nv_w, h_w, vs_w, hcb_w, hmw⟩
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
    {mcC layerStart nv0 nc0 dep1 : BitVec 32} {swN0 : BitVec 64} {swOvf0 lim0 : Bool}
    {aSwMax : Val i64} {aMvAlloc aMvC : Val i32}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jd : Tup Cont [[i64, .bool, i32, i32, i32, i32, .bool]]}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hdw : DenseWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax = h0.max_vars) (haMvAlloc : aMvAlloc.toNat = sweepConeMvAlloc h0 vs0)
    (hqi_nv : layerStart.toNat ≤ nv0.toNat)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs) (hgu : ConeGuOk h0 vs0 vs)
    (hsw : ConeSwRefsOk h0 vs0 vs swN0) (hcone : ConeInv F0 F_cur h0 vs0 h_in vs nv0.toNat lim0)
    (hm : (Eq (h_in.At hp) ⋆ ArrSet h_in sweepConeArrs vs ⋆ R) m)
    (hDone : ∀ (h' : FullHdr) swN' swOvf' nv' nc' qi' lim' vs' m',
      qi'.toNat ≤ nv'.toNat → ArrLensOk h0 sweepConeArrs vs' → ConeRoEq vs0 vs' →
      ConeGuOk h0 vs0 vs' → ConeSwRefsOk h0 vs0 vs' swN' →
      ConeInv F0 F_cur h0 vs0 h' vs' nv'.toNat lim' →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' →
      Jd.1 (swN', swOvf', nv', nc', qi', dep1, lim', ()) m') :
    wp Γ Q X (coneLayerLoopSub hp h0.work_stk1 h0.tarjan_mark h0.shrink_stk aSwMax h0.watch_vec
      h0.watch_stk h0.arena h0.values h0.tmp_lits h0.flags h0.repr aMvC mcC aMvAlloc pK pKimp
      Jd swN0 swOvf0 nv0 nc0 layerStart lim0 dep1) m := by
  rw [coneLayerLoopSub_decomp]; let layerEnd := nv0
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
  rw [Blocks.get_here]; dsimp only; have hh_l := hcone_l.hhdr; have hptrs_l := hh_l.ptrs
  have hmv_lt := hb.dense.max_vars_lt; c0_hfast_nogrp_nobound
  · exact hDone h_l swN_l swOvf_l nv_l nc_l qi_l lim_l vs_l ml
      (Nat.le_trans hqi_l_le hle_nv_l) hlen_l hro_l hgu_l hsw_l hcone_l hml
  · have hqi_lt_l : qi_l.toNat < layerEnd.toNat := ‹_›
    have hqi_mv : qi_l.toNat < h0.max_vars.toNat :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hqi_lt_l hle_nv_l)
        (Nat.le_trans hcone_l.nv_le_cv hb.dense.cur_vars_le)
    have hqi_ws_bd : qi_l.toNat < vs_l.work_stk1.length :=
      (cone_len_ws1 hlen_l).symm ▸ cn_lt_2mv hqi_mv
    have hfwd := hcone_l.fwd qi_l.toNat (Nat.lt_of_lt_of_le hqi_lt_l hle_nv_l)
    let cv := vs_l.work_stk1[qi_l.toNat]'hqi_ws_bd
    have hcv_def : cv = vs_l.work_stk1[qi_l.toNat]?.getD 0#32 := by
      dsimp only [cv]; rw [List.getElem?_eq_getElem hqi_ws_bd, Option.getD_some]
    have hcv_tmk : vs_l.tarjan_mark[cv.toNat]?.getD 0#32 = BitVec.ofNat 32 (qi_l.toNat + 1) :=
      hcv_def ▸ hfwd.2
    have hcv_mv : cv.toNat < h0.max_vars.toNat :=
      Nat.lt_of_lt_of_le (hcv_def ▸ hfwd.1) hb.dense.cur_vars_le
    have hcv_tm_bd : cv.toNat < vs_l.tarjan_mark.length :=
      (cone_len_tmk hlen_l).symm ▸ cn_lt_2mv hcv_mv
    have hqi_l1_le : (qi_l + 1#32).toNat ≤ layerEnd.toNat := cn_bv32_add1_le hqi_lt_l
    have hqi_dec : layerEnd.toNat - (qi_l + 1#32).toNat < layerEnd.toNat - qi_l.toNat :=
      cn_bv32_add1_dec hqi_lt_l
    have hcb_l : ConeBase F0 F_cur h0 vs0 h_l vs_l cv qi_l nv_l.toNat swN_l lim_l :=
      ⟨hlen_l, hro_l, hgu_l, hsw_l, hcone_l, hcv_tmk, by rw [hcv_def]⟩
    rw [← hptrs_l.2.2.2.2.2.2.2.2.1, ← hptrs_l.2.2.2.2.2.2.2.2.2.1]
    refine wp_ld32_c .work_stk1 (by decide) rfl (cone_addr_u32 h_l.work_stk1 qi_l rfl) hml
      hqi_ws_bd (cn_lt61_db hqi_mv hmv_lt) ?_; c0_hfast_nogrp_nobound
    refine wp_ld32_c .tarjan_mark (by decide) rfl (cone_addr_u32 h_l.tarjan_mark cv rfl) hml
      hcv_tm_bd (cn_lt61_db hcv_mv hmv_lt) ?_; c0_hfast_nogrp_nobound
    rw [hptrs_l.2.2.2.2.2.2.2.2.1, hptrs_l.2.2.2.2.2.2.2.2.2.1]
    let JpolSt := BitVec 64 × Bool × BitVec 32 × BitVec 32 × Bool × BitVec 32
    let JpolInv : JpolSt → Mem 64 → Prop := fun st mp => st.2.2.2.2.2.toNat ≤ 2 ∧
      layerEnd.toNat ≤ st.2.2.1.toNat ∧ ∃ h_p vs_p,
        ConeBase F0 F_cur h0 vs0 h_p vs_p cv qi_l st.2.2.1.toNat st.1 st.2.2.2.2.1 ∧
        (Eq (h_p.At hp) ⋆ ArrSet h_p sweepConeArrs vs_p ⋆ R) mp
    refine wp_while_record_mem
      (fun s : JpolSt => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2, ()))
      (fun st => 2 - st.2.2.2.2.2.toNat) JpolInv
      (fun Jpol hJpol => hJpol (swN_l, swOvf_l, nv_l, nc_l, lim_l, 0#32) ml
        ⟨by dsimp only; decide, hle_nv_l, h_l, vs_l, hcb_l, hml⟩) ?_
    rintro Jpol ⟨swN_p, swOvf_p, nv_p, nc_p, lim_p, pol⟩ mp
      ⟨hpol_le, hle_nv_p, h_p, vs_p, hcb_p, hmp⟩ ih_p
    rw [Blocks.get_here]; dsimp only; have hh_p := hcb_p.hcone.hhdr; have hptrs_p := hh_p.ptrs
    have hNext := ih_l (swN_p, swOvf_p, nv_p, nc_p, qi_l + 1, lim_p) mp hqi_dec
      ⟨hqi_l1_le, hle_nv_p, h_p, vs_p, hcb_p.hlen, hcb_p.hro, hcb_p.hgu, hcb_p.hsw,
       hcb_p.hcone, hmp⟩
    c0_hfast_nogrp_nobound
    · exact hNext
    · have hpol_lt2 : pol.toNat < 2 := ‹_›
      have hpol_01 : pol = 0#32 ∨ pol = 1#32 := by
        cases hpn : pol.toNat with
        | zero => exact Or.inl (BitVec.eq_of_toNat_eq hpn)
        | succ a => cases a with
          | zero => exact Or.inr (BitVec.eq_of_toNat_eq hpn)
          | succ b =>
            have hge2 : 2 ≤ b + 2 := Nat.le_add_left 2 b
            exact absurd (hpn ▸ hpol_lt2) (Nat.not_lt.mpr hge2)
      let lit := (cv <<< (1 : Nat)) ||| pol
      have hcv_lt : cv.toNat < h0.cur_vars.toNat := hcv_def ▸ hfwd.1
      have hlit_lt : lit.toNat < 2 * h0.cur_vars.toNat := by
        have hcv_31 : cv.toNat < 2 ^ 31 := cn_lt31_db hcv_mv hmv_lt
        dsimp only [lit]; rw [cone_bv32_shl1_or_pol cv pol hcv_31 hpol_lt2]
        exact cn_2mul_lt_of_lt hcv_lt pol.toNat hpol_lt2
      have hlit_shl := cn_bv64_shl1_32 lit; have hlit_shl1 := cn_bv64_shl1_32_add1 lit
      have hwvec_eq : vs_p.watch_vec = vs0.watch_vec := hcb_p.hro.2.1
      have hwv_len := hlen0 .watch_vec (by decide); dsimp only [expectedArrLen] at hwv_len
      have hwv1_bd : 2 * lit.toNat + 1 < vs_p.watch_vec.length :=
        hwvec_eq.symm ▸ hwv_len.symm ▸ cn_2l1_lt hlit_lt hb.dense.cur_vars_le
      have hwv0_bd : 2 * lit.toNat < vs_p.watch_vec.length := Nat.lt_of_succ_lt hwv1_bd
      have hwv1_61 : 2 * lit.toNat + 1 < 2 ^ 61 :=
        cn_4mv_lt61 (cn_2l1_lt hlit_lt hb.dense.cur_vars_le) hmv_lt
      rw [← hptrs_p.2.2.2.1]
      refine wp_ld32_c .watch_vec (by decide) rfl (cone_addr_u64 h_p.watch_vec _ hlit_shl) hmp
        hwv0_bd (Nat.lt_of_succ_lt hwv1_61) ?_; c0_hfast_nogrp_nobound
      refine wp_ld32_c .watch_vec (by decide) rfl (cone_addr_u64 h_p.watch_vec _ hlit_shl1) hmp
        hwv1_bd hwv1_61 ?_; c0_hfast_nogrp_nobound
      have hwf := cone_wvec_facts hb hlen0 hdw hlit_lt
      have hwOff_p := cone_wvec_get64 (pol := pol) (lit := lit) hqi_ws_bd rfl rfl rfl hwvec_eq 0
        hwv0_bd; simp only [Nat.add_zero] at hwOff_p
      have hwSz_p := cone_wvec_get64 (pol := pol) (lit := lit) hqi_ws_bd rfl rfl rfl hwvec_eq 1
        hwv1_bd
      let tm0 := vs_l.tarjan_mark[cv.toNat]'hcv_tm_bd
      have hcurTmk_eq : tm0 - 1#32 = vs_p.tarjan_mark[cv.toNat]?.getD 0#32 - 1#32 := by
        rw [hcb_p.htmk, ← hcb_l.htmk, List.getElem?_eq_getElem hcv_tm_bd, Option.getD_some]
      refine cone_watch_loop_wp hAddImp hFwdMark hb hmin hlen0 hpKimp hpK haSwMax
        (pol := pol) (lit := lit) (cv := cv) (curTmk := tm0 - 1#32) ?_ ?_ ?_ ?_ haMvAlloc
        hpol_01 ?_ hqi_lt_l hle_nv_p hcurTmk_eq hcb_p ?_ ?_ ?_ hmp ?_ <;> try rfl
      · dsimp only; rw [hwOff_p, hwSz_p]; exact hwf.2.2.2.1
      · dsimp only; rw [hwOff_p, hwSz_p]; exact hwf.2.2.2.2.2.1
      · dsimp only; rw [hwOff_p, hwSz_p, hwf.2.2.2.2.1, hwf.1]; exact hdw.slices _ hlit_lt
      · intro h' sN' sO' nv' nc' lim' vs' m' hle' hcb' hm'
        exact ih_p (sN', sO', nv', nc', lim', pol + 1#32) m' (cn_bv32_add1_dec (y := 2#32) hpol_lt2)
          ⟨cn_bv32_add1_le (y := 2#32) hpol_lt2, hle', h', vs', hcb', hm'⟩
    · exact hNext
  all_goals
    exact hDone h_l swN_l swOvf_l nv_l nc_l qi_l lim_l vs_l ml
      (Nat.le_trans hqi_l_le hle_nv_l) hlen_l hro_l hgu_l hsw_l hcone_l hml

/-! ## 5. Exit Sub-Blocks (`gu[4]`, Shrink `n_imp`, `PH_SWEPT` Cleanup) & `Jd` Loop -/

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
    wp Γ Q X (coneExitGu4Slice h0.glue_used k_done) m := by
  have hh := hcone.hhdr; have hptrs := hh.ptrs; have hgu_len := cone_len_gu hlen
  have h5_bd : 5 < vs.glue_used.length := hgu_len.symm ▸ (by decide)
  have h4_bd : 4 < vs.glue_used.length := hgu_len.symm ▸ (by decide)
  rw [← hptrs.2.2.2.2.2.2.2.2.2.2.1]; unfold coneExitGu4Slice; c0_hfast_nogrp_nobound
  refine wp_ld32_c .glue_used (by decide) rfl rfl hm h5_bd (by decide) ?_; c0_hfast_nogrp_nobound
  refine wp_ld32_c .glue_used (by decide) rfl rfl hm h4_bd (by decide) ?_; c0_hfast_nogrp_nobound
  refine wp_join_group (ts := [i32]) (fun (_, ()) m' => ∃ vs',
    ArrLensOk h0 sweepConeArrs vs' ∧ ConeRoEq vs0 vs' ∧ ConeGuOk h0 vs0 vs' ∧
    ConeSwRefsOk h0 vs0 vs' sw_n ∧ ConeInv F0 F_cur h0 vs0 h vs' nv lim ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m')
    (fun _ ⟨_, ⟨⟩⟩ m' ⟨vs', hl', hr', hg', hs', hc', hm'⟩ => by
      rw [Blocks.get_here]; exact hDone vs' m' hl' hr' hg' hs' hc' hm') ?_
  intro Jg hJg; c0_hfast_nogrp_nobound
  · refine wp_join_group (ts := [i32]) (fun (k, ()) m1 => 1 ≤ k.toNat ∧ m = m1) ?_
      (fun _ hJk => by
        c0_hfast_nogrp_nobound
        · exact hJk (4#32, ()) m ⟨by decide, rfl⟩
        · have hne : vs.glue_used[4]'h4_bd ≠ 0#32 := ‹_›
          exact hJk (vs.glue_used[4]'h4_bd, ()) m ⟨cn_bv32_ne0_pos hne, rfl⟩)
    rintro _ ⟨k0, ⟨⟩⟩ m1 ⟨hk0_pos, rfl⟩; rw [Blocks.get_here]
    refine wp_loop_inv (ts := [i32]) (fun (kw, ()) mw => 1 ≤ kw.toNat ∧ m = mw)
      (fun (kw, ()) _ => 0x80000000 - kw.toNat)
      (fun _ hJw => by c0_hfast_nogrp_nobound; exact hJw (k0, ()) m ⟨hk0_pos, rfl⟩) ?_
    rintro Jw ⟨kw, ⟨⟩⟩ mw ⟨hkw_pos, rfl⟩ ih; rw [Blocks.get_here]
    refine wp_join0 (fun m2 => m = m2) (fun _ m2 hm2 => by
      subst m2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound; let gu' := vs.glue_used.set 4 kw
      let vs' := vs.set .glue_used gu'
      refine wp_st32_c (vs' := vs') .glue_used (by decide) rfl rfl
        (fun _ hne => ArrVals.get_set_ne vs hne _) rfl hm h4_bd (by decide) fun m3 hm3 => ?_
      c0_hfast_nogrp_nobound
      have hlen' : ArrLensOk h0 sweepConeArrs vs' :=
        arrLensOk_set hlen .glue_used gu' ((List.length_set).trans hgu_len)
      have hro' : ConeRoEq vs0 vs' := coneRoEq_set hro .glue_used (by decide)
        ⟨by decide, by decide, by decide, by decide⟩ gu'
      have hgu33 : gu'[swpGuHwm]? = vs.glue_used[swpGuHwm]? := List.getElem?_set_ne (by decide)
      have hgu35 : gu'[swpGuImported]? = vs.glue_used[swpGuImported]? :=
        List.getElem?_set_ne (by decide)
      have hgu' : ConeGuOk h0 vs0 vs' := ⟨(List.length_set).trans hgu_len,
         fun i hi h0' h1 h2 h3 h4 h5 h33 h35 => by
           simpa only [vs', arrset_simp, gu', List.getElem?_set_ne (Ne.symm h4)] using
             hgu.gu_other i hi h0' h1 h2 h3 h4 h5 h33 h35,
         by simpa only [vs', arrset_simp, hgu33] using hgu.hwm_clean,
         by simpa only [vs', arrset_simp, hgu33, hgu35] using hgu.hwm_ge⟩
      have hdense' : SweepDenseInvW F0 F_cur h vs' :=
        sweepDenseInvW_congr hcone.hdense rfl rfl rfl rfl hcone.hdense.cur_level_zero rfl
          hcone.hdense.witness.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
          hcone.hdense.lit_marks_clear
      have hcone' : ConeInv F0 F_cur h0 vs0 h vs' nv lim :=
        { hcone with
          hdense := hdense'
          nimp_le_maxV := by simpa only [vs', arrset_simp, hgu35] using hcone.nimp_le_maxV
          nimp_le_mvA := by simpa only [vs', arrset_simp, hgu35] using hcone.nimp_le_mvA
          nimp_le_cv := by simpa only [vs', arrset_simp, hgu35] using hcone.nimp_le_cv
          k_inv := by simpa only [vs', arrset_simp, hgu35] using hcone.k_inv
          k_bdd := by simpa only [vs', arrset_simp, hgu35] using hcone.k_bdd
          k_trl_bdd := by simpa only [vs', arrset_simp, hgu35] using hcone.k_trl_bdd
          kimp_ok := fun i hi => by simpa only [vs', arrset_simp, hgu35] using hcone.kimp_ok i hi
          kext_lt := fun ki hki =>
            hcone.kext_lt ki (by simpa only [vs', arrset_simp, hgu35] using hki)
          kext_nodup := fun a ha b hb' hab =>
            hcone.kext_nodup a (by simpa only [vs', arrset_simp, hgu35] using ha) b
              (by simpa only [vs', arrset_simp, hgu35] using hb') hab
          kimp_live := fun hlf =>
            by simpa only [vs', arrset_simp, hgu35] using hcone.kimp_live hlf }
      exact hJg (kw, ()) m3 ⟨vs', hlen', hro', hgu', ⟨hsw.le_max, hsw.mem_refs⟩, hcone', hm3⟩) ?_
    intro _ hJwExit; c0_hfast_nogrp_nobound
    · have hlt : kw.toNat < 2147483648 := ‹_›
      have hsh : (kw <<< (1 : Nat)).toNat = 2 * kw.toNat := cn_bv32_shl1 hlt
      have hlt_2kw : kw.toNat < 2 * kw.toNat := by
        rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hkw_pos
      exact ih (kw <<< (1 : Nat), ()) m
        (by dsimp only; rw [hsh]; exact Nat.sub_lt_sub_left hlt hlt_2kw)
        ⟨hsh.symm ▸ Nat.le_trans hkw_pos (Nat.le_of_lt hlt_2kw), rfl⟩
    · exact hJwExit m rfl
    · exact hJwExit m rfl
  · exact hJg (vs.glue_used[4]'h4_bd, ()) m ⟨vs, hlen, hro, hgu, hsw, hcone, hm⟩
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
    wp Γ Q X (coneExitShrinkSlice h0.glue_used pK k_done) m := by
  let L := kittenLayoutOfCap h0.scratch_cap.toNat
  have hL := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hL_scr := kittenLayoutOfCap_scrLen hmin; have hh := hcone.hhdr; have hptrs := hh.ptrs
  have hgu_len := cone_len_gu hlen; have hscr_L : vs.scratch_buf.length = L.scrLen :=
    hcone.scr_len.trans hL_scr.symm
  have h35_bd : 35 < vs.glue_used.length := hgu_len.symm ▸ (by decide)
  have hscr_bd : ∀ j ≤ 21, L.k6Base + j < vs.scratch_buf.length := fun j hj => by
    rw [hscr_L]; unfold KittenLayout.scrLen KittenLayout.k6Fixed
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (by decide : 21 < 32)) _)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 32 _) _) (Nat.le_add_right _ _))
  have hk : ∀ j ≤ 32, pK + BitVec.ofNat 64 (4 * j) =
      h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + j)) := fun j hj => by
    rw [hpK, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact cone_k_elem_ptr L hL h0.scratch_buf j hj
  let n_imp := vs.glue_used[35]'h35_bd
  have hn_eq : vs.glue_used[swpGuImported]?.getD 0#32 = n_imp := by
    unfold swpGuImported n_imp; rw [List.getElem?_eq_getElem h35_bd, Option.getD_some]
  have hte_eq : vs.scratch_buf[L.k6Base + 4]'(hscr_bd 4 (by decide)) =
      (kittenStateOfScratch L vs.scratch_buf).trl_end := by
    simpa [kittenStateOfScratch, KittenState.ofSlab, KittenState.ofSlabAt] using
      (cone_scr_get_hdr hL hscr_L (idx := 4) (by decide)).2
  have hte_le := cone_trl_end_le_nimp hcone; rw [hn_eq] at hte_le
  have hscr_lt61 : vs.scratch_buf.length < 2 ^ 61 :=
    hcone.scr_len.symm ▸ Nat.lt_trans hb.scratch_cap_lt (by decide)
  have hkb_lt61 : ∀ j ≤ 21, L.k6Base + j < 2 ^ 61 := fun j hj =>
    Nat.lt_trans (hscr_bd j hj) hscr_lt61
  rw [← hptrs.2.2.2.2.2.2.2.2.2.2.1]; unfold coneExitShrinkSlice; c0_hfast_nogrp_nobound
  refine wp_ld32_c .glue_used (by decide) rfl rfl hm h35_bd (by decide) ?_; c0_hfast_nogrp_nobound
  refine wp_ld32_c .scratch_buf (by decide) rfl (hk 4 (by decide)) hm (hscr_bd 4 (by decide))
    (hkb_lt61 4 (by decide)) ?_; fsteps_straight
  let scr0 := vs.scratch_buf.set (L.k6Base + 0) n_imp; let vs0_s := vs.set .scratch_buf scr0
  refine wp_st32_c (vs' := vs0_s) .scratch_buf (by decide) rfl rfl
    (fun _ hne => ArrVals.get_set_ne vs hne _) (hk 0 (by decide)) hm (hscr_bd 0 (by decide))
    (hkb_lt61 0 (by decide)) fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
  refine wp_join_group (ts := [i32]) (fun (ua, ()) mu =>
      ua = n_imp - (kittenStateOfScratch L vs.scratch_buf).trl_end ∧ mu = m1) ?_
    (fun _ hJua => by
      c0_hfast_nogrp_nobound
      · exact hJua (n_imp - vs.scratch_buf[L.k6Base + 4]'(hscr_bd 4 (by decide)), ()) m1
          ⟨congrArg (n_imp - ·) hte_eq, rfl⟩
      · exfalso
        have hgt : ¬ (vs.scratch_buf[L.k6Base + 4]'(hscr_bd 4 (by decide))).toNat ≤ n_imp.toNat :=
          by assumption
        rw [hte_eq] at hgt; exact hgt hte_le)
  rintro Jua ⟨ua, ⟨⟩⟩ mu ⟨hua, rfl⟩; rw [Blocks.get_here]
  let scr0e := scr0.set (L.k6Base + 5) (n_imp - (kittenStateOfScratch L vs.scratch_buf).trl_end)
  let vs0e := vs.set .scratch_buf scr0e
  have h5_bd1 : L.k6Base + 5 < scr0.length := by rw [List.length_set]; exact hscr_bd 5 (by decide)
  refine wp_st32_c (vs' := vs0e) .scratch_buf (by decide) rfl
    (by dsimp only [vs0e, scr0e, arrAtom, ArrVals.set, Arg.val]; rw [hua])
    (fun _ hne => arrVals_set_ne_eq hne) (hk 5 (by decide)) hm1 h5_bd1 (hkb_lt61 5 (by decide))
    fun m2 hm2 => ?_
  have hscr0e_len : scr0e.length = vs.scratch_buf.length := by simp [scr0e, scr0]
  refine wp_join0 (fun mf => ∃ scr_f, let vs' := vs.set .scratch_buf scr_f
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
      hgu.gu_other (fun v hv hnz => (hcone.rev v hv).elim (fun hz => absurd hz hnz)
        fun ⟨i, hi, hw, _⟩ => ⟨i, hi, hw⟩) hmf
  intro _ hJf; c0_hfast_nogrp_nobound
  · have hn0_bv : n_imp = 0#32 := ‹_›
    obtain ⟨hte0, hlen', hco', hhwm'⟩ := cone_exit_shrink_nv0 hb hmin hlen hgu hcone
      (hn_eq.trans hn0_bv)
    have hbd : ∀ j ≤ 10, L.k6Base + j < scr0e.length := fun j hj =>
      hscr0e_len ▸ hscr_bd j (Nat.le_trans hj (by decide))
    refine wp_st32_scr (hk 7 (by decide)) hm2 (hbd 7 (by decide)) (hkb_lt61 7 (by decide))
      fun _ hm7 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_scr (hk 8 (by decide)) hm7 (by rw [List.length_set]; exact hbd 8 (by decide))
      (hkb_lt61 8 (by decide)) fun _ hm8 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_scr (hk 9 (by decide)) hm8
      (by simp only [List.length_set]; exact hbd 9 (by decide))
      (hkb_lt61 9 (by decide)) fun _ hm9 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_scr (hk 10 (by decide)) hm9
      (by simp only [List.length_set]; exact hbd 10 (by decide)) (hkb_lt61 10 (by decide))
      fun mf hmf => ?_; c0_hfast_nogrp_nobound
    refine hJf mf ⟨_, hlen', hco', hhwm', ?_⟩
    dsimp only [L, scr0e, scr0, Arg.val] at hmf ⊢; rw [hn0_bv, hte0] at hmf; exact hmf
  · have hn_nz : n_imp ≠ 0#32 := ‹_›
    have hn_pos : 1 ≤ (vs.glue_used[swpGuImported]?.getD 0#32).toNat :=
      hn_eq.symm ▸ cn_bv32_ne0_pos hn_nz
    obtain ⟨hqn_lt, hlen', hco', hhwm'⟩ := cone_exit_shrink_nv_pos hb hmin hlen hgu hcone hn_pos
    let ks := kittenStateOfScratch L vs.scratch_buf; let E := kittenSubOf L ks.max_v.toNat
    have hE := kittenSubOf_valid hL ks.max_v.toNat; have hE_cap : E.cap = L := kittenSubOf_cap L _
    have hE_le : E.effV ≤ L.maxV := hE_cap ▸ hE.2.2.1
    have h21_bd : L.k6Base + 21 < scr0e.length := hscr0e_len ▸ hscr_bd 21 (by decide)
    have h21_eq : scr0e[L.k6Base + 21]'h21_bd = ks.max_v := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem h21_bd]; dsimp only [scr0e, scr0]
      rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 5 < 21) L.k6Base)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 0 < 21) L.k6Base)),
        List.getElem?_eq_getElem (hscr_bd 21 (by decide))]
      exact congrArg some (by simpa [ks, kittenStateOfScratch, KittenState.ofSlab,
        KittenState.ofSlabAt] using (cone_scr_get_hdr hL hscr_L (idx := 21) (by decide)).2)
    have hn_eff : n_imp.toNat ≤ E.effV := by
      have hmvA_le := (sweepConeMvAlloc_bounds (vs0 := vs0) hmin).2
      have hmv_ub := (kittenMaxVars_bounds hmin).2.1
      have hmvA_nat : (BitVec.ofNat 32 (sweepConeMvAlloc h0 vs0)).toNat =
          sweepConeMvAlloc h0 vs0 := by
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hmvA_le hmv_ub) (by decide))]
      have h2 := hcone.k_inv.clauses.nv_le; rw [hcone.k_nv, hmvA_nat] at h2
      exact Nat.le_trans (hn_eq ▸ hcone.nimp_le_mvA) h2
    have hqn_ptr := cone_qnext_elem_ptr hL hE_le h0.scratch_buf
      (kittenSubOf_effV hcone.k_inv.heff).symm (hn_eq ▸ hn_pos) hn_eff
    have hqn_bd : L.k6Base + E.oQNext + (n_imp.toNat - 1) < scr0e.length := by
      rw [hscr0e_len]; rwa [hn_eq] at hqn_lt
    have hbd : ∀ j ≤ 10, L.k6Base + j < scr0e.length := fun j hj =>
      hscr0e_len ▸ hscr_bd j (Nat.le_trans hj (by decide))
    refine wp_ld32_c .scratch_buf (by decide) rfl (hk 21 (by decide)) hm2 h21_bd
      (hkb_lt61 21 (by decide)) ?_
    dsimp only [vs0e, ArrVals.set]; rw [h21_eq]; c0_hfast_nogrp_nobound
    refine wp_st32_scr (hk 8 (by decide)) hm2 (hbd 8 (by decide)) (hkb_lt61 8 (by decide))
      fun m8 hm8 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st32_scr (hk 9 (by decide)) hm8 (by rw [List.length_set]; exact hbd 9 (by decide))
      (hkb_lt61 9 (by decide)) fun m9 hm9 => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_scr (hk 10 (by decide)) hm9
      (by simp only [List.length_set]; exact hbd 10 (by decide)) (hkb_lt61 10 (by decide))
      fun m10 hm10 => ?_
    c0_hfast_nogrp_nobound
    refine wp_st32_scr (by rw [hpK, hptrs.2.2.2.2.2.2.2.2.2.2.2]; exact hqn_ptr) hm10
      (by simp only [List.length_set]; exact hqn_bd)
      (Nat.lt_trans (hscr0e_len ▸ hqn_bd) hscr_lt61) fun mf hmf => ?_
    c0_hfast_nogrp_nobound
    refine hJf mf ⟨_, by simpa only [hn_eq] using hlen', by simpa only [hn_eq] using hco',
      by simpa only [hn_eq] using hhwm', ?_⟩
    dsimp only [L, E, ks, scr0e, scr0, Arg.val] at hmf ⊢; exact hmf
private abbrev ConeSweptPost (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 h : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (nv : Nat) (R : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  ∃ vs',
    ArrLensOk h0 sweepConeArrs vs' ∧ ConeRoEq vs0 vs' ∧
    arenaClauseRefs vs'.arena h0.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
    SweepDenseInvW F0 F_cur h vs' ∧ SweepConeOk F_cur h vs' nv ∧
    SweepHwmOk h vs'.glue_used vs'.scratch_buf ∧
    (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
      i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs0.glue_used[i]?) ∧
    (∀ v < h0.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
      ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) ∧
    (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m'
private theorem cone_swept_ok_congr {F_cur : List (List Nat)} {h : FullHdr} {vs vs' : ArrVals}
    {nv : Nat} (hco : SweepConeOk F_cur h vs nv)
    (hws : vs'.work_stk1 = vs.work_stk1) (hsc : vs'.scratch_buf = vs.scratch_buf) :
    SweepConeOk F_cur h vs' nv :=
  { hco with
    cone_lt := hws ▸ hco.cone_lt, cone_nodup := hws ▸ hco.cone_nodup,
    kimp_ok := (by rw [hws, hsc]; exact hco.kimp_ok), kext_lt := hsc ▸ hco.kext_lt,
    kext_nodup := hsc ▸ hco.kext_nodup, inv := hsc ▸ hco.inv,
    ks_nv_le_cv := hsc ▸ hco.ks_nv_le_cv }
private theorem cone_exit_swept_ovf_wp {Γ : Env}
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp : BitVec 64}
    {vs0 vs : ArrVals} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jdone : Tup Cont [[]]} (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs) (hco : SweepConeOk F_cur h vs nv)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (hgu_o : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
      i ≠ swpGuHwm → i ≠ swpGuImported → vs.glue_used[i]? = vs0.glue_used[i]?)
    (htmk_rev : ∀ v < h0.cur_vars.toNat, vs.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
      ∃ i < nv, (vs.work_stk1[i]?.getD 0#32).toNat = v)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hJdone : ∀ mb, ConeSweptPost F0 F_cur h0 h hp vs0 nv R mb → Jdone.1 () mb) :
    wp Γ Q X (coneExitSweptOvfSub hp h.arena Jdone) m := by
  have hac_lt := hb.dense.arena_cap_lt; have hal_le := hb.dense.arena_len_le
  unfold coneExitSweptOvfSub
  refine wp_join_group (ts := [i64]) (fun (_, ()) mb => ConeSweptPost F0 F_cur h0 h hp vs0 nv R mb)
    (fun _ ⟨_, ⟨⟩⟩ mb hmb => by rw [Blocks.get_here]; exact hJdone mb hmb) ?_
  intro Jbrk hJbrk
  refine wp_loop_inv (ts := [i64])
    (fun (cp, ()) mc =>
      (cp.toNat < h0.arena_len.toNat → cp.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat) ∧
      ∃ vs_c, ArrLensOk h0 sweepConeArrs vs_c ∧ ConeRoEq vs0 vs_c ∧
        arenaClauseRefs vs_c.arena h0.arena_len.toNat =
          arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
        SweepDenseInvW F0 F_cur h vs_c ∧ vs_c.work_stk1 = vs.work_stk1 ∧
        vs_c.tarjan_mark = vs.tarjan_mark ∧ vs_c.glue_used = vs.glue_used ∧
        vs_c.scratch_buf = vs.scratch_buf ∧ (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_c ⋆ R) mc)
    (fun (cp, ()) _ => h0.arena_len.toNat - cp.toNat)
    (fun _ hJcp => by
      c0_hfast_nogrp_nobound
      refine hJcp (0#64, ()) m
        ⟨fun hpos => ?_, vs, hlen, hro, hrefs, hdense, rfl, rfl, rfl, rfl, hm⟩
      have ha0 : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat vs.arena := by
        rw [← hh.cur_vars, ← hh.arena_len]; exact hdense.witness.arena
      exact hrefs ▸ arenaClauseRefs_zero_mem ha0 hpos) ?_
  rintro Jcp ⟨cp, ⟨⟩⟩ mc ⟨hcp_ref, vs_c, hl_c, hr_c, href_c, hd_c, hws_c, htm_c, hgu_c, hsc_c,
    hm_c⟩ ih
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_c (off := 48) (by decide) (FullHdr.slice_arena_len h) hm_c ?_
  c0_hfast_nogrp_nobound
  · have hcp_lt : cp.toNat < h0.arena_len.toNat := by rw [← hh.arena_len]; assumption
    have hcp_lt32 : cp.toNat < 2 ^ 32 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le hcp_lt hal_le) (Nat.lt_trans hac_lt (by decide))
    have hcp32 : (BitVec.setWidth 32 cp).toNat = cp.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hcp_lt32]
    have hcp_in : (BitVec.setWidth 32 cp).toNat ∈
        arenaClauseRefs vs0.arena h0.arena_len.toNat := hcp32 ▸ hcp_ref hcp_lt
    obtain ⟨hbd_c, hl', href', hd'⟩ := cone_update_swept_dense false hb hh hl_c hd_c href_c hcp_in
    simp only [Bool.false_eq_true, ite_false] at hl' href' hd'
    have hcp_bd : cp.toNat < vs_c.arena.length := by rwa [hcp32] at hbd_c
    have hcp_61 : cp.toNat < 2 ^ 61 := cn_lt61_db (Nat.lt_of_lt_of_le hcp_lt hal_le) hac_lt
    refine wp_ld32_c .arena (by decide) rfl (cone_addr_u64 h.arena cp rfl) hm_c hcp_bd
      hcp_61 ?_; c0_hfast_nogrp_nobound
    let ar' := vs_c.arena.set cp.toNat (arenaHdr vs_c.arena cp.toNat &&& ~~~0x04000000#32)
    let vs' := vs_c.set .arena ar'
    have har_eq : vs_c.arena.set cp.toNat (vs_c.arena[cp.toNat]'hcp_bd &&& ~~~0x04000000#32) =
        ar' := by
      dsimp only [ar', arenaHdr]; rw [List.getElem?_eq_getElem hcp_bd, Option.getD_some]
    refine wp_st32_c (vs' := vs') .arena (by decide) rfl
      (by dsimp only [vs', arrAtom, ArrVals.set, Arg.val]; rw [← har_eq]; rfl)
      (fun _ hne => ArrVals.get_set_ne vs_c hne _) (cone_addr_u64 h.arena cp rfl) hm_c hcp_bd
      hcp_61 fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
    have hro' : ConeRoEq vs0 vs' := coneRoEq_set hr_c .arena (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ ar'
    have har'_len : ar'.length = h.arena_cap.toNat := by
      rw [hh.arena_cap, List.length_set, cone_len_ar hl_c]
    have hm1_ar : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar' ⋆
        (ArrSet h (sweepConeArrs.filter (· ≠ .arena)) vs' ⋆ R)) m1 := by
      have h1 := hm1; rw [cone_carve1 .arena (by decide)] at h1
      dsimp only [arrAtom, vs', ArrVals.set] at h1; fperm h1
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hArenaNext
    refine ⟨h, ar', _, ⟨by rw [hh.arena_len, hh.arena_cap]; exact hal_le, har'_len,
       hh.arena_cap.symm ▸ Nat.lt_trans hac_lt (by decide)⟩, hm1_ar, ?_⟩
    have href'' : arenaClauseRefs ar' h0.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat := by
      simpa only [vs', arrset_simp, hcp32] using href'
    have ha' : ArenaClausesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat ar' := by
      rw [← hh.cur_vars, ← hh.arena_len]
      simpa only [vs', arrset_simp, hcp32] using hd'.witness.arena
    have hnext_le : arenaNextOff ar' h.arena_len.toNat (BitVec.setWidth 32 cp).toNat ≤
        h0.arena_len.toNat := by
      rw [hh.arena_len, hcp32]
      rcases arenaClauseRefs_next_mem ha' (href''.symm ▸ hcp_ref hcp_lt) with heq | hmem
      · exact Nat.le_of_eq heq
      · exact Nat.le_trans (Nat.le_add_right _ 3) (ha'.refs_wf _ hmem).1
    have hnext_le' : arenaNextOff ar' h0.arena_len.toNat cp.toNat ≤ h0.arena_len.toNat := by
      rwa [hh.arena_len, hcp32] at hnext_le
    have hnext_lt32 : arenaNextOff ar' h0.arena_len.toNat cp.toNat < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hnext_le' hal_le) (Nat.lt_trans hac_lt (by decide))
    have hnext_to : (BitVec.setWidth 64 (BitVec.ofNat 32
        (arenaNextOff ar' h.arena_len.toNat (BitVec.setWidth 32 cp).toNat))).toNat =
        arenaNextOff ar' h0.arena_len.toNat cp.toNat := by
      rw [Proofs.Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, hh.arena_len, hcp32,
        Nat.mod_eq_of_lt hnext_lt32]
    c0_hfast_nogrp_nobound
    · refine hJbrk (cp, ()) m1 ⟨vs', by simpa only [hcp32] using hl', hro',
        by simpa only [hcp32] using href', by simpa only [hcp32] using hd',
        cone_swept_ok_congr hco hws_c hsc_c,
        by unfold SweepHwmOk; dsimp only [vs', ArrVals.set]; rw [hgu_c, hsc_c]; exact hhwm,
        hgu_c ▸ hgu_o, by dsimp only [vs', ArrVals.set]; rw [htm_c, hws_c]; exact htmk_rev, hm1⟩
    · have hgt : ¬ arenaNextOff ar' h.arena_len.toNat (cp.toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 ≤
          cp.toNat := by assumption
      rw [hh.arena_len, Nat.mod_eq_of_lt hcp_lt32, Nat.mod_eq_of_lt hnext_lt32,
        Nat.mod_eq_of_lt (Nat.lt_trans hnext_lt32 (by decide))] at hgt
      have hcp_lt_next : cp.toNat < arenaNextOff ar' h0.arena_len.toNat cp.toNat :=
        Nat.lt_of_not_ge hgt
      refine ih (_, ()) m1 (by dsimp only; rw [hnext_to]; exact cn_sub_lt_sub hcp_lt_next hnext_le')
        ⟨fun hlt_n => ?_, vs', by simpa only [hcp32] using hl', hro',
          by simpa only [hcp32] using href', by simpa only [hcp32] using hd',
          hws_c, htm_c, hgu_c, hsc_c, hm1⟩
      rw [hnext_to] at hlt_n ⊢
      rcases arenaClauseRefs_next_mem ha' (href''.symm ▸ hcp_ref hcp_lt) with heq | hmem
      · exact absurd (heq ▸ hlt_n) (Nat.lt_irrefl _)
      · exact href'' ▸ hmem
  · exact hJbrk (cp, ()) mc ⟨vs_c, hl_c, hr_c, href_c, hd_c,
      cone_swept_ok_congr hco hws_c hsc_c, by unfold SweepHwmOk; rw [hgu_c, hsc_c]; exact hhwm,
      hgu_c ▸ hgu_o, by rw [htm_c, hws_c]; exact htmk_rev, hm_c⟩
set_option allowUnsafeReducibility true in
attribute [irreducible] coneExitSweptOvfSub
private theorem cone_exit_swept_fast_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp sw_n : BitVec 64}
    {aSwN : Val i64} {vs0 vs : ArrVals} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {Jdone : Tup Cont [[]]}
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h) (haSwN : aSwN = sw_n)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hsw : ConeSwRefsOk h0 vs0 vs sw_n) (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs) (hco : SweepConeOk F_cur h vs nv)
    (hhwm : SweepHwmOk h vs.glue_used vs.scratch_buf)
    (hgu_o : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
      i ≠ swpGuHwm → i ≠ swpGuImported → vs.glue_used[i]? = vs0.glue_used[i]?)
    (htmk_rev : ∀ v < h0.cur_vars.toNat, vs.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
      ∃ i < nv, (vs.work_stk1[i]?.getD 0#32).toNat = v)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs ⋆ R) m)
    (hJdone : ∀ ms, ConeSweptPost F0 F_cur h0 h hp vs0 nv R ms → Jdone.1 () ms) :
    wp Γ Q X (coneExitSweptFastSub h.shrink_stk h.arena aSwN Jdone) m := by
  have hmv_lt := hb.dense.max_vars_lt; unfold dimacsBound at hmv_lt; unfold coneExitSweptFastSub
  refine wp_loop_inv (ts := [i64]) (fun (si, ()) ms => si.toNat ≤ sw_n.toNat ∧
      ∃ vs_s, ArrLensOk h0 sweepConeArrs vs_s ∧ ConeRoEq vs0 vs_s ∧
        arenaClauseRefs vs_s.arena h0.arena_len.toNat =
          arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
        SweepDenseInvW F0 F_cur h vs_s ∧ vs_s.shrink_stk = vs.shrink_stk ∧
        vs_s.work_stk1 = vs.work_stk1 ∧ vs_s.tarjan_mark = vs.tarjan_mark ∧
        vs_s.glue_used = vs.glue_used ∧ vs_s.scratch_buf = vs.scratch_buf ∧
        (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs_s ⋆ R) ms)
    (fun (si, ()) _ => sw_n.toNat - si.toNat)
    (fun _ hJsi => by
      c0_hfast_nogrp_nobound
      exact hJsi (0#64, ()) m
        ⟨Nat.zero_le _, vs, hlen, hro, hrefs, hdense, rfl, rfl, rfl, rfl, rfl, hm⟩) ?_
  rintro Jsi ⟨si, ⟨⟩⟩ ms ⟨hsi_le, vs_s, hl_s, hr_s, href_s, hd_s, hsh_s, hws_s, htm_s, hgu_s,
    hsc_s, hm_s⟩ ih
  rw [Blocks.get_here]; c0_hfast_nogrp_nobound
  · have hsi_lt : si.toNat < sw_n.toNat := by rw [← haSwN]; assumption
    have hsi_mv : si.toNat < h0.max_vars.toNat := Nat.lt_of_lt_of_le hsi_lt hsw.le_max
    have hsi_bd : si.toNat < vs_s.shrink_stk.length := (cone_len_shrk hl_s).symm ▸ hsi_mv
    have hac_lt := hb.dense.arena_cap_lt
    refine wp_ld32_c .shrink_stk (by decide) rfl (cone_addr_u64 h.shrink_stk si rfl) hm_s hsi_bd
      (cn_lt61_db hsi_mv hb.dense.max_vars_lt) ?_; c0_hfast_nogrp_nobound
    let cr := vs_s.shrink_stk[si.toNat]'hsi_bd
    have hcr_in : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat := by
      have := hsw.mem_refs si.toNat hsi_lt
      rwa [← hsh_s, List.getElem?_eq_getElem hsi_bd, Option.getD_some] at this
    obtain ⟨hcr_bd, hl', href', hd'⟩ := cone_update_swept_dense false hb hh hl_s hd_s href_s hcr_in
    simp only [Bool.false_eq_true, ite_false] at hl' href' hd'
    have hsi1 : (si + 1#64).toNat = si.toNat + 1 := cn_bv64_add1_of_lt hsi_lt
    have hcr_61 : cr.toNat < 2 ^ 61 := cn_lt61_db (cone_len_ar hl_s ▸ hcr_bd) hac_lt
    refine wp_ld32_c .arena (by decide) rfl (cone_addr_u32 h.arena cr rfl) hm_s hcr_bd
      hcr_61 ?_; c0_hfast_nogrp_nobound
    let ar' := vs_s.arena.set cr.toNat (arenaHdr vs_s.arena cr.toNat &&& ~~~0x04000000#32)
    let vs' := vs_s.set .arena ar'
    have har_eq : vs_s.arena.set cr.toNat (vs_s.arena[cr.toNat]'hcr_bd &&& ~~~0x04000000#32) =
        ar' := by
      dsimp only [ar', arenaHdr]; rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
    refine wp_st32_c (vs' := vs') .arena (by decide) rfl
      (by dsimp only [vs', arrAtom, ArrVals.set, Arg.val]; rw [← har_eq]; rfl)
      (fun _ hne => ArrVals.get_set_ne vs_s hne _) (cone_addr_u32 h.arena cr rfl) hm_s hcr_bd
      hcr_61 fun m1 hm1 => ?_; c0_hfast_nogrp_nobound
    have hro' : ConeRoEq vs0 vs' := coneRoEq_set hr_s .arena (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ ar'
    exact ih (si + 1#64, ()) m1
      (by dsimp only; rw [hsi1]; exact cn_sub_lt_sub (Nat.lt_succ_self _) hsi_lt)
      ⟨hsi1 ▸ hsi_lt, vs', hl', hro', href', hd', hsh_s, hws_s, htm_s, hgu_s, hsc_s, hm1⟩
  · exact hJdone ms ⟨vs_s, hl_s, hr_s, href_s, hd_s,
      cone_swept_ok_congr hco hws_s hsc_s, by unfold SweepHwmOk; rw [hgu_s, hsc_s]; exact hhwm,
      hgu_s ▸ hgu_o, by rw [htm_s, hws_s]; exact htmk_rev, hm_s⟩
set_option allowUnsafeReducibility true in
attribute [irreducible] coneExitSweptFastSub
private theorem cone_exit_swept_wp {Γ : Env} (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 h : FullHdr} {hp sw_n : BitVec 64}
    {sw_ovf : Bool} {aSwN : Val i64} {aSwOvf : Val .bool} {nv_r nc_r : Val i32}
    {vs0 vs : ArrVals} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb : SweepHdrBounds h0) (hh : ConeHdrState h0 h)
    (haSwN : aSwN = sw_n) (_haSwOvf : aSwOvf = sw_ovf)
    (hlen : ArrLensOk h0 sweepConeArrs vs) (hro : ConeRoEq vs0 vs)
    (hsw : ConeSwRefsOk h0 vs0 vs sw_n) (hrefs : arenaClauseRefs vs.arena h0.arena_len.toNat =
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
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs' ⋆ R) m' → wp Γ Q X (coneExitRetSub nv_r nc_r) m') :
    wp Γ Q X (coneExitSweptSub hp h0.shrink_stk h0.arena aSwN aSwOvf nv_r nc_r) m := by
  have hptrs := hh.ptrs; rw [coneExitSweptSub_decomp, ← hptrs.2.2.2.2.2.1, ← hptrs.2.2.2.2.2.2.2.1]
  unfold coneExitSweptSlice
  refine wp_join0 (ConeSweptPost F0 F_cur h0 h hp vs0 nv R)
    (fun _ m' ⟨vs', hl', hr', ha', hd', hc', hw', hgo', ht', hm'⟩ =>
      hDone vs' m' hl' hr' ha' hd' hc' hw' hgo' ht' hm') ?_
  intro Jdone hJdone; c0_hfast_nogrp_nobound
  · exact cone_exit_swept_ovf_wp hArenaNext hb hh hlen hro hrefs hdense hco hhwm hgu_o htmk_rev
      hm hJdone
  · exact cone_exit_swept_fast_wp hb hh haSwN hlen hro hsw hrefs hdense hco hhwm hgu_o htmk_rev
      hm hJdone
private abbrev ConePostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (h0 : FullHdr)
    (hp : BitVec 64) (vs0 : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    let nv := (r &&& 0xFFFF#64).toNat; let nc := (r >>> 16).toNat
    SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.wlen = h0.wlen →
    h'.fuel = h0.fuel → h'.trail_end = h0.trail_end → h'.propagated = h0.propagated →
    h'.inconsistent = h0.inconsistent → h'.oom = h0.oom →
    SweepHdrBounds h' →
    (∀ a : ArrayFieldTag, a ∉ sweepConeArrs → vs' a = vs0 a) →
    vs'.values = vs0.values → vs'.watch_vec = vs0.watch_vec →
    vs'.watch_stk = vs0.watch_stk → vs'.repr = vs0.repr →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    SweepDenseInvW F0 F_cur h' vs' → ArrLensOk h' sweepConeArrs vs' →
    SweepConeOk F_cur h' vs' nv → r.toNat = nv + nc * 2 ^ 16 →
    (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
      i ≠ swpGuHwm → i ≠ swpGuImported → vs'.glue_used[i]? = vs0.glue_used[i]?) →
    SweepHwmOk h' vs'.glue_used vs'.scratch_buf →
    (∀ v < h0.cur_vars.toNat, vs'.tarjan_mark[v]?.getD 0#32 ≠ 0#32 →
      ∃ i < nv, (vs'.work_stk1[i]?.getD 0#32).toNat = v) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepConeArrs vs' ⋆ R) m' → Q (r, ()) m'
private theorem cone_jd_loop_wp {Γ : Env}
    (hAddImp : Γ.Has "kissat_sweep_add_imported_clause" sweepAddImportedSpec)
    (hFwdMark : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h0 : FullHdr} {hp pKimp pK : BitVec 64}
    {mvAlloc dlim mvC mcC : BitVec 32} {aSwMax : Val i64}
    {vs0 vs1 : ArrVals} {R : Mem 64 → Prop} {m_d : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb : SweepHdrBounds h0) (hmin : kittenMinScr ≤ h0.scratch_cap.toNat)
    (hlen0 : ArrLensOk h0 sweepConeArrs vs0)
    (hdw : DenseWatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk)
    (hpKimp : pKimp = h0.scratch_buf + BitVec.ofNat 64 (4 * 1280))
    (hpK : pK = (kittenLayoutOfCap h0.scratch_cap.toNat).kPtr h0.scratch_buf)
    (haSwMax : aSwMax = h0.max_vars)
    (hmvA : mvAlloc.toNat = sweepConeMvAlloc h0 vs0) (_hdlim_le : dlim.toNat ≤ 3)
    (hlen1 : ArrLensOk h0 sweepConeArrs vs1) (hro1 : ConeRoEq vs0 vs1)
    (hgu1 : ConeGuOk h0 vs0 vs1) (hsw1 : ConeSwRefsOk h0 vs0 vs1 0#64)
    (hcone1 : ConeInv F0 F_cur h0 vs0 h0 vs1 1 false)
    (hm1 : (Eq (h0.At hp) ⋆ ArrSet h0 sweepConeArrs vs1 ⋆ R) m_d)
    (hQ : ConePostQ F0 F_cur h0 hp vs0 R Q) :
    wp Γ Q X (coneJdLoopSub hp h0.glue_used dlim h0.work_stk1 h0.tarjan_mark h0.shrink_stk
      aSwMax h0.watch_vec h0.watch_stk h0.arena h0.values h0.tmp_lits h0.flags h0.repr
      mvC mcC mvAlloc pK pKimp) m_d := by
  rw [coneJdLoopSub_decomp]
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
    (fun st => dlim.toNat - st.2.2.2.2.2.1.toNat) JdInv
    (fun Jd hJd => hJd (0#64, false, 1#32, 0#32, 0#32, 0#32, false) m_d
      ⟨by decide, Nat.zero_le _, h0, vs1, hlen1, hro1, hgu1, hsw1, hcone1, hm1⟩) ?_
  rintro Jd ⟨swN, swOvf, nv, nc, qi, depth, lim⟩ md
    ⟨hqi_nv, hdep_le, h_d, vs_d, hlen, hro, hgu, hsw, hcone, hmd⟩ ih
  rw [Blocks.get_here]; dsimp only
  refine wp_join0 (fun mx => ∃ h_x vs_x, ArrLensOk h0 sweepConeArrs vs_x ∧ ConeRoEq vs0 vs_x ∧
      ConeGuOk h0 vs0 vs_x ∧ ConeSwRefsOk h0 vs0 vs_x swN ∧
      ConeInv F0 F_cur h0 vs0 h_x vs_x nv.toNat lim ∧
      (Eq (h_x.At hp) ⋆ ArrSet h_x sweepConeArrs vs_x ⋆ R) mx) ?_ fun _ hJex => by
    c0_hfast_nogrp_nobound
    · exact hJex md ⟨h_d, vs_d, hlen, hro, hgu, hsw, hcone, hmd⟩
    · have hdep_lt : depth.toNat < dlim.toNat := ‹_›
      have hdep1_le : (depth + 1#32).toNat ≤ dlim.toNat := cn_bv32_add1_le hdep_lt
      have hdep_dec : dlim.toNat - (depth + 1#32).toNat < dlim.toNat - depth.toNat :=
        cn_bv32_add1_dec hdep_lt
      exact cone_layer_loop_wp hAddImp hFwdMark hb hmin hlen0 hdw hpKimp hpK haSwMax hmvA
        hqi_nv hlen hro hgu hsw hcone hmd
        fun h' sN' sO' nv' nc' qi' lim' vs' m' hqi' hl' hr' hg' hs' hc' hm' =>
          ih (sN', sO', nv', nc', qi', depth + 1#32, lim') m' hdep_dec
            ⟨hqi', hdep1_le, h', vs', hl', hr', hg', hs', hc', hm'⟩
    all_goals exact hJex md ⟨h_d, vs_d, hlen, hro, hgu, hsw, hcone, hmd⟩
  rintro _ mx ⟨h_x, vs_x, hlenx, hrox, hgux, hswx, hconex, hmx⟩; rw [Blocks.get_here]
  have hhx := hconex.hhdr
  have hnv_16 : nv.toNat < 2 ^ 16 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hconex.nv_le_maxV (kittenMaxVars_bounds hmin).2.1) (by decide)
  exact cone_exit_gu4_wp hlenx hrox hgux hswx hconex hmx fun vs_g m_g hlg hrg hgg hsg hcg hmg =>
    cone_exit_shrink_wp hb hmin hpK hlg hrg hgg hsg hcg hmg
      fun vs_s m_s hls hrs hss hrefs hds hcos hhwms hgos htmks hms =>
        cone_exit_swept_wp hArenaNext hb hhx rfl rfl hls hrs hss hrefs hds hcos hhwms hgos htmks
          hms fun vs_f m_f hlf hrf hreff hdf hcof hhwmf hgof htmkf hmf => by
            unfold coneExitRetSub; c0_hfast_nogrp_nobound
            let r : BitVec 64 := BitVec.setWidth 64 nv ||| BitVec.setWidth 64 nc <<< (16 : Nat)
            have hr_nv : (r &&& 0xFFFF#64).toNat = nv.toNat := by
              apply Nat.eq_of_testBit_eq; intro i; dsimp only [r]
              rw [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_shiftLeft,
                Proofs.Common.bv32_setWidth64_toNat, Proofs.Common.bv32_setWidth64_toNat,
                Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
              change ((nv.toNat.testBit i || (decide (i < 64) && (decide (16 ≤ i) &&
                nc.toNat.testBit (i - 16)))) && (2 ^ 16 - 1).testBit i) = nv.toNat.testBit i
              by_cases hi : i < 16
              · rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi,
                  decide_eq_false (Nat.not_le.mpr hi), Bool.false_and, Bool.and_false,
                  Bool.or_false, Bool.and_true]
              · have hge := Nat.not_lt.mp hi
                rw [Nat.testBit_two_pow_sub_one, decide_eq_false hi, Bool.and_false,
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hnv_16
                    (Nat.pow_le_pow_right (by decide) hge))]
            have hr_eq : r.toNat = (r &&& 0xFFFF#64).toNat + (r >>> 16).toNat * 2 ^ 16 := by
              rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              change r.toNat = (r.toNat &&& (2 ^ 16 - 1)) + r.toNat / 2 ^ 16 * 2 ^ 16
              rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm, Nat.add_comm]
              exact (Nat.div_add_mod r.toNat (2 ^ 16)).symm
            have hl0 : h0.cur_level = 0#64 := by rw [← hhx.cur_level]; exact hdf.cur_level_zero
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
private theorem cone_pre_init_wp {Γ : Env} (hInit : Γ.Has "kitten_init" sweepKittenInitSpec)
    {h : FullHdr} {hp : BitVec 64} {mvAlloc : BitVec 32} {vs0 : ArrVals}
    {gu0 : List (BitVec 32)} {R : Mem 64 → Prop} {m_gu : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_after_init : Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlen0 : ArrLensOk h sweepConeArrs vs0) (hmvAlloc_nat : mvAlloc.toNat = sweepConeMvAlloc h vs0)
    (hgu0_len64 : gu0.length = 64)
    (hclean_gu0 : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu0[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs0.scratch_buf))
    (hm_gu : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs (vs0.set .glue_used gu0) ⋆ R) m_gu)
    (hCont : ∀ gu1 scr1 m1,
      KittenInitFullPost h (BitVec.ofNat 32 (sweepConeMvAlloc h vs0)) gu0 vs0.scratch_buf gu1 scr1 →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs
        ((vs0.set .glue_used gu1).set .scratch_buf scr1) ⋆ R) m1 → wp Γ Q X k_after_init m1) :
    wp Γ Q X (conePreInitSlice hp mvAlloc k_after_init) m_gu := by
  have hmv_bounds := kittenMaxVars_bounds hmin; have hscr_len0 := cone_len_scr hlen0
  have hmvAlloc_b := sweepConeMvAlloc_bounds (vs0 := vs0) hmin
  have hmvAlloc_eq : mvAlloc = BitVec.ofNat 32 (sweepConeMvAlloc h vs0) :=
    BitVec.eq_of_toNat_eq (by
      rw [hmvAlloc_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.le_trans hmvAlloc_b.2 hmv_bounds.2.1) (by decide))])
  have hcrv : ArrSet h sweepConeArrs (vs0.set .glue_used gu0) =
      (array (t := i32) h.glue_used gu0 ⋆ array (t := i32) h.scratch_buf vs0.scratch_buf ⋆
       ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf]))
         (vs0.set .glue_used gu0)) := by
    have hc := ArrSet.carve (h := h) (as := sweepConeArrs) (vs := vs0.set .glue_used gu0)
      [.glue_used, .scratch_buf] (by decide) sweepConeArrs_nodup (by decide)
    rw [hc]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  rw [hcrv] at hm_gu; unfold conePreInitSlice; c0_hfast_nogrp_nobound
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hInit
  refine ⟨h, gu0, vs0.scratch_buf, _, hgu0_len64, hscr_len0, hb.scratch_cap_lt, hmin,
    by rw [hmvAlloc_nat]; exact hmvAlloc_b.2, hclean_gu0, by fperm hm_gu, ?_⟩
  intro gu1 scr1 m1 hinit hm1; apply cone_init_post_beta
  have hm1_full : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs
      ((vs0.set .glue_used gu1).set .scratch_buf scr1) ⋆ R) m1 := by
    have hc := ArrSet.carve (h := h) (as := sweepConeArrs)
      (vs := (vs0.set .glue_used gu1).set .scratch_buf scr1)
      [.glue_used, .scratch_buf] (by decide) sweepConeArrs_nodup (by decide)
    have hrest : ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf]))
        ((vs0.set .glue_used gu1).set .scratch_buf scr1) =
        ArrSet h (sweepConeArrs.filter (· ∉ [.glue_used, .scratch_buf]))
          (vs0.set .glue_used gu0) := by arr_congr
    rw [hc, hrest]; simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm hm1
  exact hCont gu1 scr1 m1 (by simpa only [hmvAlloc_eq] using hinit) hm1_full
private theorem cone_after_init_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {root_v mv : BitVec 32} {vs0 : ArrVals} {gu0 gu1 scr1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k_jd : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hdense : SweepDenseInvW F0 F_cur h vs0) (hlen0 : ArrLensOk h sweepConeArrs vs0)
    (hroot : root_v.toNat < h.cur_vars.toNat)
    (htmk0 : SweepTmkZero h.cur_vars.toNat vs0.tarjan_mark)
    (hmv_def : mv = (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32)
    (hgu0_len64 : gu0.length = 64)
    (hgu0_oth : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → gu0[i]? = vs0.glue_used[i]?)
    (hinit' : KittenInitFullPost h (BitVec.ofNat 32 (sweepConeMvAlloc h vs0))
      gu0 vs0.scratch_buf gu1 scr1) (hm1 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs
      ((vs0.set .glue_used gu1).set .scratch_buf scr1) ⋆ R) m1)
    (hJd : ∀ (pK pKimp : BitVec 64) vs1 m_d, pKimp = h.scratch_buf + BitVec.ofNat 64 (4 * 1280) →
      pK = (kittenLayoutOfCap h.scratch_cap.toNat).kPtr h.scratch_buf →
      ArrLensOk h sweepConeArrs vs1 → ConeRoEq vs0 vs1 →
      ConeGuOk h vs0 vs1 → ConeSwRefsOk h vs0 vs1 0#64 → ConeInv F0 F_cur h vs0 h vs1 1 false →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs1 ⋆ R) m_d → wp Γ Q X (k_jd pK pKimp) m_d) :
    wp Γ Q X (coneAfterInitSlice hp root_v mv h.glue_used h.work_stk1 h.tarjan_mark k_jd) m1 := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hL := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hmv_bounds := kittenMaxVars_bounds hmin; have hmv_eq := sim_mv32_eq hmin
  have hkPtr := sim_kPtr_eq L hL h.scratch_buf
  have hws_len0 := cone_len_ws1 hlen0; have htm_len0 := cone_len_tmk hlen0
  obtain ⟨h25_lt, h1280_lt, hlen1, hro1, hgu1, hsw1, hcone1⟩ :=
    cone_init_ok hb hmin hdense hlen0 hroot htmk0 hgu0_len64 hgu0_oth hinit'
  let scr2 := (scr1.set (L.k6Base + 25) 0#32).set 1280 0xFFFFFFFF#32; let gu2 := gu1.set 35 0#32
  let vs1 : ArrVals := (((vs0.set .work_stk1 (vs0.work_stk1.set 0 root_v)).set .tarjan_mark
    (vs0.tarjan_mark.set root_v.toNat 1#32)).set .glue_used gu2).set .scratch_buf scr2
  subst hmv_def
  have hk_raw : h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + ((BitVec.ofNat 64
      (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 <<< (1 : Nat))) * 4 =
      L.kPtr h.scratch_buf := hmv_eq ▸ hkPtr
  have hk25_raw : (h.scratch_buf + BitVec.setWidth 64 ((1280 : BitVec 32) + ((BitVec.ofNat 64
      (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 <<< (1 : Nat))) * 4) +
      BitVec.ofNat 64 (4 * 25) = h.scratch_buf + BitVec.ofNat 64 (4 * (L.k6Base + 25)) := by
    rw [hk_raw]; exact cone_k_elem_ptr L hL h.scratch_buf 25 (by decide)
  have hrt_mv : root_v.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hroot hb.dense.cur_vars_le
  have h0_ws : 0 < vs0.work_stk1.length :=
    hws_len0.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) (cn_lt_2mv hrt_mv)
  have hrt_tm : root_v.toNat < vs0.tarjan_mark.length := htm_len0.symm ▸ cn_lt_2mv hrt_mv
  have h35_gu1 : 35 < gu1.length := by rw [hinit'.gu_len]; decide
  have h1280_scr : 1280 < (scr1.set (L.k6Base + 25) 0#32).length := by
    rw [List.length_set]; exact h1280_lt
  have hscr_lt61 : scr1.length < 2 ^ 61 :=
    hinit'.scr_len.symm ▸ Nat.lt_trans hb.scratch_cap_lt (by decide)
  have hmv_lt61 : h.max_vars.toNat < 2 ^ 61 := Nat.lt_trans hb.dense.max_vars_lt (by decide)
  let vs_a := (vs0.set .glue_used gu1).set .scratch_buf (scr1.set (L.k6Base + 25) 0#32)
  let vs_b := (vs0.set .glue_used gu2).set .scratch_buf (scr1.set (L.k6Base + 25) 0#32)
  let vs_c := ((vs0.set .work_stk1 (vs0.work_stk1.set 0 root_v)).set .glue_used gu2).set
    .scratch_buf (scr1.set (L.k6Base + 25) 0#32)
  let vs_d := ((vs0.set .work_stk1 (vs0.work_stk1.set 0 root_v)).set .glue_used gu2).set
    .scratch_buf scr2
  have hJdB : True ∧ _ := ⟨trivial, hJd⟩; clear hJd
  unfold coneAfterInitSlice; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_c (off := 920) (by decide) (FullHdr.slice_scratch_buf h) hm1 ?_
  c0_hfast_nogrp_nobound
  refine wp_st32_c (vs' := vs_a) .scratch_buf (by decide) rfl rfl
    (fun _ hne => arrVals_set_ne_eq hne) hk25_raw hm1 h25_lt (Nat.lt_trans h25_lt hscr_lt61)
    fun m2 hm2 => ?_; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_c (off := 920) (by decide) (FullHdr.slice_scratch_buf h) hm2 ?_
  c0_hfast_nogrp_nobound
  refine wp_st32_c (vs := vs_a) (vs' := vs_b) .glue_used (by decide) rfl rfl
    (fun _ hne => arrVals_set_ne_inner fun _ => arrVals_set_ne_eq hne)
    rfl hm2 h35_gu1 (by decide) fun m3 hm3 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_c (vs := vs_b) (vs' := vs_c) .work_stk1 (by decide) rfl rfl
    (fun _ hne => arrVals_set_ne_inner fun _ => arrVals_set_ne_inner fun _ =>
      ArrVals.get_set_ne vs0 hne _)
    rfl hm3 h0_ws (by decide) fun m4 hm4 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_c (vs := vs_c) (vs' := vs_d) .scratch_buf (by decide) rfl rfl
    (fun _ hne => arrVals_set_ne_eq hne) (BitVec.add_zero _) hm4 h1280_scr (by decide)
    fun m5 hm5 => ?_; c0_hfast_nogrp_nobound
  refine wp_st32_c (vs := vs_d) (vs' := vs1) .tarjan_mark (by decide) rfl rfl
    (fun _ hne => arrVals_set_ne_inner fun _ => arrVals_set_ne_inner fun _ =>
      ArrVals.get_set_ne _ hne _)
    (cone_addr_u32 h.tarjan_mark root_v rfl) hm5 hrt_tm (Nat.lt_trans hrt_mv hmv_lt61)
    fun m_d hmd_full => ?_
  have hvs1_flat : ArrSet h sweepConeArrs vs1 = ArrSet h sweepConeArrs
      { vs0 with work_stk1 := vs0.work_stk1.set 0 root_v,
                 tarjan_mark := vs0.tarjan_mark.set root_v.toNat 1#32,
                 glue_used := gu2, scratch_buf := scr2 } := by arr_congr
  rw [hvs1_flat] at hmd_full; exact hJdB.2 _ _ _ m_d rfl hk_raw hlen1 hro1 hgu1 hsw1 hcone1 hmd_full
private theorem cone_entry_wp {Γ : Env} (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    {h : FullHdr} {hp : BitVec 64} {vs0 : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    {k_mv : Val i32 → Val i64 → Val i32 → Val i32 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i32 → Val i32 →
      Expr Val Cont [i64]} (hb : SweepHdrBounds h) (hmin : kittenMinScr ≤ h.scratch_cap.toNat)
    (hlen0 : ArrLensOk h sweepConeArrs vs0)
    (hclean0 : KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (vs0.glue_used[33]?.getD 0#32)
      (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs0.scratch_buf))
    (hm0 : (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs vs0 ⋆ R) m)
    (hMv : ∀ (comp dlim mvC mcC : BitVec 32) (gu0 : List (BitVec 32)) (m_gu : Mem 64),
      comp.toNat = min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5 →
      dlim.toNat ≤ 3 → gu0.length = 64 →
      (∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → gu0[i]? = vs0.glue_used[i]?) →
      KittenHwmClean (kittenLayoutOfCap h.scratch_cap.toNat) (gu0[33]?.getD 0#32)
        (kittenStateOfScratch (kittenLayoutOfCap h.scratch_cap.toNat) vs0.scratch_buf) →
      (Eq (h.At hp) ⋆ ArrSet h sweepConeArrs (vs0.set .glue_used gu0) ⋆ R) m_gu →
      wp Γ Q X (k_mv ((BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32)
        h.glue_used ((256 : BitVec 32) <<< (comp.toNat % 32)) dlim h.work_stk1 h.tarjan_mark
        h.shrink_stk h.max_vars h.watch_vec h.watch_stk h.arena h.values h.tmp_lits h.flags
        h.repr mvC mcC) m_gu) : wp Γ Q X (coneEntrySlice hp k_mv) m := by
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  have hL := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt
  have hmv_bounds := kittenMaxVars_bounds hmin
  have hmv_nat : L.mv32.toNat = kittenMaxVars h.scratch_cap.toNat := kittenLayout_mv32_toNat hL
  have hmv_eq := sim_mv32_eq hmin; have hgu_len0 := cone_len_gu hlen0
  have hMvB : True ∧ _ := ⟨trivial, hMv⟩; clear hMv; unfold coneEntrySlice; c0_hfast_nogrp_nobound
  refine wp_ld_hdr64_c (off := 928) (by decide) (FullHdr.slice_scratch_cap h) hm0 ?_
  apply wp_call_of_spec; dsimp only [LeanQbe.T.vals, Arg.val]; apply hMaxV
  apply cone_kitten_max_vars_use
  have hmv_nz : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 ≠ 0#32 := by
    intro h0; have h1 := congrArg BitVec.toNat h0
    rw [hmv_eq, hmv_nat, show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
    exact Nat.not_lt.mpr (h1 ▸ hmv_bounds.1) (by decide)
  c0_hfast_nogrp_nobound
  · exfalso; exact hmv_nz (by assumption)
  · refine wp_ld_hdr64_c (off := 432) (by decide) (FullHdr.slice_glue_used h) hm0 ?_
    c0_hfast_nogrp_nobound; have h0_gu : 0 < vs0.glue_used.length := hgu_len0.symm ▸ (by decide)
    have h1_gu : 1 < vs0.glue_used.length := hgu_len0.symm ▸ (by decide)
    refine wp_ld32_c .glue_used (by decide) rfl rfl hm0 h0_gu (by decide) ?_; c0_hfast_nogrp_nobound
    refine wp_ld32_c .glue_used (by decide) rfl rfl hm0 h1_gu (by decide) ?_; c0_hfast_nogrp_nobound
    let k_init : BitVec 64 := BitVec.setWidth 64 (vs0.glue_used[0]'h0_gu) |||
      BitVec.setWidth 64 (vs0.glue_used[1]'h1_gu) <<< (BitVec.signExtend 64 32#32)
    let gu_a := vs0.glue_used.set 0 (BitVec.setWidth 32 (k_init + 1#64))
    let gu_b := gu_a.set 1 (BitVec.setWidth 32 ((k_init + 1#64) >>> BitVec.signExtend 64 32#32))
    let gu_c := gu_b.set 2 (BitVec.setWidth 32 k_init)
    let gu0 := gu_c.set 3 (BitVec.setWidth 32 (k_init >>> BitVec.signExtend 64 32#32))
    have hgu_a : gu_a.length = 64 := by simp [gu_a, hgu_len0]
    have hgu_b : gu_b.length = 64 := by simp [gu_b, hgu_a]
    have hgu_c : gu_c.length = 64 := by simp [gu_c, hgu_b]
    have hgu0_len64 : gu0.length = 64 := by simp [gu0, hgu_c]
    refine wp_st32_c (vs' := vs0.set .glue_used gu_a) .glue_used (by decide) rfl rfl
      (fun _ hne => ArrVals.get_set_ne vs0 hne _) rfl hm0 h0_gu (by decide) fun _ hma => ?_
    c0_hfast_nogrp_nobound
    refine wp_st32_c (vs' := vs0.set .glue_used gu_b) .glue_used (by decide) rfl rfl
      (fun _ hne => arrVals_set_ne_eq hne) rfl hma (hgu_a.symm ▸ (by decide)) (by decide)
      fun _ hmb => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_c (vs' := vs0.set .glue_used gu_c) .glue_used (by decide) rfl rfl
      (fun _ hne => arrVals_set_ne_eq hne) rfl hmb (hgu_b.symm ▸ (by decide)) (by decide)
      fun _ hmc => ?_; c0_hfast_nogrp_nobound
    refine wp_st32_c (vs' := vs0.set .glue_used gu0) .glue_used (by decide) rfl rfl
      (fun _ hne => arrVals_set_ne_eq hne) rfl hmc (hgu_c.symm ▸ (by decide)) (by decide)
      fun m_gu hm_gu_full => ?_; c0_hfast_nogrp_nobound
    have hgu0_oth : ∀ i < 64, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → gu0[i]? = vs0.glue_used[i]? := by
      intro i _ h0' h1' h2' h3'; dsimp only [gu0, gu_c, gu_b, gu_a]
      simp only [List.getElem?_set_ne (Ne.symm h3'), List.getElem?_set_ne (Ne.symm h2'),
        List.getElem?_set_ne (Ne.symm h1'), List.getElem?_set_ne (Ne.symm h0')]
    have hclean_gu0 : KittenHwmClean L (gu0[33]?.getD 0#32)
        (kittenStateOfScratch L vs0.scratch_buf) :=
      (hgu0_oth 33 (by decide) (by decide) (by decide) (by decide) (by decide)).symm ▸ hclean0
    have h32_bd : swpGuCompleted < gu0.length := by rw [hgu0_len64]; decide
    refine wp_ld32_c .glue_used (by decide) rfl rfl hm_gu_full h32_bd (by decide) ?_
    have hcomp_get : gu0[swpGuCompleted]'h32_bd = vs0.glue_used[swpGuCompleted]?.getD 0#32 := by
      rw [← Option.getD_some (a := gu0[swpGuCompleted]'h32_bd) (b := 0#32),
        ← List.getElem?_eq_getElem h32_bd,
        hgu0_oth swpGuCompleted (by decide) (by decide) (by decide) (by decide) (by decide)]
    refine wp_join_group (ts := [i32])
      (fun (c, ()) m1 =>
        c.toNat = min (vs0.glue_used[swpGuCompleted]?.getD 0#32).toNat 5 ∧ m1 = m_gu) ?_
      (fun _ hJc => by
        c0_hfast_nogrp_nobound
        · have hgt : 5 < (gu0[swpGuCompleted]'h32_bd).toNat := ‹_›; rw [hcomp_get] at hgt
          exact hJc (5#32, ()) m_gu ⟨(Nat.min_eq_right (Nat.le_of_lt hgt)).symm, rfl⟩
        · have hle : ¬ 5 < (gu0[swpGuCompleted]'h32_bd).toNat := ‹_›; rw [hcomp_get] at hle
          exact hJc (_, ()) m_gu
            ⟨by dsimp only [ArrVals.set]; rw [hcomp_get]
                exact (Nat.min_eq_left (Nat.not_lt.mp hle)).symm, rfl⟩)
    rintro _ ⟨comp, ⟨⟩⟩ m1 ⟨hcomp_eq, _⟩; subst m1; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i32]) (fun (dlim, ()) m2 => dlim.toNat ≤ 3 ∧ m2 = m_gu) ?_
      (fun _ hJd => by c0_hfast_nogrp_nobound <;> exact hJd (_, ()) m_gu ⟨by decide, rfl⟩)
    rintro _ ⟨dlim, ⟨⟩⟩ m2 ⟨hdlim_le, _⟩; subst m2; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    let hld := fun {off val k} h1 h2 hk =>
      wp_ld_hdr64_c (Γ := Γ) (Q := Q) (X := X) (off := off) (val := val) (k := k) h1 h2 hm_gu_full
        hk
    refine hld (off := 848) (by decide) (FullHdr.slice_work_stk1 h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 864) (by decide) (FullHdr.slice_tarjan_mark h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 416) (by decide) (FullHdr.slice_shrink_stk h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 768) (by decide) (FullHdr.slice_max_vars h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 104) (by decide) (FullHdr.slice_watch_vec h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 120) (by decide) (FullHdr.slice_watch_stk h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 112) (by decide) (FullHdr.slice_arena h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 64) (by decide) (FullHdr.slice_values h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 136) (by decide) (FullHdr.slice_tmp_lits h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 800) (by decide) (FullHdr.slice_flags h) ?_; c0_hfast_nogrp_nobound
    refine hld (off := 816) (by decide) (FullHdr.slice_repr h) ?_; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i32]) (fun (_, ()) m3 => m3 = m_gu) ?_
      (fun _ hJm => by c0_hfast_nogrp_nobound <;> exact hJm (_, ()) m_gu rfl)
    rintro _ ⟨mvC, ⟨⟩⟩ m3 hm3_eq; subst m3; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    refine wp_join_group (ts := [i32]) (fun (_, ()) m4 => m4 = m_gu) ?_
      (fun _ hJc2 => by c0_hfast_nogrp_nobound <;> exact hJc2 (_, ()) m_gu rfl)
    rintro _ ⟨mcC, ⟨⟩⟩ m4 hm4_eq; subst m4; rw [Blocks.get_here]; dsimp only
    exact hMvB.2 comp dlim mvC mcC gu0 m_gu hcomp_eq hdlim_le hgu0_len64 hgu0_oth hclean_gu0
      hm_gu_full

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
  have hL := kittenLayoutOfCap_valid hmin hb.scratch_cap_lt; unfold Func.wp; rw [cone_body_eq]
  have hdwatches : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs0.arena vs0.watch_vec vs0.watch_stk := by
    simpa only [ModeWatchesInv, hdense.dense_nz, ite_false] using hdense.witness.watches
  refine cone_entry_wp hMaxV hb hmin hlen0 hclean0 hm0
    fun comp dlim mvC mcC gu0 m_gu hcomp_eq hdlim_le hgu0_len64 hgu0_oth hclean_gu0 hm_gu =>
      cone_mvAlloc_wp hmin hL hcomp_eq (by rw [← sep_assoc]; exact hm_gu)
        fun mvAlloc hmvAlloc_nat => by
        rw [conePostMvSub_decomp]
        exact cone_pre_init_wp hInit hb hmin hlen0 hmvAlloc_nat hgu0_len64 hclean_gu0 hm_gu
          fun gu1 scr1 m1 hinit' hm1 => by
            rw [coneAfterInitSub_decomp]
            exact cone_after_init_wp hb hmin hdense hlen0 hroot htmk0 rfl hgu0_len64 hgu0_oth
              hinit' hm1 fun pK pKimp vs1 m_d hpKimp hpK hlen1 hro1 hgu1 hsw1 hcone1 hmd_full =>
                cone_jd_loop_wp (Q := Q) (X := X) (aSwMax := h.max_vars) (mvC := mvC) (mcC := mcC)
                  hAddImp hFwdMark hArenaNext hb hmin hlen0 hdwatches hpKimp hpK rfl hmvAlloc_nat
                  hdlim_le hlen1 hro1 hgu1 hsw1 hcone1 hmd_full hQ

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
