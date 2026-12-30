/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Spec.VKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceEvalWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceNewtonWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMarchHelpersWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 3 Bounded Certified SSI Curve Marcher WP Proofs (`15`–`17`, 100% Tier-1)
  (`BRep/Proofs/VKernelSsiTraceMarchWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) WP proofs for Fns `15`–`17`:
15. `vkst_dot3_pos_wp` (`brep_vkst_dot3_pos`)
16. `vkst_predict_step_wp` (`brep_vkst_predict_step`)
17. `vkst_march_ssi_segment_wp` (`brep_vkst_march_ssi_segment`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs


open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 5. O(1) Head Combinators for Flat SSI Marcher Stepping -/

/-! ## 6. Modular Sub-Expressions of `brep_vkst_march_ssi_segment` -/

private abbrev vkstMarchPostNewtonExpr {L : List Ty → Type}
    (pSa pSb pCfg pPts pInfo q xlo xhi ylo yhi zlo zhi sx0 sy0 sz0 stepLim closeLim step : Val i64)
    (jLoop : L [i64]) : Expr Val L [i64] :=
  .let_ (Op.mk (.add i64) (.var pInfo, .imm 784, ())) fun v1 => .let_ (Op.mk (.add i64) (.var
  pInfo, .imm 368, ())) fun v2 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 416, ())) fun v3
  => .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkst_newton_project_step"
  (.var pSa, .var pSb, .var v1.1, .var v2.1, .var v3.1, ()) fun v4 => .let_ (Op.mk (.cmp .eq
  i64 Ty.bool rfl) (.var v4.1, .imm 3, ())) fun v5 => .jnz (.var v5.1) (.let_ (Op.mk (.add
  i64) (.var step, .imm 1, ())) fun v6 => .store (t := i64) (.var v6.1) (.var pInfo) (.let_
  (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v7 => .store (t := i64) (.imm 3) (.var v7.1)
  (.ret (.imm 1, ())))) (.let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v4.1, .imm 1, ())) fun
  v8 => .jnz (.var v8.1) (.let_ (Op.mk (.add i64) (.var step, .imm 1, ())) fun v9 => .store (t
  := i64) (.var v9.1) (.var pInfo) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v10
  => .store (t := i64) (.imm 5) (.var v10.1) (.ret (.imm 1, ())))) (.let_ (Op.mk (.add i64)
  (.var pInfo, .imm 416, ())) fun v11 => .load i64 (.var v11.1) fun l12 => .let_ (Op.mk (.add
  i64) (.var pInfo, .imm 424, ())) fun v13 => .load i64 (.var v13.1) fun l14 => .let_ (Op.mk
  (.add i64) (.var pInfo, .imm 432, ())) fun v15 => .load i64 (.var v15.1) fun l16 => .group
  (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add i64) (.var step, .imm 1,
  ())) fun v19 => .store (t := i64) (.var v19.1) (.var pInfo) (.let_ (Op.mk (.add i64) (.var
  pInfo, .imm 8, ())) fun v20 => .store (t := i64) (.imm 2) (.var v20.1) (.ret (.imm 1, ()))))
  Blocks.nil) fun j21 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l12, .var xlo, ()))
  fun v22 => .jnz (.var v22.1) (.jump j21.1 ()) (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl)
  (.var l12, .var xhi, ())) fun v23 => .jnz (.var v23.1) (.jump j21.1 ()) (.let_ (Op.mk (.cmp
  .slt i64 Ty.bool rfl) (.var l14, .var ylo, ())) fun v24 => .jnz (.var v24.1) (.jump j21.1
  ()) (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var l14, .var yhi, ())) fun v25 => .jnz
  (.var v25.1) (.jump j21.1 ()) (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l16, .var zlo,
  ())) fun v26 => .jnz (.var v26.1) (.jump j21.1 ()) (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl)
  (.var l16, .var zhi, ())) fun v27 => .jnz (.var v27.1) (.jump j21.1 ()) (.let_ (Op.mk (.mul
  i64) (.var step, .imm 32, ())) fun v28 => .let_ (Op.mk (.add i64) (.var pPts, .var v28.1,
  ())) fun v29 => .load i64 (.var v29.1) fun l30 => .let_ (Op.mk (.sub i64) (.var l12, .var
  l30, ())) fun v31 => .let_ (Op.mk (.mul i64) (.var step, .imm 32, ())) fun v32 => .let_
  (Op.mk (.add i64) (.var pPts, .var v32.1, ())) fun v33 => .let_ (Op.mk (.add i64) (.var
  v33.1, .imm 8, ())) fun v34 => .load i64 (.var v34.1) fun l35 => .let_ (Op.mk (.sub i64)
  (.var l14, .var l35, ())) fun v36 => .let_ (Op.mk (.mul i64) (.var step, .imm 32, ())) fun
  v37 => .let_ (Op.mk (.add i64) (.var pPts, .var v37.1, ())) fun v38 => .let_ (Op.mk (.add
  i64) (.var v38.1, .imm 16, ())) fun v39 => .load i64 (.var v39.1) fun l40 => .let_ (Op.mk
  (.sub i64) (.var l16, .var l40, ())) fun v41 => .let_ (Op.mk (.mul i64) (.var v31.1, .var
  v31.1, ())) fun v42 => .let_ (Op.mk (.mul i64) (.var v36.1, .var v36.1, ())) fun v43 =>
  .let_ (Op.mk (.add i64) (.var v42.1, .var v43.1, ())) fun v44 => .let_ (Op.mk (.mul i64)
  (.var v41.1, .var v41.1, ())) fun v45 => .let_ (Op.mk (.add i64) (.var v44.1, .var v45.1,
  ())) fun v46 => .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add i64)
  (.var step, .imm 1, ())) fun v49 => .store (t := i64) (.var v49.1) (.var pInfo) (.let_
  (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v50 => .store (t := i64) (.imm 5) (.var
  v50.1) (.ret (.imm 1, ())))) Blocks.nil) fun j51 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl)
  (.var v46.1, .imm 0, ())) fun v52 => .jnz (.var v52.1) (.jump j51.1 ()) (.let_ (Op.mk (.cmp
  .ugt i64 Ty.bool rfl) (.var v46.1, .var stepLim, ())) fun v53 => .jnz (.var v53.1) (.jump
  j51.1 ()) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 64, ())) fun v54 => .let_ (Op.mk (.add
  i64) (.var pCfg, .imm 32, ())) fun v55 => .load i64 (.var v55.1) fun l56 => .call (as :=
  [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkst_dot3_pos" (.var v54.1, .var l56, .var
  v31.1, .var v36.1, .var v41.1, ()) fun v57 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var
  v57.1, .imm 0, ())) fun v58 => .jnz (.var v58.1) (.jump j51.1 ()) (.let_ (Op.mk (.add i64)
  (.var step, .imm 1, ())) fun v59 => .let_ (Op.mk (.add i64) (.var pCfg, .imm 168, ())) fun
  v60 => .load i64 (.var v60.1) fun l61 => .let_ (Op.mk (.cmp .uge i64 Ty.bool rfl) (.var
  v59.1, .var l61, ())) fun v62 => .jnz (.var v62.1) (.let_ (Op.mk (.add i64) (.var step, .imm
  1, ())) fun v63 => .store (t := i64) (.var v63.1) (.var pInfo) (.let_ (Op.mk (.add i64)
  (.var pInfo, .imm 8, ())) fun v64 => .store (t := i64) (.imm 0) (.var v64.1) (.ret (.imm 5,
  ())))) (.let_ (Op.mk (.add i64) (.var step, .imm 1, ())) fun v65 => .let_ (Op.mk (.mul i64)
  (.var v65.1, .imm 32, ())) fun v66 => .let_ (Op.mk (.add i64) (.var pPts, .var v66.1, ()))
  fun v67 => .store (t := i64) (.var l12) (.var v67.1) (.let_ (Op.mk (.add i64) (.var step,
  .imm 1, ())) fun v68 => .let_ (Op.mk (.mul i64) (.var v68.1, .imm 32, ())) fun v69 => .let_
  (Op.mk (.add i64) (.var pPts, .var v69.1, ())) fun v70 => .let_ (Op.mk (.add i64) (.var
  v70.1, .imm 8, ())) fun v71 => .store (t := i64) (.var l14) (.var v71.1) (.let_ (Op.mk (.add
  i64) (.var step, .imm 1, ())) fun v72 => .let_ (Op.mk (.mul i64) (.var v72.1, .imm 32, ()))
  fun v73 => .let_ (Op.mk (.add i64) (.var pPts, .var v73.1, ())) fun v74 => .let_ (Op.mk
  (.add i64) (.var v74.1, .imm 16, ())) fun v75 => .store (t := i64) (.var l16) (.var v75.1)
  (.let_ (Op.mk (.add i64) (.var step, .imm 1, ())) fun v76 => .let_ (Op.mk (.mul i64) (.var
  v76.1, .imm 32, ())) fun v77 => .let_ (Op.mk (.add i64) (.var pPts, .var v77.1, ())) fun v78
  => .let_ (Op.mk (.add i64) (.var v78.1, .imm 24, ())) fun v79 => .store (t := i64) (.var q)
  (.var v79.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 112, ())) fun v80 => .load i64 (.var
  v80.1) fun l81 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 120, ())) fun v82 => .load i64
  (.var v82.1) fun l83 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 128, ())) fun v84 => .load
  i64 (.var v84.1) fun l85 => .group (sig := [[i64, i64, i64]]) (fun _ => Blocks.cons (fun v87
  => .let_ (Op.mk (.add i64) (.var pInfo, .imm 16, ())) fun v88 => .store (t := i64) (.var
  v87.1) (.var v88.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 24, ())) fun v89 => .store (t
  := i64) (.var v87.2.1) (.var v89.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 32, ())) fun
  v90 => .store (t := i64) (.var v87.2.2.1) (.var v90.1) (.let_ (Op.mk (.add i64) (.var step,
  .imm 1, ())) fun v91 => .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump jLoop
  (.var v91.1, ())) Blocks.nil) fun j94 => .let_ (Op.mk (.cmp .uge i64 Ty.bool rfl) (.var
  v91.1, .imm 3, ())) fun v95 => .jnz (.var v95.1) (.let_ (Op.mk (.sub i64) (.var l12, .var
  sx0, ())) fun v96 => .let_ (Op.mk (.sub i64) (.var l14, .var sy0, ())) fun v97 => .let_
  (Op.mk (.sub i64) (.var l16, .var sz0, ())) fun v98 => .let_ (Op.mk (.mul i64) (.var v96.1,
  .var v96.1, ())) fun v99 => .let_ (Op.mk (.mul i64) (.var v97.1, .var v97.1, ())) fun v100
  => .let_ (Op.mk (.add i64) (.var v99.1, .var v100.1, ())) fun v101 => .let_ (Op.mk (.mul
  i64) (.var v98.1, .var v98.1, ())) fun v102 => .let_ (Op.mk (.add i64) (.var v101.1, .var
  v102.1, ())) fun v103 => .let_ (Op.mk (.cmp .ule i64 Ty.bool rfl) (.var v103.1, .var
  closeLim, ())) fun v104 => .jnz (.var v104.1) (.let_ (Op.mk (.add i64) (.var v91.1, .imm 1,
  ())) fun v105 => .store (t := i64) (.var v105.1) (.var pInfo) (.let_ (Op.mk (.add i64) (.var
  pInfo, .imm 8, ())) fun v106 => .store (t := i64) (.imm 1) (.var v106.1) (.let_ (Op.mk (.add
  i64) (.var pInfo, .imm 40, ())) fun v107 => .store (t := i64) (.imm 1) (.var v107.1) (.ret
  (.imm 1, ()))))) (.jump j94.1 ())) (.jump j94.1 ()))))) Blocks.nil) fun j108 => .let_ (Op.mk
  (.add i64) (.var pCfg, .imm 32, ())) fun v109 => .load i64 (.var v109.1) fun l110 => .let_
  (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l110, .imm 0, ())) fun v111 => .jnz (.var v111.1)
  (.let_ (Op.mk (.sub i64) (.imm 0, .var l81, ())) fun v112 => .let_ (Op.mk (.sub i64) (.imm
  0, .var l83, ())) fun v113 => .let_ (Op.mk (.sub i64) (.imm 0, .var l85, ())) fun v114 =>
  .jump j108.1 (.var v112.1, .var v113.1, .var v114.1, ())) (.jump j108.1 (.var l81, .var l83,
  .var l85, ()))))))))))))))))))

private abbrev vkstMarchLoopExpr {L : List Ty → Type}
    (pSa pSb pCfg pPts pInfo q xlo xhi ylo yhi zlo zhi sx0 sy0 sz0 stepLim closeLim : Val i64) :
    Expr Val L [i64] :=
  .group (sig := [[i64]]) (fun j1 => Blocks.cons (fun v2 => .let_ (Op.mk (.add i64) (.var
  pCfg, .imm 104, ())) fun v3 => .load i64 (.var v3.1) fun l4 => .let_ (Op.mk (.cmp .ult i64
  Ty.bool rfl) (.var v2.1, .var l4, ())) fun v5 => .jnz (.var v5.1) (.let_ (Op.mk (.mul i64)
  (.var v2.1, .imm 32, ())) fun v6 => .let_ (Op.mk (.add i64) (.var pPts, .var v6.1, ())) fun
  v7 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 64, ())) fun v8 => .call (as := [i64, i64,
  i64, i64]) (bs := [i64]) "brep_vkst_ssi_tangent_q" (.var pSa, .var pSb, .var v7.1, .var
  v8.1, ()) fun v9 => .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add
  i64) (.var v2.1, .imm 1, ())) fun v12 => .store (t := i64) (.var v12.1) (.var pInfo) (.let_
  (Op.mk (.add i64) (.var pInfo, .imm 8, ())) fun v13 => .store (t := i64) (.imm 3) (.var
  v13.1) (.ret (.imm 1, ())))) Blocks.nil) fun j14 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl)
  (.var v9.1, .imm 1, ())) fun v15 => .jnz (.var v15.1) (.jump j14.1 ()) (.let_ (Op.mk (.add
  i64) (.var pInfo, .imm 152, ())) fun v16 => .load i64 (.var v16.1) fun l17 => .let_ (Op.mk
  (.cmp .eq i64 Ty.bool rfl) (.var l17, .imm 2, ())) fun v18 => .jnz (.var v18.1) (.jump j14.1
  ()) (.let_ (Op.mk (.mul i64) (.var v2.1, .imm 32, ())) fun v19 => .let_ (Op.mk (.add i64)
  (.var pPts, .var v19.1, ())) fun v20 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 64, ()))
  fun v21 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 784, ())) fun v22 => .call (as := [i64,
  i64, i64, i64]) (bs := [i64]) "brep_vkst_predict_step" (.var v20.1, .var v21.1, .var pCfg,
  .var v22.1, ()) fun v23 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v23.1, .imm 1, ()))
  fun v24 => .jnz (.var v24.1) (.let_ (Op.mk (.add i64) (.var v2.1, .imm 1, ())) fun v25 =>
  .store (t := i64) (.var v25.1) (.var pInfo) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 8,
  ())) fun v26 => .store (t := i64) (.imm 3) (.var v26.1) (.ret (.imm 1, ())))) (.let_ (Op.mk
  (.add i64) (.var pInfo, .imm 784, ())) fun v27 => .load i64 (.var v27.1) fun l28 => .let_
  (Op.mk (.add i64) (.var pInfo, .imm 792, ())) fun v29 => .load i64 (.var v29.1) fun l30 =>
  .let_ (Op.mk (.add i64) (.var pInfo, .imm 800, ())) fun v31 => .load i64 (.var v31.1) fun
  l32 => .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.add i64) (.var
  v2.1, .imm 1, ())) fun v35 => .store (t := i64) (.var v35.1) (.var pInfo) (.let_ (Op.mk
  (.add i64) (.var pInfo, .imm 8, ())) fun v36 => .store (t := i64) (.imm 2) (.var v36.1)
  (.ret (.imm 1, ())))) Blocks.nil) fun j37 => .let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var
  l28, .var xlo, ())) fun v38 => .jnz (.var v38.1) (.jump j37.1 ()) (.let_ (Op.mk (.cmp .sgt
  i64 Ty.bool rfl) (.var l28, .var xhi, ())) fun v39 => .jnz (.var v39.1) (.jump j37.1 ())
  (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl) (.var l30, .var ylo, ())) fun v40 => .jnz (.var
  v40.1) (.jump j37.1 ()) (.let_ (Op.mk (.cmp .sgt i64 Ty.bool rfl) (.var l30, .var yhi, ()))
  fun v41 => .jnz (.var v41.1) (.jump j37.1 ()) (.let_ (Op.mk (.cmp .slt i64 Ty.bool rfl)
  (.var l32, .var zlo, ())) fun v42 => .jnz (.var v42.1) (.jump j37.1 ()) (.let_ (Op.mk (.cmp
  .sgt i64 Ty.bool rfl) (.var l32, .var zhi, ())) fun v43 => .jnz (.var v43.1) (.jump j37.1
  ()) (vkstMarchPostNewtonExpr pSa pSb pCfg pPts pInfo q xlo xhi ylo yhi zlo zhi sx0 sy0 sz0
  stepLim closeLim v2.1 j1.1)))))))))) (.let_ (Op.mk (.add i64) (.var v2.1, .imm 1, ())) fun
  v44 => .store (t := i64) (.var v44.1) (.var pInfo) (.let_ (Op.mk (.add i64) (.var pInfo,
  .imm 8, ())) fun v45 => .store (t := i64) (.imm 4) (.var v45.1) (.ret (.imm 1, ())))))
  Blocks.nil) fun j46 => .jump j46.1 (.imm 0, ())

private abbrev vkstMarchStartInitExpr {L : List Ty → Type}
    (pSa pSb pCfg pPts pInfo q xlo xhi ylo yhi zlo zhi sx0 sy0 sz0 : Val i64) :
    Expr Val L [i64] :=
  .let_ (Op.mk (.add i64) (.var pInfo, .imm 512, ())) fun v30 => .call
  (as := [i64, i64, i64]) (bs := [i64]) "brep_vkst_eval_surf_grad_q" (.var pSa, .var pCfg,
  .var v30.1, ()) fun v31 => .let_ (Op.mk (.cmp .ne i64 Ty.bool rfl) (.var v31.1, .imm 1, ()))
  fun v32 => .jnz (.var v32.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pInfo, .imm
  608, ())) fun v33 => .call (as := [i64, i64, i64]) (bs := [i64])
  "brep_vkst_eval_surf_grad_q" (.var pSb, .var pCfg, .var v33.1, ()) fun v34 => .let_ (Op.mk
  (.cmp .ne i64 Ty.bool rfl) (.var v34.1, .imm 1, ())) fun v35 => .jnz (.var v35.1) (.ret
  (.imm 6, ())) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 512, ())) fun v36 => .let_ (Op.mk
  (.add i64) (.var pInfo, .imm 584, ())) fun v37 => .load i64 (.var v37.1) fun l38 => .let_
  (Op.mk (.add i64) (.var pCfg, .imm 128, ())) fun v39 => .load i64 (.var v39.1) fun l40 =>
  .let_ (Op.mk (.add i64) (.var pCfg, .imm 136, ())) fun v41 => .load i64 (.var v41.1) fun l42
  => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkst_i128_abs_le_tol" (.var v36.1,
  .var l38, .var l40, .var l42, ()) fun v43 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var
  v43.1, .imm 0, ())) fun v44 => .jnz (.var v44.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.add
  i64) (.var pInfo, .imm 608, ())) fun v45 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 680,
  ())) fun v46 => .load i64 (.var v46.1) fun l47 => .let_ (Op.mk (.add i64) (.var pCfg, .imm
  144, ())) fun v48 => .load i64 (.var v48.1) fun l49 => .let_ (Op.mk (.add i64) (.var pCfg,
  .imm 152, ())) fun v50 => .load i64 (.var v50.1) fun l51 => .call (as := [i64, i64, i64,
  i64]) (bs := [i64]) "brep_vkst_i128_abs_le_tol" (.var v45.1, .var l47, .var l49, .var l51,
  ()) fun v52 => .let_ (Op.mk (.cmp .eq i64 Ty.bool rfl) (.var v52.1, .imm 0, ())) fun v53 =>
  .jnz (.var v53.1) (.ret (.imm 6, ())) (.let_ (Op.mk (.mul i64) (.imm 0, .imm 32, ())) fun
  v54 => .let_ (Op.mk (.add i64) (.var pPts, .var v54.1, ())) fun v55 => .store (t := i64)
  (.var sx0) (.var v55.1) (.let_ (Op.mk (.mul i64) (.imm 0, .imm 32, ())) fun v56 => .let_
  (Op.mk (.add i64) (.var pPts, .var v56.1, ())) fun v57 => .let_ (Op.mk (.add i64) (.var
  v57.1, .imm 8, ())) fun v58 => .store (t := i64) (.var sy0) (.var v58.1) (.let_ (Op.mk (.mul
  i64) (.imm 0, .imm 32, ())) fun v59 => .let_ (Op.mk (.add i64) (.var pPts, .var v59.1, ()))
  fun v60 => .let_ (Op.mk (.add i64) (.var v60.1, .imm 16, ())) fun v61 => .store (t := i64)
  (.var sz0) (.var v61.1) (.let_ (Op.mk (.mul i64) (.imm 0, .imm 32, ())) fun v62 => .let_
  (Op.mk (.add i64) (.var pPts, .var v62.1, ())) fun v63 => .let_ (Op.mk (.add i64) (.var
  v63.1, .imm 24, ())) fun v64 => .store (t := i64) (.var q) (.var v64.1) (.let_ (Op.mk (.add
  i64) (.var pInfo, .imm 368, ())) fun v65 => .store (t := i64) (.var q) (.var v65.1) (.let_
  (Op.mk (.add i64) (.var pCfg, .imm 128, ())) fun v66 => .load i64 (.var v66.1) fun l67 =>
  .let_ (Op.mk (.add i64) (.var pInfo, .imm 376, ())) fun v68 => .store (t := i64) (.var l67)
  (.var v68.1) (.let_ (Op.mk (.add i64) (.var pCfg, .imm 136, ())) fun v69 => .load i64 (.var
  v69.1) fun l70 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 384, ())) fun v71 => .store (t
  := i64) (.var l70) (.var v71.1) (.let_ (Op.mk (.add i64) (.var pCfg, .imm 144, ())) fun v72
  => .load i64 (.var v72.1) fun l73 => .let_ (Op.mk (.add i64) (.var pInfo, .imm 392, ())) fun
  v74 => .store (t := i64) (.var l73) (.var v74.1) (.let_ (Op.mk (.add i64) (.var pCfg, .imm
  152, ())) fun v75 => .load i64 (.var v75.1) fun l76 => .let_ (Op.mk (.add i64) (.var pInfo,
  .imm 400, ())) fun v77 => .store (t := i64) (.var l76) (.var v77.1) (.let_ (Op.mk (.add i64)
  (.var pCfg, .imm 160, ())) fun v78 => .load i64 (.var v78.1) fun l79 => .let_ (Op.mk (.add
  i64) (.var pInfo, .imm 408, ())) fun v80 => .store (t := i64) (.var l79) (.var v80.1) (.let_
  (Op.mk (.add i64) (.var pInfo, .imm 16, ())) fun v81 => .store (t := i64) (.imm 0) (.var
  v81.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 24, ())) fun v82 => .store (t := i64)
  (.imm 0) (.var v82.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 32, ())) fun v83 => .store
  (t := i64) (.imm 0) (.var v83.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 40, ())) fun v84
  => .store (t := i64) (.imm 0) (.var v84.1) (.let_ (Op.mk (.add i64) (.var pInfo, .imm 48,
  ())) fun v85 => .store (t := i64) (.imm 0) (.var v85.1) (.let_ (Op.mk (.add i64) (.var
  pInfo, .imm 56, ())) fun v86 => .store (t := i64) (.imm 0) (.var v86.1) (.let_ (Op.mk (.mul
  i64) (.var q, .var q, ())) fun v87 => .let_ (Op.mk (.add i64) (.var pCfg, .imm 112, ())) fun
  v88 => .load i64 (.var v88.1) fun l89 => .let_ (Op.mk (.mul i64) (.var l89, .var v87.1, ()))
  fun v90 => .let_ (Op.mk (.add i64) (.var pCfg, .imm 120, ())) fun v91 => .load i64 (.var
  v91.1) fun l92 => .let_ (Op.mk (.mul i64) (.var l92, .var v87.1, ())) fun v93 =>
  (vkstMarchLoopExpr pSa pSb pCfg pPts pInfo q xlo xhi ylo yhi zlo zhi sx0 sy0 sz0
  v90.1 v93.1)))))))))))))))))))))

private theorem vkst_march_stq_back {pPts pInfo : BitVec 64} {cfg : VkstMarchCfgModel}
    {acc : List VkstRatPt3Model} {nout : VkstNewtonOutModel} {ltx lty ltz : Int}
    {mR mPt4 : Mem 64}
    (hStQ : (VkstRatPt3ArrayAt pPts (acc ++ [nout.pOut]) ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * (acc ++ [nout.pOut]).length))
        (cfg.outCap - (acc ++ [nout.pOut]).length) ⋆
      (VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆ cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR)) mPt4) :
    (VkstRatPt3ArrayAt pPts (acc ++ [nout.pOut]) ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * (acc ++ [nout.pOut]).length))
        (cfg.outCap - (acc ++ [nout.pOut]).length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      VkstWord64Slots (pInfo + 16#64) 1 ⋆ VkstWord64Slots (pInfo + 24#64) 1 ⋆
      VkstWord64Slots (pInfo + 32#64) 1 ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
      cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) mPt4 := by
  have c1 := vkst_word64Slots_of_cell64 (fperm% hStQ : (cell64 (pInfo + 16#64) _ ⋆ _) mPt4)
  have c2 := vkst_word64Slots_of_cell64 (fperm% c1 : (cell64 (pInfo + 24#64) _ ⋆ _) mPt4)
  have c3 := vkst_word64Slots_of_cell64 (fperm% c2 : (cell64 (pInfo + 32#64) _ ⋆ _) mPt4); fperm c3

private theorem vkst_march_coord_fail {v : Int} (hv : vkstInI64 v)
    (hGt : (32768 : BitVec 64).toNat < (BitVec.ofInt 64 v + (16384 : BitVec 64)).toNat) :
    ¬ vkstInCoord v := fun hOk => by
  rw [BitVec.toNat_add, show (32768 : BitVec 64).toNat = 32768 from rfl,
    show (16384 : BitVec 64).toNat = 16384 from rfl] at hGt
  have := (vkst_bv64_shift_le_iff hv (B := 16384) (by omega)).mpr hOk; omega

private theorem vkst_march_coord_ok {v : Int} (hv : vkstInI64 v)
    (hLe : ¬ (32768 : BitVec 64).toNat < (BitVec.ofInt 64 v + (16384 : BitVec 64)).toNat) :
    vkstInCoord v := by
  rw [BitVec.toNat_add, show (32768 : BitVec 64).toNat = 32768 from rfl,
    show (16384 : BitVec 64).toNat = 16384 from rfl] at hLe
  exact (vkst_bv64_shift_le_iff hv (B := 16384) (by omega)).mp (Nat.le_of_not_lt hLe)

/-! ## 7. Modular WP Proofs for `brep_vkst_march_ssi_segment` (4 Focused Helpers) -/

private theorem vkst_march_post_newton_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel} {pred : VkstRatPt3Model}
    {tout : VkstTangentOutModel} {acc : List VkstRatPt3Model} {ltx lty ltz : Int}
    {pSa pSb pCfg pPts pInfo step : BitVec 64} {jLoop : Cont [i64]}
    {R : Mem 64 → Prop} {mR : Mem 64}
    (hNewt : Γ.Has "brep_vkst_newton_project_step" vkstNewtonProjectStepSpec)
    (hDot : Γ.Has "brep_vkst_dot3_pos" vkstDot3PosSpec)
    (hSaNe : pSa ≠ 0#64) (hSbNe : pSb ≠ 0#64) (_hPtsNe : pPts ≠ 0#64)
    (hInfoNw : pInfo.toNat + 816 < 2 ^ 64) (hPtsNw : pPts.toNat + 32 * cfg.outCap < 2 ^ 64)
    (hSubInfoNe : ∀ off : Nat, off < 816 → pInfo + BitVec.ofNat 64 off ≠ 0#64)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR) (hRmR : R mR)
    (hDir64 : vkstInI64 cfg.dirSgn) (hcap64 : cfg.outCap < 2 ^ 64)
    (lDir : loadVal mR i64 (pCfg + 32#64) = some (BitVec.ofInt 64 cfg.dirSgn))
    (lCap : loadVal mR i64 (pCfg + 168#64) = some (BitVec.ofNat 64 cfg.outCap))
    (hCfgV : VkstMarchCfgValid sa sb cfg) (hStartBox : vkstInAabbQB cfg cfg.pStart.xQ cfg.pStart.yQ
      cfg.pStart.zQ = true)
    (hStepLt : step.toNat < cfg.maxSteps) (hStepCap : step.toNat < cfg.outCap)
    (hAccLen : acc.length = step.toNat + 1)
    (hltx64 : vkstInI64 ltx) (hlty64 : vkstInI64 lty) (hltz64 : vkstInI64 ltz)
    (hAccInv : ∀ pt ∈ acc, pt.q = cfg.pStart.q ∧ vkstInAabbQB cfg pt.xQ pt.yQ pt.zQ = true)
    (hTanVecB : -(2 ^ 60 : Int) ≤ tout.tx ∧ tout.tx ≤ 2 ^ 60 ∧
      -(2 ^ 60 : Int) ≤ tout.ty ∧ tout.ty ≤ 2 ^ 60 ∧
      -(2 ^ 60 : Int) ≤ tout.tz ∧ tout.tz ≤ 2 ^ 60)
    (hMem : (VkstRatPt3ArrayAt pPts acc ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆
      cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty) ⋆
      cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆
      cell64 (pInfo + 40#64) 0#64 ⋆ cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstTangentOutAt (pInfo + 64#64) tout ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstRatPt3At (pInfo + 784#64) pred ⋆ Eq mR) m)
    (hLoopEq :
      (let cur := acc[step.toNat]'(by omega)
       let ncfg : VkstNewtonCfgModel :=
         ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
       let (nrc, nout) := vkstNewtonProjectEval sa sb pred ncfg
       match (if nrc = vkstErrDegenerate then
                Sum.inl (vkstOk, acc, ⟨step.toNat + 1, vkstStopSingular, ltx, lty, ltz, 0, 0, 0⟩)
              else if nrc ≠ vkstOk then
                Sum.inl (vkstOk, acc, ⟨step.toNat +
                  1, vkstStopCorrectorFail, ltx, lty, ltz, 0, 0, 0⟩)
              else
                let nxt := nout.pOut
                if !vkstInAabbQB cfg nxt.xQ nxt.yQ nxt.zQ then
                  Sum.inl (vkstOk, acc, ⟨step.toNat +
                    1, vkstStopBoundaryBox, ltx, lty, ltz, 0, 0, 0⟩)
                else
                  let ddx := nxt.xQ - cur.xQ; let ddy := nxt.yQ - cur.yQ; let ddz := nxt.zQ - cur.zQ
                  let d2 := (ddx * ddx + ddy * ddy + ddz * ddz).toNat
                  let qq := cfg.pStart.q * cfg.pStart.q
                  if d2 = 0 ∨ cfg.stepMaxSq * qq < d2 ∨
                     !vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn ddx ddy ddz then
                    Sum.inl (vkstOk, acc, ⟨step.toNat +
                      1, vkstStopCorrectorFail, ltx, lty, ltz, 0, 0, 0⟩)
                  else if cfg.outCap ≤ step.toNat + 1 then
                    Sum.inl (vkstErrCapacity, acc, ⟨step.toNat + 1, 0, ltx, lty, ltz, 0, 0, 0⟩)
                  else
                    let ltx' := if cfg.dirSgn < 0 then -tout.tx else tout.tx
                    let lty' := if cfg.dirSgn < 0 then -tout.ty else tout.ty
                    let ltz' := if cfg.dirSgn < 0 then -tout.tz else tout.tz
                    let acc' := acc ++ [nxt]; let step' := step.toNat + 1
                    if 3 ≤ step' then
                      let cx := nxt.xQ - cfg.pStart.xQ; let cy := nxt.yQ - cfg.pStart.yQ
                      let cz := nxt.zQ - cfg.pStart.zQ
                      let cd2 := (cx * cx + cy * cy + cz * cz).toNat
                      if cd2 ≤ cfg.closeTolSq * qq then
                        Sum.inl (vkstOk, acc', ⟨step' +
                          1, vkstStopClosedLoop, ltx', lty', ltz', 1, 0, 0⟩)
                      else Sum.inr (acc', ltx', lty', ltz')
                    else Sum.inr (acc', ltx', lty', ltz')) with
       | Sum.inl done => done
       | Sum.inr (acc', ltx', lty', ltz') =>
           vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat - 1) (step.toNat +
             1) acc' ltx' lty' ltz') =
      vkstMarchSsiEval sa sb cfg)
    (hFinalPost : VkstHold (let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
        VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
        VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))
    (hCont : ∀ (acc' : List VkstRatPt3Model) (ltx' lty' ltz' : Int) (mNext : Mem 64),
      acc'.length = step.toNat + 2 → step.toNat + 1 < cfg.outCap →
      vkstInI64 ltx' → vkstInI64 lty' → vkstInI64 ltz' →
      (∀ pt ∈ acc', pt.q = cfg.pStart.q ∧ vkstInAabbQB cfg pt.xQ pt.yQ pt.zQ = true) →
      (VkstRatPt3ArrayAt pPts acc' ⋆
       VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc'.length)) (cfg.outCap - acc'.length) ⋆
       VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
       cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx') ⋆
       cell64 (pInfo + 24#64) (BitVec.ofInt 64 lty') ⋆
       cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz') ⋆
       cell64 (pInfo + 40#64) 0#64 ⋆ cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
       VkstWord64Slots (pInfo + 64#64) 38 ⋆
       cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
       cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
       cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
       cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
       cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
       cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
       VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) mNext →
      vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat - 1) (step.toNat + 1) acc' ltx' lty' ltz' =
        vkstMarchSsiEval sa sb cfg →
      jLoop (step + 1#64, ()) mNext) :
    wp Γ Q X (vkstMarchPostNewtonExpr pSa pSb pCfg pPts pInfo (BitVec.ofNat 64 cfg.pStart.q)
      (BitVec.ofInt 64 (cfg.xmin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.xmax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.ymin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.ymax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.zmin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.zmax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 cfg.pStart.xQ) (BitVec.ofInt 64 cfg.pStart.yQ) (BitVec.ofInt 64
        cfg.pStart.zQ)
      (BitVec.ofNat 64 (cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q)))
      (BitVec.ofNat 64 (cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q)))
      step jLoop) m := by
  rcases hCfgV with ⟨hDirV, hhn1, hhn2, hhd1, hhd2, hXmnV, hYmnV, hZmnV, hXmxV, hYmxV, hZmxV,
    hXle, hYle, hZle, hms1, hms2, hsms1, hsms2, hctsLe, htanLe, htad1, htad2, htbnLe, htbd1, htbd2,
    hni1, hni2, hSaV, hSbV, hq1, hq2, hqsA, hqsB⟩
  have hOffI : ∀ a b : BitVec 64, pInfo + a + b = pInfo + (a + b) := fun a b => BitVec.add_assoc ..
  let ncfg : VkstNewtonCfgModel :=
    ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
  have hNcfgV : VkstNewtonCfgValid sa sb ncfg :=
    ⟨hq1, hq2, hni1, hni2, htanLe, htad1, htad2, htbnLe, htbd1, htbd2, hSaV, hSbV, hqsA, hqsB⟩
  have hStep1 : (step + 1#64).toNat = step.toNat + 1 :=
    vkst_bv64_add1_toNat (by unfold vkstMaxSteps at hms2; omega)
  have hStep1Bv : step + 1#64 = BitVec.ofNat 64 (step.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [hStep1, vkst_bv64_ofNat_toNat (by unfold vkstMaxSteps at hms2; omega)]
  have hFinishStop := fun (rc sr : Nat) (mX : Mem 64) hsr64 hEqEv =>
    vkst_march_finish_stop (rc := rc) (sr := sr) (mX := mX) (acc := acc)
      hRmR hms2 (by omega) hltx64 hlty64 hltz64 hStep1Bv hsr64 hEqEv hFinalPost
  with_reducible apply vkst_mc_add_vi
  with_reducible apply vkst_mc_add_vi
  with_reducible apply vkst_mc_add_vi
  apply wp_call_of_spec; apply hNewt
  dsimp only [vals, Arg.val, vkstNewtonProjectStepSpec]
  have hNnN : ¬ (pSa = 0#64 ∨ pSb = 0#64 ∨ pInfo + 784 = 0#64 ∨ pInfo + 368 = 0#64 ∨ pInfo + 416 =
    0#64) := by
    rintro (h | h | h | h | h)
    · exact hSaNe h
    · exact hSbNe h
    · exact hSubInfoNe 784 (by decide) h
    · exact hSubInfoNe 368 (by decide) h
    · exact hSubInfoNe 416 (by decide) h
  rw [ite_eq_right hNnN]
  obtain ⟨mNout, mRN, huN, hdjN, hNoutSl, hRN⟩ :=
    sep_iff.mp (fperm% hMem : (VkstWord64Slots (pInfo + 416#64) 46 ⋆ _) m)
  have hNoutNw : (pInfo + 416).toNat + 368 < 2 ^ 64 := by
    rw [show (416 : BitVec 64) = 416#64 from rfl, BitVec.toNat_add,
      show (416#64 : BitVec 64).toNat = 416 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hPredRo : VkstRatPt3RoAt (pInfo + 784) pred mRN :=
    vkst_ratPt3RoAt_of_at (fperm% hRN : (VkstRatPt3At (pInfo + 784#64) pred ⋆ _) mRN)
  have hNcfgRo : VkstNewtonCfgRoAt (pInfo + 368) ncfg mRN :=
    vkst_march_ncfg_ro (p := pInfo + 368#64) (c := ncfg)
      (by dsimp only [ncfg]; unfold vkstMaxQ at hq2; omega)
      (by dsimp only [ncfg]; unfold vkstMaxTol at htanLe; omega)
      (by dsimp only [ncfg]; unfold vkstMaxTol at htad2; omega)
      (by dsimp only [ncfg]; unfold vkstMaxTol at htbnLe; omega)
      (by dsimp only [ncfg]; unfold vkstMaxTol at htbd2; omega)
      (by dsimp only [ncfg]; unfold vkstMaxNewtonIters at hni2; omega)
      (by simp only [BitVec.add_assoc]; fperm hRN)
  have hNoutSl' := sep_iff.mpr ⟨mNout, mRN, huN, hdjN, hNoutSl, rfl⟩
  rw [← show (416 : BitVec 64) = 416#64 from rfl] at hNoutSl'
  refine ⟨sa, sb, pred, ncfg, _, mRN, hRN, hNoutNw,
    vkst_surfRoAt_frame (fperm% hRN : (Eq mR ⋆ _) mRN) hSaRo,
    vkst_surfRoAt_frame (fperm% hRN : (Eq mR ⋆ _) mRN) hSbRo,
    hPredRo, hNcfgRo, hNoutSl', Or.inl ⟨hNcfgV, ?_⟩⟩
  cases hNE : vkstNewtonProjectEval sa sb pred ncfg with
  | mk nrc nout =>
    dsimp only [ncfg] at hNE; dsimp only at hLoopEq
    rw [hNE] at hLoopEq; dsimp only at hLoopEq ⊢
    by_cases hNrcOk : nrc = vkstOk
    · rw [ite_eq_left hNrcOk]; intro m3 hm3
      change (VkstNewtonOutAt (pInfo + 416#64) nout ⋆ _) m3 at hm3
      have hNxtQ : nout.pOut.q = cfg.pStart.q := by
        have := vkst_newton_project_certified hNcfgV (by rw [← hNrcOk]; exact hNE); exact this.2.1
      have hNxtRo : VkstRatPt3RoAt (pInfo + 416#64) nout.pOut m3 := by
        obtain ⟨ma, mb, hu, hdj, ⟨_, _, hC⟩, _⟩ :=
          sep_iff.mp (fperm% hm3 : (VkstNewtonOutAt (pInfo + 416#64) nout ⋆ _) m3)
        have h0 : (_ ⋆ fun _ => True) m3 := sep_iff.mpr ⟨ma, mb, hu, hdj, hC, trivial⟩
        exact vkst_ratPt3RoAt_of_at (fperm% h0 : (VkstRatPt3At (pInfo + 416#64) nout.pOut ⋆ _) m3)
      rcases hNxtRo with ⟨hNxtX64, hNxtY64, hNxtZ64, hNxtQ64, lNxtX, lNxtY, lNxtZ, _⟩
      have hM3Back := vkst_march_m3back_of_nout (fperm% hm3)
      rw [hNrcOk] at hLoopEq
      rw [ite_eq_right (by decide : vkstOk ≠ vkstErrDegenerate),
        ite_eq_right (by decide : ¬ vkstOk ≠ vkstOk)] at hLoopEq
      with_reducible apply vkst_mc_cmp_vi_jnz (fun hc => absurd hc (by decide)); intro _
      with_reducible apply vkst_mc_cmp_vi_jnz (fun hc => absurd hc (by decide)); intro _
      with_reducible apply vkst_mc_load64_off lNxtX
      with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lNxtY)
      with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lNxtZ)
      have hBoxIff := vkst_march_aabb_bv_iff cfg nout.pOut.xQ nout.pOut.yQ nout.pOut.zQ
        hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hq1 hq2 hNxtX64 hNxtY64 hNxtZ64
      with_reducible apply vkst_mc_aabb_group
      · intro hOut
        have hF := hBoxIff.1.mp hOut
        rw [hF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq
        obtain ⟨okN, okS, hDone⟩ := hFinishStop vkstOk vkstStopBoundaryBox m3 (by decide) hLoopEq
          hM3Back
        exact vkst_mc_stop_store2 okN okS hDone
      · intro hIn
        have hNxtBox := hBoxIff.2.mp hIn
        rw [hNxtBox] at hLoopEq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLoopEq
        have hCurIdx := vkst_march_idx_ptr (base := pPts) (k := step)
          (by unfold vkstMaxSteps at hms2; omega)
        let cur := acc[step.toNat]'(by omega)
        have hCurIn := hAccInv cur (List.getElem_mem _)
        have hCurSc := vkst_march_inScaled_of_aabb hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hCurIn.2
        have hNxtSc := vkst_march_inScaled_of_aabb hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hNxtBox
        have hStartSc := vkst_march_inScaled_of_aabb hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hStartBox
        rcases vkst_ratPt3ArrayAt_ro_i (by omega : step.toNat < acc.length)
          (fperm% hM3Back : (VkstRatPt3ArrayAt pPts acc ⋆
            _) m3) with ⟨_, _, _, _, lCurX, lCurY, lCurZ, _⟩
        let ddx := nout.pOut.xQ - cur.xQ; let ddy := nout.pOut.yQ - cur.yQ
        let ddz := nout.pOut.zQ - cur.zQ
        have hdB : (-(2 ^ 25 : Int) ≤ ddx ∧ ddx ≤ 2 ^ 25) ∧ (-(2 ^ 25 : Int) ≤ ddy ∧ ddy ≤ 2 ^ 25) ∧
            (-(2 ^ 25 : Int) ≤ ddz ∧ ddz ≤ 2 ^ 25) := by
          unfold vkstInScaledQ vkstCoordBound at hCurSc hNxtSc; unfold vkstMaxQ at hq2
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hd2Bv := vkst_march_dist2_bv ddx ddy ddz hdB.1 hdB.2.1 hdB.2.2
        have hL32 : (32 : BitVec 64) = 32#64 := rfl
        with_reducible apply vkst_mc_mul_vi; with_reducible apply vkst_mc_add_vv
        with_reducible apply (vkst_mc_load64_0 (by rw [hL32, hCurIdx]; exact lCurX))
        with_reducible apply vkst_mc_sub_vv
        with_reducible apply vkst_mc_mul_vi; with_reducible apply vkst_mc_add_vv
        with_reducible apply (vkst_mc_load64_off (by rw [hL32, hCurIdx]; exact lCurY))
        with_reducible apply vkst_mc_sub_vv
        with_reducible apply vkst_mc_mul_vi; with_reducible apply vkst_mc_add_vv
        with_reducible apply (vkst_mc_load64_off (by rw [hL32, hCurIdx]; exact lCurZ))
        with_reducible apply vkst_mc_sub_vv
        rw [vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_sub_eq, vkst_bv64_ofInt_sub_eq]
        with_reducible apply vkst_mc_mul_vv; with_reducible apply vkst_mc_mul_vv
        with_reducible apply vkst_mc_add_vv; with_reducible apply vkst_mc_mul_vv
        with_reducible apply vkst_mc_add_vv
        apply wp_join_group (ts := []) (P := fun () ml => m3 = ml ∧
          ((ddx * ddx + ddy * ddy + ddz * ddz).toNat = 0 ∨
          cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q) < (ddx * ddx + ddy * ddy +
            ddz * ddz).toNat ∨
          (!vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn ddx ddy ddz) = true))
        · rintro _ ⟨⟩ _ ⟨rfl, hBad⟩
          with_reducible apply vkst_mc_join0_head
          rw [ite_eq_left hBad] at hLoopEq; dsimp only at hLoopEq
          obtain ⟨okN, okS, hDone⟩ := hFinishStop vkstOk vkstStopCorrectorFail m3 (by decide)
            hLoopEq hM3Back
          exact vkst_mc_stop_store2 okN okS hDone
        · intro J hJ
          with_reducible apply vkst_mc_cmp_vi_jnz
          · intro h0
            simp only [CmpOp.evalBits] at h0; rw [show (0 : BitVec 64) = 0#64 from rfl] at h0
            have hD0 : (ddx * ddx + ddy * ddy + ddz * ddz).toNat = 0 := by
              have := congrArg BitVec.toNat (of_decide_eq_true h0); rw [hd2Bv] at this; exact this
            exact hJ () m3 ⟨rfl, Or.inl hD0⟩
          · intro hNe0
            have hDNe0 : (ddx * ddx + ddy * ddy + ddz * ddz).toNat ≠ 0 := fun h0 => by
              simp only [CmpOp.evalBits] at hNe0; rw [show (0 : BitVec 64) = 0#64 from rfl] at hNe0
              exact of_decide_eq_false hNe0 (BitVec.eq_of_toNat_eq (by rw [hd2Bv, h0]; rfl))
            have hStepLimN : (BitVec.ofNat 64 (cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q))).toNat
              =
                cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q) := by
              apply vkst_bv64_ofNat_toNat
              unfold vkstMaxStepSq at hsms2; unfold vkstMaxQ at hq2
              have hqq := Nat.mul_le_mul hq2 hq2; have := Nat.mul_le_mul hsms2 hqq; omega
            with_reducible apply vkst_mc_cmp_vv_jnz
            · intro hGt
              simp only [CmpOp.evalBits] at hGt
              have hDGt : cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q) <
                  (ddx * ddx + ddy * ddy + ddz * ddz).toNat := by
                have := of_decide_eq_true hGt; rw [hStepLimN, hd2Bv] at this; exact this
              exact hJ () m3 ⟨rfl, Or.inr (Or.inl hDGt)⟩
            · intro hLe
              have hDLe : ¬ cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q) <
                  (ddx * ddx + ddy * ddy + ddz * ddz).toNat := by
                simp only [CmpOp.evalBits] at hLe
                have := of_decide_eq_false hLe; rw [hStepLimN, hd2Bv] at this; exact this
              have hTanVec3 : VkstTangentVecRoAt (pInfo + 64) tout.tx tout.ty tout.tz m3 :=
                vkst_march_tanvec_ro (fperm% hm3 : (VkstTangentOutAt (pInfo + 64#64) tout ⋆ _) m3)
              with_reducible apply vkst_mc_add_vi
              with_reducible apply vkst_mc_load64_off (loadVal_frame (fperm% hM3Back : (Eq mR ⋆
                _) m3) lDir)
              apply wp_call_of_spec; apply hDot; dsimp only [vals, Arg.val, vkstDot3PosSpec]
              rcases hdB with ⟨⟨hdx1, hdx2⟩, ⟨hdy1, hdy2⟩, ⟨hdz1, hdz2⟩⟩
              rw [vkst_bv64_ofInt_toInt hDir64,
                vkst_bv64_ofInt_toInt (v := ddx) ⟨by omega, by omega⟩,
                vkst_bv64_ofInt_toInt (v := ddy) ⟨by omega, by omega⟩,
                vkst_bv64_ofInt_toInt (v := ddz) ⟨by omega, by omega⟩]
              refine ⟨tout.tx, tout.ty, tout.tz, hTanVec3, hDirV,
                hTanVecB.1, hTanVecB.2.1, hTanVecB.2.2.1, hTanVecB.2.2.2.1,
                hTanVecB.2.2.2.2.1, hTanVecB.2.2.2.2.2,
                by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
              generalize hDotE : vkstDot3PosB tout.tx tout.ty tout.tz cfg.dirSgn ddx ddy ddz =
                dotB at hLoopEq ⊢
              with_reducible apply vkst_mc_cmp_vi_jnz
              · intro hDot0
                have hDF : dotB = false := by
                  cases dotB
                  · rfl
                  · exact absurd hDot0 (by decide)
                exact hJ () m3 ⟨rfl, Or.inr (Or.inr (by rw [hDotE, hDF]; rfl))⟩
              · intro hDot1
                have hDT : dotB = true := by
                  cases dotB
                  · exact absurd hDot1 (by decide)
                  · rfl
                have hNoBad : ¬ ((ddx * ddx + ddy * ddy + ddz * ddz).toNat = 0 ∨
                    cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q) < (ddx * ddx + ddy * ddy +
                      ddz * ddz).toNat ∨
                    (!dotB) = true) := by
                  rw [hDT]; rintro (h | h | h); exact hDNe0 h; exact hDLe h
                  exact Bool.noConfusion h
                rw [ite_eq_right hNoBad] at hLoopEq
                with_reducible apply vkst_mc_add_vi
                with_reducible apply vkst_mc_load64_off (loadVal_frame (fperm% hM3Back : (Eq mR ⋆
                  _) m3) lCap)
                with_reducible apply vkst_mc_cmp_vv_jnz
                · intro hGeCap
                  simp only [CmpOp.evalBits] at hGeCap
                  have hCapGe : cfg.outCap ≤ step.toNat + 1 := by
                    have := of_decide_eq_true hGeCap
                    rw [show (1 : BitVec 64) =
                      1#64 from rfl, hStep1, vkst_bv64_ofNat_toNat hcap64] at this; omega
                  rw [ite_eq_left hCapGe] at hLoopEq; dsimp only at hLoopEq
                  obtain ⟨okN, okS, hDone⟩ :=
                    hFinishStop vkstErrCapacity 0 m3 (by decide) hLoopEq hM3Back
                  exact vkst_mc_stop_store2 okN okS hDone
                · intro hLtCap
                  simp only [CmpOp.evalBits] at hLtCap
                  have hCapLt : step.toNat + 1 < cfg.outCap := by
                    have := of_decide_eq_false hLtCap
                    rw [show (1 : BitVec 64) =
                      1#64 from rfl, hStep1, vkst_bv64_ofNat_toNat hcap64] at this; omega
                  rw [ite_eq_right (by omega : ¬ cfg.outCap ≤ step.toNat + 1)] at hLoopEq
                  have hIdx1 : pPts + (step + 1) * 32 = pPts + BitVec.ofNat 64 (32 * acc.length) :=
                    by
                    change pPts + (step + 1#64) * 32#64 = _
                    rw [vkst_march_idx_ptr (base := pPts) (k := step + 1#64)
                      (by rw [hStep1]; unfold vkstMaxSteps at hms2; omega), hStep1, hAccLen]
                  obtain ⟨okQ0, okQ1, okQ2, okQ3, hStQ⟩ :=
                    vkst_march_store_pt_one pPts acc cfg.outCap nout.pOut _ m3
                    (by omega) hNxtX64 hNxtY64 hNxtZ64 hNxtQ64 (fperm% hM3Back)
                  obtain ⟨_, _, _, _, hM4Tan⟩ :=
                    vkst_march_store_pt_one pPts acc cfg.outCap nout.pOut _ m3
                    (by omega) hNxtX64 hNxtY64 hNxtZ64 hNxtQ64 (fperm% hm3)
                  let mPt4 := storeMem (storeMem (storeMem (storeMem m3 i64
                      (pPts + BitVec.ofNat 64 (32 * acc.length)) (BitVec.ofInt 64 nout.pOut.xQ))
                      i64 (pPts + BitVec.ofNat 64 (32 * acc.length) +
                        8#64) (BitVec.ofInt 64 nout.pOut.yQ))
                      i64 (pPts + BitVec.ofNat 64 (32 * acc.length) +
                        16#64) (BitVec.ofInt 64 nout.pOut.zQ))
                      i64 (pPts + BitVec.ofNat 64 (32 * acc.length) +
                        24#64) (BitVec.ofNat 64 nout.pOut.q)
                  have hTan4 : VkstTangentVecRoAt (pInfo + 64#64) tout.tx tout.ty tout.tz mPt4 :=
                    vkst_march_tanvec_ro (fperm% hM4Tan : (VkstTangentOutAt (pInfo + 64#64) tout ⋆
                      _) mPt4)
                  let ltx' := if cfg.dirSgn < 0 then -tout.tx else tout.tx
                  let lty' := if cfg.dirSgn < 0 then -tout.ty else tout.ty
                  let ltz' := if cfg.dirSgn < 0 then -tout.tz else tout.tz
                  have hltx'64 : vkstInI64 ltx' := by
                    dsimp only [ltx']; split <;> constructor <;> omega
                  have hlty'64 : vkstInI64 lty' := by
                    dsimp only [lty']; split <;> constructor <;> omega
                  have hltz'64 : vkstInI64 ltz' := by
                    dsimp only [ltz']; split <;> constructor <;> omega
                  have hStQBack := vkst_march_stq_back (fperm% hStQ)
                  obtain ⟨okLt0, mLt0⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 ltx') (fperm%
                    hStQBack : (VkstWord64Slots (pInfo + 16#64) 1 ⋆ _) mPt4)
                  obtain ⟨okLt1, mLt1⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 lty') (fperm%
                    mLt0 : (VkstWord64Slots (pInfo + 24#64) 1 ⋆ _) _)
                  obtain ⟨okLt2, mLt2⟩ := vkst_word64Slots_one_store (BitVec.ofInt 64 ltz') (fperm%
                    mLt1 : (VkstWord64Slots (pInfo + 32#64) 1 ⋆ _) _)
                  with_reducible apply vkst_mc_add_vi; with_reducible apply vkst_mc_mul_vi
                  with_reducible apply vkst_mc_add_vv
                  rw [hIdx1]
                  with_reducible apply vkst_mc_store64_0 okQ0
                  with_reducible apply vkst_mc_add_vi; with_reducible apply vkst_mc_mul_vi
                  with_reducible apply vkst_mc_add_vv
                  rw [hIdx1]
                  with_reducible apply vkst_mc_store64_off okQ1
                  with_reducible apply vkst_mc_add_vi; with_reducible apply vkst_mc_mul_vi
                  with_reducible apply vkst_mc_add_vv
                  rw [hIdx1]
                  with_reducible apply vkst_mc_store64_off okQ2
                  with_reducible apply vkst_mc_add_vi; with_reducible apply vkst_mc_mul_vi
                  with_reducible apply vkst_mc_add_vv
                  rw [hIdx1, ← hNxtQ]
                  with_reducible apply vkst_mc_store64_off okQ3
                  rcases hTan4 with ⟨_, _, _, lT4x, lT4y, lT4z⟩
                  with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lT4x)
                  with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lT4y)
                  with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lT4z)
                  apply wp_join_group (ts := [i64, i64, i64])
                    (P := fun (a, b, c, ()) ml => ml = mPt4 ∧
                      a = BitVec.ofInt 64 ltx' ∧ b = BitVec.ofInt 64 lty' ∧ c =
                        BitVec.ofInt 64 ltz')
                  · rintro _ ⟨_, _, _, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩
                    with_reducible apply vkst_mc_join3_head
                    have hAccInv' : ∀ pt ∈ acc ++ [nout.pOut], pt.q = cfg.pStart.q ∧
                        vkstInAabbQB cfg pt.xQ pt.yQ pt.zQ = true := fun pt hp => by
                      simp only [List.mem_append, List.mem_singleton] at hp
                      rcases hp with h | rfl; exact hAccInv pt h; exact ⟨hNxtQ, hNxtBox⟩
                    with_reducible apply vkst_mc_store64_off okLt0
                    with_reducible apply vkst_mc_store64_off okLt1
                    with_reducible apply vkst_mc_store64_off okLt2
                    with_reducible apply vkst_mc_add_vi
                    rw [show (1 : BitVec 64) = 1#64 from rfl]
                    apply wp_join_group (ts := []) (P := fun () ml =>
                      ml = storeMem (storeMem (storeMem mPt4 i64 (pInfo +
                        16#64) (BitVec.ofInt 64 ltx'))
                        i64 (pInfo + 24#64) (BitVec.ofInt 64 lty')) i64 (pInfo +
                          32#64) (BitVec.ofInt 64 ltz') ∧
                      vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat - 1) (step.toNat + 1)
                        (acc ++ [nout.pOut]) ltx' lty' ltz' = vkstMarchSsiEval sa sb cfg)
                    · rintro _ ⟨⟩ _ ⟨rfl, hEqNext⟩
                      with_reducible apply vkst_mc_join0_head
                      exact hCont (acc ++ [nout.pOut]) ltx' lty' ltz' _ (by simp [hAccLen]) hCapLt
                        hltx'64 hlty'64 hltz'64 hAccInv' (by fperm mLt2) hEqNext
                    · intro Jc hJc
                      exact vkst_march_closed_check_wp hRmR hms2 hStepLt hStep1 hq2 hctsLe hNxtQ
                        hStartSc hNxtSc hltx'64 hlty'64 hltz'64 hLoopEq hFinalPost
                        (fperm% mLt2) hJc
                  · intro Jt hJt
                    exact vkst_march_tan_sign_wp hDir64
                      (loadVal_frame (fperm% hStQBack : (Eq mR ⋆ _) mPt4) lDir) hJt
    · rw [ite_eq_right hNrcOk]; intro m3 hm3
      change (VkstWord64Slots (pInfo + 416#64) 46 ⋆ _) m3 at hm3
      have hM3Back := vkst_march_m3back_of_slots (fperm% hm3)
      have hNrc64 : nrc < 2 ^ 64 := by
        have := vkst_newton_eval_rc_cases sa sb pred ncfg; rw [hNE] at this; dsimp only at this
        rcases this with h | h | h <;> (rw [h]; decide)
      exact vkst_march_nrc_fail_wp hNrcOk hNrc64
        (fun hDeg => by
          rw [ite_eq_left hDeg] at hLoopEq; dsimp only at hLoopEq
          exact hFinishStop vkstOk vkstStopSingular m3 (by decide) hLoopEq hM3Back)
        (fun hNdeg => by
          rw [ite_eq_right hNdeg, ite_eq_left hNrcOk] at hLoopEq; dsimp only at hLoopEq
          exact hFinishStop vkstOk vkstStopCorrectorFail m3 (by decide) hLoopEq hM3Back)

private theorem vkst_march_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    {pSa pSb pCfg pPts pInfo : BitVec 64} {R : Mem 64 → Prop} {mR : Mem 64}
    (hTan : Γ.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec)
    (hNewt : Γ.Has "brep_vkst_newton_project_step" vkstNewtonProjectStepSpec)
    (hDot : Γ.Has "brep_vkst_dot3_pos" vkstDot3PosSpec)
    (hPred : Γ.Has "brep_vkst_predict_step" vkstPredictStepSpec)
    (hSaNe : pSa ≠ 0#64) (hSbNe : pSb ≠ 0#64) (hPtsNe : pPts ≠ 0#64)
    (hInfoNw : pInfo.toNat + 816 < 2 ^ 64) (hPtsNw : pPts.toNat + 32 * cfg.outCap < 2 ^ 64)
    (hSubInfoNe : ∀ off : Nat, off < 816 → pInfo + BitVec.ofNat 64 off ≠ 0#64)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hCfgRo : VkstMarchCfgRoAt pCfg cfg mR) (hRmR : R mR)
    (hCapPos : 0 < cfg.outCap) (hCfgV : VkstMarchCfgValid sa sb cfg)
    (hStartBox : vkstInAabbQB cfg cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ = true)
    (hInit : (VkstRatPt3ArrayAt pPts [cfg.pStart] ⋆
      VkstRatPt3Slots (pPts + BitVec.ofNat 64 32) (cfg.outCap - 1) ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      cell64 (pInfo + 16#64) 0#64 ⋆ cell64 (pInfo + 24#64) 0#64 ⋆ cell64 (pInfo + 32#64) 0#64 ⋆
      cell64 (pInfo + 40#64) 0#64 ⋆ cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆
      cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆
      cell64 (pInfo + 376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
      cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆
      cell64 (pInfo + 392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
      cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆
      cell64 (pInfo + 408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
      VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) m)
    (hFinalPost : VkstHold (let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
        VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
        VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m')) :
    wp Γ Q X (vkstMarchLoopExpr pSa pSb pCfg pPts pInfo (BitVec.ofNat 64 cfg.pStart.q)
      (BitVec.ofInt 64 (cfg.xmin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.xmax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.ymin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.ymax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.zmin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.zmax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 cfg.pStart.xQ) (BitVec.ofInt 64 cfg.pStart.yQ) (BitVec.ofInt 64
        cfg.pStart.zQ)
      (BitVec.ofNat 64 (cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q)))
      (BitVec.ofNat 64 (cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q)))) m := by
  have hCfgVFull := hCfgV
  rcases hCfgV with ⟨hDirV, hhn1, hhn2, hhd1, hhd2, hXmnV, hYmnV, hZmnV, hXmxV, hYmxV, hZmxV,
    _, _, _, _, hms2, _, _, _, _, _, _, _, _, _, _, _, hSaV, hSbV, hq1, hq2, hqsA, hqsB⟩
  have hCfgRoFull := hCfgRo
  rcases hCfgRo with ⟨hDir64, _, _, _, _, _, _, _, _, hms64, _, _, _, _, _, _, _, hcap64,
    _, lDir, _, _, _, _, _, _, _, _, lMs, _, _, _, _, _, _, _, lCap⟩
  have hOffI : ∀ a b : BitVec 64, pInfo + a + b = pInfo + (a + b) := fun a b => BitVec.add_assoc ..
  let ncfg : VkstNewtonCfgModel :=
    ⟨cfg.pStart.q, cfg.tolANum, cfg.tolADen, cfg.tolBNum, cfg.tolBDen, cfg.newtonIters⟩
  apply vkst_wp_while_nat (ts := [i64])
    (I := fun (step, ()) ml => step.toNat ≤ cfg.maxSteps ∧ step.toNat < cfg.outCap ∧
      ∃ (acc : List VkstRatPt3Model) (ltx lty ltz : Int),
        acc.length = step.toNat + 1 ∧ vkstInI64 ltx ∧ vkstInI64 lty ∧ vkstInI64 ltz ∧
        (∀ pt ∈ acc, pt.q = cfg.pStart.q ∧ vkstInAabbQB cfg pt.xQ pt.yQ pt.zQ = true) ∧
        (VkstRatPt3ArrayAt pPts acc ⋆
         VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * acc.length)) (cfg.outCap - acc.length) ⋆
         VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
         cell64 (pInfo + 16#64) (BitVec.ofInt 64 ltx) ⋆ cell64 (pInfo +
           24#64) (BitVec.ofInt 64 lty) ⋆
         cell64 (pInfo + 32#64) (BitVec.ofInt 64 ltz) ⋆ cell64 (pInfo + 40#64) 0#64 ⋆
         cell64 (pInfo + 48#64) 0#64 ⋆ cell64 (pInfo + 56#64) 0#64 ⋆
         VkstWord64Slots (pInfo + 64#64) 38 ⋆
         cell64 (pInfo + 368#64) (BitVec.ofNat 64 cfg.pStart.q) ⋆ cell64 (pInfo +
           376#64) (BitVec.ofNat 64 cfg.tolANum) ⋆
         cell64 (pInfo + 384#64) (BitVec.ofNat 64 cfg.tolADen) ⋆ cell64 (pInfo +
           392#64) (BitVec.ofNat 64 cfg.tolBNum) ⋆
         cell64 (pInfo + 400#64) (BitVec.ofNat 64 cfg.tolBDen) ⋆ cell64 (pInfo +
           408#64) (BitVec.ofNat 64 cfg.newtonIters) ⋆
         VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) ml ∧
        vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat) step.toNat acc ltx lty ltz =
          vkstMarchSsiEval sa sb cfg)
    (V := fun (step, ()) _ => cfg.maxSteps - step.toNat)
  · refine ⟨by simp, by simpa using hCapPos, [cfg.pStart], 0, 0, 0, rfl,
      ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      fun pt hp => by simp at hp; subst hp; exact ⟨rfl, hStartBox⟩,
      by fperm hInit, by simp [vkstMarchSsiEval]⟩
  · rintro _Jm ⟨step, ⟨⟩⟩ ml ⟨hStepLe, hStepCap, acc, ltx, lty, ltz, hAccLen,
      hltx64, hlty64, hltz64, hAccInv, hMl, hLoopEq⟩ _ih
    have hStep1 : (step + 1#64).toNat = step.toNat + 1 :=
      vkst_bv64_add1_toNat (by unfold vkstMaxSteps at hms2; omega)
    have hStep1Bv : step + 1#64 = BitVec.ofNat 64 (step.toNat + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [hStep1, vkst_bv64_ofNat_toNat (by unfold vkstMaxSteps at hms2; omega)]
    have hFinishStop := fun (rc sr : Nat) (mX : Mem 64) hsr64 hEqEv =>
      vkst_march_finish_stop (rc := rc) (sr := sr) (mX := mX) (acc := acc)
        hRmR hms2 hStepLe hltx64 hlty64 hltz64 hStep1Bv hsr64 hEqEv hFinalPost
    with_reducible apply vkst_mc_while_head
    with_reducible apply vkst_mc_load64_off (loadVal_frame (fperm% hMl : (Eq mR ⋆ _) ml) lMs)
    with_reducible apply vkst_mc_cmp_vv_jnz
    · intro hStepLtB
      simp only [CmpOp.evalBits] at hStepLtB
      have hStepLt : step.toNat < cfg.maxSteps := by
        have := of_decide_eq_true hStepLtB; rw [vkst_bv64_ofNat_toNat hms64] at this; exact this
      have hUnf : vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat) step.toNat acc ltx lty ltz =
          match vkstMarchOneStep sa sb cfg step.toNat acc ltx lty ltz with
          | Sum.inl done => done
          | Sum.inr (acc', ltx', lty', ltz') =>
              vkstMarchLoop sa sb cfg (cfg.maxSteps - step.toNat - 1) (step.toNat +
                1) acc' ltx' lty' ltz' := by
        rw [show cfg.maxSteps - step.toNat = (cfg.maxSteps - step.toNat - 1) + 1 by omega]; rfl
      rw [hUnf] at hLoopEq; unfold vkstMarchOneStep at hLoopEq
      have hCurIdx := vkst_march_idx_ptr (base := pPts) (k := step)
        (by unfold vkstMaxSteps at hms2; omega)
      have hCurNe : pPts + step * 32#64 ≠ 0#64 := fun h0 => by
        rw [hCurIdx] at h0; have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by unfold vkstMaxSteps at hms2; omega),
          Nat.mod_eq_of_lt (by omega)] at this; simp at this
        exact hPtsNe (BitVec.eq_of_toNat_eq (by simp; omega))
      have hCurGetD : acc.getD step.toNat cfg.pStart = acc[step.toNat]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : step.toNat <
          acc.length)]
      rw [hCurGetD] at hLoopEq
      let cur := acc[step.toNat]'(by omega)
      have hCurIn := hAccInv cur (List.getElem_mem _)
      have hCurSc := vkst_march_inScaled_of_aabb hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hCurIn.2
      have hCurVa : VkstSurfEvalQValid sa cur :=
        ⟨hSaV, by omega, by omega, by rw [hCurIn.1]; exact hqsA,
         by rw [hCurIn.1]; exact hCurSc.1, by rw [hCurIn.1]; exact hCurSc.2.1,
           by rw [hCurIn.1]; exact hCurSc.2.2⟩
      have hCurVb : VkstSurfEvalQValid sb cur :=
        ⟨hSbV, by omega, by omega, by rw [hCurIn.1]; exact hqsB,
         by rw [hCurIn.1]; exact hCurSc.1, by rw [hCurIn.1]; exact hCurSc.2.1,
           by rw [hCurIn.1]; exact hCurSc.2.2⟩
      with_reducible apply vkst_mc_mul_vi; with_reducible apply vkst_mc_add_vv
      with_reducible apply vkst_mc_add_vi
      apply wp_call_of_spec; apply hTan; dsimp only [vals, Arg.val, vkstSsiTangentQSpec]
      have hNnTan : ¬ (pSa = 0#64 ∨ pSb = 0#64 ∨ pPts + step * 32 = 0#64 ∨ pInfo + 64 = 0#64) := by
        rintro (h | h | h | h); exact hSaNe h; exact hSbNe h; exact hCurNe h
        exact hSubInfoNe 64 (by decide) h
      rw [ite_eq_right hNnTan]
      obtain ⟨mTan, mRTan, huT, hdjT, hTanSl, hRTan⟩ :=
        sep_iff.mp (fperm% hMl : (VkstWord64Slots (pInfo + 64#64) 38 ⋆ _) ml)
      have hCurRoT : VkstRatPt3RoAt (pPts + step * 32) cur mRTan := by
        rw [show (32 : BitVec 64) = 32#64 from rfl, hCurIdx]
        exact vkst_ratPt3ArrayAt_ro_i (by omega) (fperm% hRTan : (VkstRatPt3ArrayAt pPts acc ⋆
          _) mRTan)
      have hTanNw : (pInfo + 64).toNat + 304 < 2 ^ 64 := by
        rw [show (64 : BitVec 64) = 64#64 from rfl, BitVec.toNat_add,
          show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hTanSl' := sep_iff.mpr ⟨mTan, mRTan, huT, hdjT, hTanSl, rfl⟩
      rw [← show (64 : BitVec 64) = 64#64 from rfl] at hTanSl'
      refine ⟨sa, sb, cur, _, mRTan, hRTan, hTanNw,
        vkst_surfRoAt_frame (fperm% hRTan : (Eq mR ⋆ _) mRTan) hSaRo,
        vkst_surfRoAt_frame (fperm% hRTan : (Eq mR ⋆ _) mRTan) hSbRo,
        hCurRoT, hTanSl', Or.inl ⟨hCurVa, hCurVb, ?_⟩⟩
      cases hTanE : vkstSsiTangentEval sa sb cur with
      | mk trc tout =>
        dsimp only [cur] at hTanE; dsimp only at hLoopEq
        rw [hTanE] at hLoopEq; dsimp only at hLoopEq ⊢
        by_cases hTrcOk : trc = vkstOk
        · rw [ite_eq_left hTrcOk]; intro m1 hm1
          change (VkstTangentOutAt (pInfo + 64#64) tout ⋆ _) m1 at hm1
          have hStatLd : loadVal m1 i64 (pInfo + 152#64) = some (BitVec.ofNat 64 tout.status) := by
            obtain ⟨ma, mb, hu, hdj, hTO, _⟩ :=
              sep_iff.mp (fperm% hm1 : (VkstTangentOutAt (pInfo + 64#64) tout ⋆ _) m1)
            have h0 : (_ ⋆ fun _ => True) m1 :=
              sep_iff.mpr ⟨ma, mb, hu, hdj, hTO.2.2.2.2.2.2.2.2.2.2.2.2, trivial⟩
            simpa [hOffI] using loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 64#64 + 88#64) _ ⋆
              _) m1)
          have hStat64 : tout.status < 2 ^ 64 := by
            obtain ⟨_, _, _, _, hTO, _⟩ :=
              sep_iff.mp (fperm% hm1 : (VkstTangentOutAt (pInfo + 64#64) tout ⋆ _) m1)
            exact hTO.2.2.2.2.2.2.2.2.2.1
          have hTanVecB : -(2 ^ 60 : Int) ≤ tout.tx ∧ tout.tx ≤ 2 ^ 60 ∧
              -(2 ^ 60 : Int) ≤ tout.ty ∧ tout.ty ≤ 2 ^ 60 ∧
              -(2 ^ 60 : Int) ≤ tout.tz ∧ tout.tz ≤ 2 ^ 60 := by
            unfold vkstSsiTangentEval at hTanE
            generalize vkstSurfGradRawQ sa cur = ga at hTanE; rcases ga with ⟨gax, gay, gaz⟩
            generalize vkstSurfGradRawQ sb cur = gb at hTanE; rcases gb with ⟨gbx, gby, gbz⟩
            dsimp only at hTanE
            split at hTanE
            · cases hTanE; exact absurd hTrcOk (by decide)
            · rename_i hGIn
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hGIn
              cases hTanE; dsimp only
              unfold vkstInGrad vkstGradBound at hGIn
              have h1 := vkst_int_mul_bound (a := gay) (b := gbz) (A := 268435456) (B := 268435456)
                (by grind) (by grind)
              have h2 := vkst_int_mul_bound (a := gaz) (b := gby) (A := 268435456) (B := 268435456)
                (by grind) (by grind)
              have h3 := vkst_int_mul_bound (a := gaz) (b := gbx) (A := 268435456) (B := 268435456)
                (by grind) (by grind)
              have h4 := vkst_int_mul_bound (a := gax) (b := gbz) (A := 268435456) (B := 268435456)
                (by grind) (by grind)
              have h5 := vkst_int_mul_bound (a := gax) (b := gby) (A := 268435456) (B := 268435456)
                (by grind) (by grind)
              have h6 := vkst_int_mul_bound (a := gay) (b := gbx) (A := 268435456) (B := 268435456)
                (by grind) (by grind)
              omega
          apply wp_join_group (ts := []) (P := fun () ml1 => m1 = ml1 ∧ tout.status =
            vkstTanSingular)
          · rintro _ ⟨⟩ _ ⟨rfl, hSing⟩
            with_reducible apply vkst_mc_join0_head
            rw [ite_eq_left (Or.inr hSing)] at hLoopEq; dsimp only at hLoopEq
            have s1 := vkst_march_word64Slots_of_tangentOutAt
              (fperm% hm1 : (VkstTangentOutAt (pInfo + 64#64) _ ⋆ _) m1)
            obtain ⟨okN, okS, hDone⟩ := hFinishStop vkstOk vkstStopSingular m1 (by decide) hLoopEq
              (fperm% s1)
            exact vkst_mc_stop_store2 okN okS hDone
          · intro Js hJs
            with_reducible apply vkst_mc_cmp_vi_jnz (fun h => absurd h (by decide)); intro _
            with_reducible apply vkst_mc_load64_off hStatLd
            with_reducible apply vkst_mc_cmp_vi_jnz
            · intro hSingB
              simp only [CmpOp.evalBits] at hSingB
              have hSing : tout.status = vkstTanSingular := by
                have := congrArg BitVec.toNat (of_decide_eq_true hSingB)
                rw [vkst_bv64_ofNat_toNat hStat64, show (2 : BitVec 64).toNat = 2 from rfl] at this
                exact this
              exact hJs () m1 ⟨rfl, hSing⟩
            · intro hNsingB
              simp only [CmpOp.evalBits] at hNsingB
              have hNsing : tout.status ≠ vkstTanSingular := fun h =>
                of_decide_eq_false hNsingB (by rw [h]; rfl)
              rw [ite_eq_right (by rintro (h | h); exact h hTrcOk; exact hNsing h)] at hLoopEq
              with_reducible apply vkst_mc_mul_vi; with_reducible apply vkst_mc_add_vv
              with_reducible apply vkst_mc_add_vi; with_reducible apply vkst_mc_add_vi
              apply wp_call_of_spec; apply hPred; dsimp only [vals, Arg.val, vkstPredictStepSpec]
              obtain ⟨mPr, mRPr, huP, hdjP, hPrSl, hRPr⟩ :=
                sep_iff.mp (fperm% hm1 : (VkstWord64Slots (pInfo + 784#64) 4 ⋆ _) m1)
              have hCurRoP : VkstRatPt3RoAt (pPts + step * 32) cur mRPr := by
                rw [show (32 : BitVec 64) = 32#64 from rfl, hCurIdx]
                exact vkst_ratPt3ArrayAt_ro_i (by omega) (fperm% hRPr : (VkstRatPt3ArrayAt pPts
                  acc ⋆ _) mRPr)
              have hTanVecP : VkstTangentVecRoAt (pInfo + 64) tout.tx tout.ty tout.tz mRPr := by
                obtain ⟨ma, mb, hu, hdj, hTO, _⟩ :=
                  sep_iff.mp (fperm% hRPr : (VkstTangentOutAt (pInfo + 64#64) tout ⋆ _) mRPr)
                have h0 : (_ ⋆ fun _ => True) mRPr :=
                  sep_iff.mpr ⟨ma, mb, hu, hdj, hTO.2.2.2.2.2.2.2.2.2.2.2.2, trivial⟩
                exact ⟨hTO.2.2.2.2.2.2.1, hTO.2.2.2.2.2.2.2.1, hTO.2.2.2.2.2.2.2.2.1,
                  loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 64#64 + 48#64) _ ⋆ _) mRPr),
                  loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 64#64 + 56#64) _ ⋆ _) mRPr),
                  loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 64#64 + 64#64) _ ⋆ _) mRPr)⟩
              have hPrSl' := sep_iff.mpr ⟨mPr, mRPr, huP, hdjP, hPrSl, rfl⟩
              rw [← show (784 : BitVec 64) = 784#64 from rfl] at hPrSl'
              refine ⟨cur, tout.tx, tout.ty, tout.tz, cfg, _, mRPr, hRPr, hCurRoP, hTanVecP,
                vkst_march_cfg_ro_frame (fperm% hRPr : (Eq mR ⋆ _) mRPr) hCfgRoFull, hPrSl',
                hDirV, hhn1, hhn2, hhd1, hhd2, by omega, by omega,
                by rw [hCurIn.1]; exact hCurSc.1, by rw [hCurIn.1]; exact hCurSc.2.1,
                  by rw [hCurIn.1]; exact hCurSc.2.2,
                hTanVecB.1, hTanVecB.2.1, hTanVecB.2.2.1, hTanVecB.2.2.2.1,
                hTanVecB.2.2.2.2.1, hTanVecB.2.2.2.2.2, ?_⟩
              cases hPrE : vkstPredictStepEval cur tout.tx tout.ty tout.tz cfg.dirSgn cfg.hNum
                cfg.hDen with
              | none =>
                rw [hPrE] at hLoopEq; dsimp only at hLoopEq
                with_reducible apply vkst_mc_cmp_vi_jnz (fun _ => ?_) (fun h => absurd h (by
                  decide))
                have s1 := vkst_march_word64Slots_of_tangentOutAt
                  (fperm% hm1 : (VkstTangentOutAt (pInfo + 64#64) _ ⋆ _) m1)
                obtain ⟨okN, okS, hDone⟩ := hFinishStop vkstOk vkstStopSingular m1 (by decide)
                  hLoopEq (fperm% s1)
                exact vkst_mc_stop_store2 okN okS hDone
              | some pred =>
                rw [hPrE] at hLoopEq; dsimp only at hLoopEq; intro m2 hm2
                change (VkstRatPt3At (pInfo + 784#64) pred ⋆ _) m2 at hm2
                with_reducible apply vkst_mc_cmp_vi_jnz (fun h => absurd h (by decide)); intro _
                rcases vkst_ratPt3RoAt_of_at (fperm% hm2 : (VkstRatPt3At (pInfo + 784#64) pred ⋆
                  _) m2) with
                  ⟨hPrX64, hPrY64, hPrZ64, _, lPrX, lPrY, lPrZ, _⟩
                with_reducible apply vkst_mc_load64_off lPrX
                with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lPrY)
                with_reducible apply vkst_mc_load64_off (by simpa [hOffI] using lPrZ)
                have hPBoxIff := vkst_march_aabb_bv_iff cfg pred.xQ pred.yQ pred.zQ
                  hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hq1 hq2 hPrX64 hPrY64 hPrZ64
                with_reducible apply vkst_mc_aabb_group
                · intro hOut
                  have hF := hPBoxIff.1.mp hOut
                  rw [hF] at hLoopEq; simp only [Bool.not_false, ↓reduceIte] at hLoopEq
                  have s1 := vkst_march_word64Slots_of_tangentOutAt (fperm% hm2 : (VkstTangentOutAt
                    (pInfo + 64#64) _ ⋆ _) m2)
                  have s2 := vkst_word64Slots_of_ratPt3At (fperm% s1 : (VkstRatPt3At (pInfo +
                    784#64) _ ⋆ _) m2)
                  obtain ⟨okN, okS, hDone⟩ :=
                    hFinishStop vkstOk vkstStopBoundaryBox m2 (by decide) hLoopEq (fperm% s2)
                  exact vkst_mc_stop_store2 okN okS hDone
                · intro hIn
                  have hPrBox := hPBoxIff.2.mp hIn
                  rw [hPrBox] at hLoopEq
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLoopEq
                  with_reducible exact (vkst_march_post_newton_wp hNewt hDot hSaNe hSbNe hPtsNe
                    hInfoNw hPtsNw hSubInfoNe hSaRo hSbRo hRmR hDir64 hcap64 lDir lCap
                    hCfgVFull hStartBox hStepLt hStepCap hAccLen hltx64 hlty64 hltz64 hAccInv
                    hTanVecB (fperm% hm2) hLoopEq hFinalPost
                    (fun acc' ltx' lty' ltz' mNext hAL' hCL' hX' hY' hZ' hInv' hMem' hEq' =>
                      _ih (step + 1#64, ()) mNext
                        ⟨⟨by rw [hStep1]; omega, by rw [hStep1]; exact hCL', acc', ltx', lty', ltz',
                          by rw [hStep1]; exact hAL', hX', hY', hZ', hInv', hMem',
                          by
                            have hSub : cfg.maxSteps - (step + 1#64).toNat =
                                cfg.maxSteps - step.toNat - 1 := by rw [hStep1]; omega
                            rw [hSub, hStep1]; exact hEq'⟩, by dsimp only; rw [hStep1]; omega⟩))
        · rw [ite_eq_right hTrcOk]; intro m1 hm1
          change (VkstWord64Slots (pInfo + 64#64) 38 ⋆ _) m1 at hm1
          have hTrc64 : trc < 2 ^ 64 := by
            unfold vkstSsiTangentEval at hTanE; dsimp only at hTanE
            split at hTanE <;> (cases hTanE; decide)
          apply wp_join_group (ts := []) (P := fun () ml1 => m1 = ml1)
          · rintro _ ⟨⟩ _ rfl
            with_reducible apply vkst_mc_join0_head
            rw [ite_eq_left (Or.inl hTrcOk)] at hLoopEq; dsimp only at hLoopEq
            obtain ⟨okN, okS, hDone⟩ := hFinishStop vkstOk vkstStopSingular m1 (by decide) hLoopEq
              (fperm% hm1)
            exact vkst_mc_stop_store2 okN okS hDone
          · intro Js hJs
            with_reducible apply vkst_mc_cmp_vi_jnz
            · intro _; exact hJs () m1 rfl
            · intro hEq1B
              simp only [CmpOp.evalBits] at hEq1B
              have := congrArg BitVec.toNat (Decidable.of_not_not (of_decide_eq_false hEq1B))
              rw [vkst_bv64_ofNat_toNat hTrc64, show (1 : BitVec 64).toNat = 1 from rfl] at this
              exact absurd this hTrcOk
    · intro hStepGeB
      simp only [CmpOp.evalBits] at hStepGeB
      have hEnd : cfg.maxSteps - step.toNat = 0 := by
        have := of_decide_eq_false hStepGeB; rw [vkst_bv64_ofNat_toNat hms64] at this; omega
      rw [hEnd] at hLoopEq; dsimp only [vkstMarchLoop] at hLoopEq
      obtain ⟨okN, okS, hDone⟩ := hFinishStop vkstOk vkstStopMaxSteps ml (by decide) hLoopEq hMl
      exact vkst_mc_stop_store2 okN okS hDone

private theorem vkst_march_start_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    {pSa pSb pCfg pPts pInfo : BitVec 64} {R : Mem 64 → Prop} {mR : Mem 64}
    (hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hTan : Γ.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec)
    (hNewt : Γ.Has "brep_vkst_newton_project_step" vkstNewtonProjectStepSpec)
    (hDot : Γ.Has "brep_vkst_dot3_pos" vkstDot3PosSpec)
    (hPred : Γ.Has "brep_vkst_predict_step" vkstPredictStepSpec)
    (hSaNe : pSa ≠ 0#64) (hSbNe : pSb ≠ 0#64) (hCfgNe : pCfg ≠ 0#64) (hPtsNe : pPts ≠ 0#64)
    (hInfoNw : pInfo.toNat + 816 < 2 ^ 64) (hPtsNw : pPts.toNat + 32 * cfg.outCap < 2 ^ 64)
    (hSubInfoNe : ∀ off : Nat, off < 816 → pInfo + BitVec.ofNat 64 off ≠ 0#64)
    (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hCfgRo : VkstMarchCfgRoAt pCfg cfg mR) (hRmR : R mR)
    (hCapPos : 0 < cfg.outCap) (hCfgV : VkstMarchCfgValid sa sb cfg)
    (hStartBox : vkstInAabbQB cfg cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ = true)
    (hMem : (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ Eq mR) m)
    (hRestH : VkstHold (
      (¬ VkstMarchStartOk sa sb cfg ∧
        ∀ m', (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ R) m' →
          Q (6#64, ()) m') ∨
      (VkstMarchStartOk sa sb cfg ∧
        let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
        ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
          VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
          VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m'))) :
    wp Γ Q X (vkstMarchStartInitExpr pSa pSb pCfg pPts pInfo (BitVec.ofNat 64 cfg.pStart.q)
      (BitVec.ofInt 64 (cfg.xmin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.xmax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.ymin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.ymax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.zmin * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 (cfg.zmax * (cfg.pStart.q : Int)))
      (BitVec.ofInt 64 cfg.pStart.xQ) (BitVec.ofInt 64 cfg.pStart.yQ)
      (BitVec.ofInt 64 cfg.pStart.zQ)) m := by
  have hCfgVFull := hCfgV
  rcases hCfgV with ⟨hDirV, hhn1, hhn2, hhd1, hhd2, hXmnV, hYmnV, hZmnV, hXmxV, hYmxV, hZmxV,
    _, _, _, _, _, _, hsms2, hctsLe, htanLe, htad1, htad2, htbnLe, htbd1, htbd2,
    _, hni2, hSaV, hSbV, hq1, hq2, hqsA, hqsB⟩
  have hCfgRoFull := hCfgRo
  rcases hCfgRo with ⟨_, _, _, _, _, _, _, _, _, _, hsms64, hcts64, htan64, htad64, htbn64, htbd64,
    hni64, _,
    hStartRo, _, _, _, _, _, _, _, _, _, _, lSms, lCts, lTan, lTad, lTbn, lTbd, lNi, _⟩
  rcases hStartRo with ⟨hSx64, hSy64, hSz64, hSq64, lSx, lSy, lSz, lSq⟩
  have hStartRoFull : VkstRatPt3RoAt pCfg cfg.pStart mR :=
    ⟨hSx64, hSy64, hSz64, hSq64, lSx, lSy, lSz, lSq⟩
  have hLiftOf : ∀ {ml : Mem 64} {F : Mem 64 → Prop}, (Eq mR ⋆ F) ml →
      ∀ {t a v}, loadVal mR t a = some v → loadVal ml t a = some v :=
    fun {_ _} hml {_ _ _} hld => loadVal_frame hml hld
  have hFail6 : ∀ (mX : Mem 64), ¬ VkstMarchStartOk sa sb cfg →
      (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ Eq mR) mX →
      Q (6#64, ()) mX := fun mX hNot hmX => by
    have hF := hRestH.val.elim (fun h => h.2) (fun h => absurd h.1 hNot)
    apply hF; obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp (fperm% hmX : (_ ⋆ Eq mR) mX)
    have := sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩; fperm this
  have hOffI : ∀ a b : BitVec 64, pInfo + a + b = pInfo + (a + b) := fun a b => BitVec.add_assoc ..
  have hStartSc := vkst_march_inScaled_of_aabb hXmnV hYmnV hZmnV hXmxV hYmxV hZmxV hStartBox
  have hStartVa : VkstSurfEvalQValid sa cfg.pStart :=
    ⟨hSaV, hq1, hq2, hqsA, hStartSc.1, hStartSc.2.1, hStartSc.2.2⟩
  have hStartVb : VkstSurfEvalQValid sb cfg.pStart :=
    ⟨hSbV, hq1, hq2, hqsB, hStartSc.1, hStartSc.2.1, hStartSc.2.2⟩
  have hSplit102 : (VkstRatPt3Slots pPts cfg.outCap ⋆
      VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
      VkstWord64Slots (pInfo + 16#64) 1 ⋆ VkstWord64Slots (pInfo + 24#64) 1 ⋆
      VkstWord64Slots (pInfo + 32#64) 1 ⋆ VkstWord64Slots (pInfo + 40#64) 1 ⋆
      VkstWord64Slots (pInfo + 48#64) 1 ⋆ VkstWord64Slots (pInfo + 56#64) 1 ⋆
      VkstWord64Slots (pInfo + 64#64) 38 ⋆ VkstWord64Slots (pInfo + 368#64) 6 ⋆
      VkstWord64Slots (pInfo + 416#64) 12 ⋆ VkstWord64Slots (pInfo + 512#64) 12 ⋆
      VkstWord64Slots (pInfo + 608#64) 12 ⋆ VkstWord64Slots (pInfo + 704#64) 10 ⋆
      VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) m := by
    rw [vkst_march_out_split102 pInfo, vkst_march_nout_split46 (pInfo + 416#64)] at hMem
    simp only [BitVec.add_assoc] at hMem; fperm hMem
  with_reducible apply vkst_mc_add_vi
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
  have hNnA : ¬ (pSa = 0#64 ∨ pCfg = 0#64 ∨ pInfo + 512 = 0#64) := by
    rintro (h | h | h); exact hSaNe h; exact hCfgNe h; exact hSubInfoNe 512 (by decide) h
  rw [ite_eq_right hNnA]
  obtain ⟨mGa, mRGa, huGa, hdjGa, hGaSl, hRGa⟩ :=
    sep_iff.mp (fperm% hSplit102 : (VkstWord64Slots (pInfo + 512#64) 12 ⋆ _) m)
  have hGaSl' := sep_iff.mpr ⟨mGa, mRGa, huGa, hdjGa, hGaSl, rfl⟩
  rw [← show (512 : BitVec 64) = 512#64 from rfl] at hGaSl'
  refine ⟨sa, cfg.pStart, _, mRGa, hRGa,
    vkst_surfRoAt_frame (fperm% hRGa : (Eq mR ⋆ _) mRGa) hSaRo,
    vkst_ratPt3RoAt_frame (fperm% hRGa : (Eq mR ⋆ _) mRGa) hStartRoFull,
    hGaSl', Or.inl ⟨hStartVa, fun m1 hm1 => ?_⟩⟩
  change (VkstSurfGradOutAt (pInfo + 512#64) _ ⋆ _) m1 at hm1
  with_reducible apply vkst_mc_cmp_vi_jnz (fun h => absurd h (by decide)); intro _
  with_reducible apply vkst_mc_add_vi
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, vkstEvalSurfGradQSpec]
  have hNnB : ¬ (pSb = 0#64 ∨ pCfg = 0#64 ∨ pInfo + 608 = 0#64) := by
    rintro (h | h | h); exact hSbNe h; exact hCfgNe h; exact hSubInfoNe 608 (by decide) h
  rw [ite_eq_right hNnB]
  obtain ⟨mGb, mRGb, huGb, hdjGb, hGbSl, hRGb⟩ :=
    sep_iff.mp (fperm% hm1 : (VkstWord64Slots (pInfo + 608#64) 12 ⋆ _) m1)
  have hGbSl' := sep_iff.mpr ⟨mGb, mRGb, huGb, hdjGb, hGbSl, rfl⟩
  rw [← show (608 : BitVec 64) = 608#64 from rfl] at hGbSl'
  refine ⟨sb, cfg.pStart, _, mRGb, hRGb,
    vkst_surfRoAt_frame (fperm% hRGb : (Eq mR ⋆ _) mRGb) hSbRo,
    vkst_ratPt3RoAt_frame (fperm% hRGb : (Eq mR ⋆ _) mRGb) hStartRoFull,
    hGbSl', Or.inl ⟨hStartVb, fun m2 hm2 => ?_⟩⟩
  change (VkstSurfGradOutAt (pInfo + 608#64) _ ⋆ _) m2 at hm2
  with_reducible apply vkst_mc_cmp_vi_jnz (fun h => absurd h (by decide)); intro _
  have hBndA := vkst_eval_surf_grad_bounds hStartVa; dsimp only at hBndA
  have hBndB := vkst_eval_surf_grad_bounds hStartVb; dsimp only at hBndB
  have hqAEq : (vkstEvalSurfGradOut sa cfg.pStart).qScale = vkcbQScale sa.kind cfg.pStart.q := by
    unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sa cfg.pStart with ⟨_, _, _⟩; rfl
  have hqBEq : (vkstEvalSurfGradOut sb cfg.pStart).qScale = vkcbQScale sb.kind cfg.pStart.q := by
    unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sb cfg.pStart with ⟨_, _, _⟩; rfl
  have hA2Ro : VkstI128RoAt (pInfo + 512) (vkstEvalSurfGradOut sa cfg.pStart).val m2 ∧
      loadVal m2 i64 (pInfo + 584#64) = some (BitVec.ofNat 64 (vkcbQScale sa.kind cfg.pStart.q)) :=
        by
    obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, hC⟩, _⟩ :=
      sep_iff.mp (fperm% hm2 : (VkstSurfGradOutAt (pInfo + 512#64) _ ⋆ _) m2)
    have h0 : (_ ⋆ fun _ => True) m2 := sep_iff.mpr ⟨ma, mb, hu, hdj, hC, trivial⟩
    have hLd := loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 512#64 + 72#64) _ ⋆ _) m2)
    rw [hOffI, hqAEq] at hLd
    exact ⟨vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (pInfo + 512#64) _ ⋆ _) m2), hLd⟩
  have hB2Ro : VkstI128RoAt (pInfo + 608) (vkstEvalSurfGradOut sb cfg.pStart).val m2 ∧
      loadVal m2 i64 (pInfo + 680#64) = some (BitVec.ofNat 64 (vkcbQScale sb.kind cfg.pStart.q)) :=
        by
    obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, hC⟩, _⟩ :=
      sep_iff.mp (fperm% hm2 : (VkstSurfGradOutAt (pInfo + 608#64) _ ⋆ _) m2)
    have h0 : (_ ⋆ fun _ => True) m2 := sep_iff.mpr ⟨ma, mb, hu, hdj, hC, trivial⟩
    have hLd := loadVal_cell64 (fperm% h0 : (cell64 (pInfo + 608#64 + 72#64) _ ⋆ _) m2)
    rw [hOffI, hqBEq] at hLd
    exact ⟨vkst_i128RoAt_of_i128At (fperm% h0 : (VkstI128At (pInfo + 608#64) _ ⋆ _) m2), hLd⟩
  have hqsAB := vkst_mc_qscale_bnd hq1 hq2 hSaV.2.1
  have hqsBB := vkst_mc_qscale_bnd hq1 hq2 hSbV.2.1
  have hvFa : vkabI128Val (vkstEvalSurfGradOut sa cfg.pStart).val =
      vkcbSurfEvalRawQ sa cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ cfg.pStart.q := by
    have : (vkstEvalSurfGradOut sa cfg.pStart).val =
        vkabI128OfInt (vkcbSurfEvalRawQ sa cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ
          cfg.pStart.q) := by
      unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sa cfg.pStart with ⟨_, _, _⟩; rfl
    rw [this]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
  have hvFb : vkabI128Val (vkstEvalSurfGradOut sb cfg.pStart).val =
      vkcbSurfEvalRawQ sb cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ cfg.pStart.q := by
    have : (vkstEvalSurfGradOut sb cfg.pStart).val =
        vkabI128OfInt (vkcbSurfEvalRawQ sb cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ
          cfg.pStart.q) := by
      unfold vkstEvalSurfGradOut; rcases vkstSurfGradRawQ sb cfg.pStart with ⟨_, _, _⟩; rfl
    rw [this]; exact vkst_i128_val_ofInt ⟨by omega, by omega⟩
  have hM2Back : (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ Eq mR) m2 := by
    have s1 := vkst_word64Slots_of_surfGradOutAt (fperm% hm2 : (VkstSurfGradOutAt (pInfo +
      512#64) _ ⋆ _) m2)
    have s2 := vkst_word64Slots_of_surfGradOutAt (fperm% s1 : (VkstSurfGradOutAt (pInfo +
      608#64) _ ⋆ _) m2)
    rw [vkst_march_out_split102 pInfo, vkst_march_nout_split46 (pInfo + 416#64)]
    simp only [BitVec.add_assoc]; fperm s2
  with_reducible apply vkst_mc_add_vi
  with_reducible apply vkst_mc_load64_off hA2Ro.2
  with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% hm2 : (Eq mR ⋆ _) m2) lTan)
  with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% hm2 : (Eq mR ⋆ _) m2) lTad)
  apply wp_call_of_spec; apply hTol; dsimp only [vals, Arg.val, vkstI128AbsLeTolSpec]
  rw [vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat htan64, vkst_bv64_ofNat_toNat htad64]
  refine ⟨(vkstEvalSurfGradOut sa cfg.pStart).val, hA2Ro.1, by rw [hvFa]; omega,
    by rw [hvFa]; omega,
    hqsAB.1, hqsAB.2, htanLe, htad1, htad2, ?_⟩
  rw [hvFa]
  generalize hOkAE : vkstAbsLeTolB (vkcbSurfEvalRawQ sa cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ
    cfg.pStart.q)
    (vkcbQScale sa.kind cfg.pStart.q) cfg.tolANum cfg.tolADen = okA
  with_reducible apply vkst_mc_cmp_vi_jnz
  · intro hA0
    have hAF : okA = false := by cases okA; rfl; exact absurd hA0 (by decide)
    exact vkst_mc_ret_imm (hFail6 m2 (fun h => by
      have := h.2.1; rw [hOkAE, hAF] at this; exact Bool.noConfusion this) hM2Back)
  · intro hA1
    have hAT : okA = true := by cases okA; exact absurd hA1 (by decide); rfl
    with_reducible apply vkst_mc_add_vi
    with_reducible apply vkst_mc_load64_off hB2Ro.2
    with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% hm2 : (Eq mR ⋆ _) m2) lTbn)
    with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% hm2 : (Eq mR ⋆ _) m2) lTbd)
    apply wp_call_of_spec; apply hTol; dsimp only [vals, Arg.val, vkstI128AbsLeTolSpec]
    rw [vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat htbn64,
      vkst_bv64_ofNat_toNat htbd64]
    refine ⟨(vkstEvalSurfGradOut sb cfg.pStart).val, hB2Ro.1, by rw [hvFb]; omega,
      by rw [hvFb]; omega,
      hqsBB.1, hqsBB.2, htbnLe, htbd1, htbd2, ?_⟩
    rw [hvFb]
    generalize hOkBE : vkstAbsLeTolB (vkcbSurfEvalRawQ sb cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ
      cfg.pStart.q)
      (vkcbQScale sb.kind cfg.pStart.q) cfg.tolBNum cfg.tolBDen = okB
    with_reducible apply vkst_mc_cmp_vi_jnz
    · intro hB0
      have hBF : okB = false := by cases okB; rfl; exact absurd hB0 (by decide)
      exact vkst_mc_ret_imm (hFail6 m2 (fun h => by
        have := h.2.2; rw [hOkBE, hBF] at this; exact Bool.noConfusion this) hM2Back)
    · intro hB1
      have hBT : okB = true := by cases okB; exact absurd hB1 (by decide); rfl
      have hStartOk : VkstMarchStartOk sa sb cfg :=
        ⟨hStartBox, by rw [hOkAE, hAT], by rw [hOkBE, hBT]⟩
      have hFinalPost : VkstHold (let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
          ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
            VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
            VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m') :=
        ⟨hRestH.val.elim (fun h => absurd hStartOk h.1) (fun h => h.2)⟩
      have hM2Flat : (VkstRatPt3ArrayAt pPts [] ⋆
          VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * ([] : List VkstRatPt3Model).length))
            (cfg.outCap - ([] : List VkstRatPt3Model).length) ⋆
          VkstWord64Slots pInfo 1 ⋆ VkstWord64Slots (pInfo + 8#64) 1 ⋆
          VkstWord64Slots (pInfo + 16#64) 1 ⋆ VkstWord64Slots (pInfo + 24#64) 1 ⋆
          VkstWord64Slots (pInfo + 32#64) 1 ⋆ VkstWord64Slots (pInfo + 40#64) 1 ⋆
          VkstWord64Slots (pInfo + 48#64) 1 ⋆ VkstWord64Slots (pInfo + 56#64) 1 ⋆
          VkstWord64Slots (pInfo + 64#64) 38 ⋆
          VkstWord64Slots (pInfo + 368#64) 1 ⋆ VkstWord64Slots (pInfo + 376#64) 1 ⋆
          VkstWord64Slots (pInfo + 384#64) 1 ⋆ VkstWord64Slots (pInfo + 392#64) 1 ⋆
          VkstWord64Slots (pInfo + 400#64) 1 ⋆ VkstWord64Slots (pInfo + 408#64) 1 ⋆
          VkstWord64Slots (pInfo + 416#64) 46 ⋆ VkstWord64Slots (pInfo + 784#64) 4 ⋆ Eq mR) m2 := by
        have h6 : VkstWord64Slots (pInfo + 368#64) 6 =
            (VkstWord64Slots (pInfo + 368#64) 1 ⋆ VkstWord64Slots (pInfo + 376#64) 1 ⋆
             VkstWord64Slots (pInfo + 384#64) 1 ⋆ VkstWord64Slots (pInfo + 392#64) 1 ⋆
             VkstWord64Slots (pInfo + 400#64) 1 ⋆ VkstWord64Slots (pInfo + 408#64) 1) := by
          have b1 := vkst_word64Slots_append (pInfo + 368#64) 1 5
          have b2 := vkst_word64Slots_append (pInfo + 376#64) 1 4
          have b3 := vkst_word64Slots_append (pInfo + 384#64) 1 3
          have b4 := vkst_word64Slots_append (pInfo + 392#64) 1 2
          have b5 := vkst_word64Slots_append (pInfo + 400#64) 1 1
          simp only [BitVec.add_assoc] at b1 b2 b3 b4 b5
          change VkstWord64Slots (pInfo + 368#64) 6 = (VkstWord64Slots (pInfo + 368#64) 1 ⋆
            VkstWord64Slots (pInfo + 376#64) 5) at b1
          change VkstWord64Slots (pInfo + 376#64) 5 = (VkstWord64Slots (pInfo + 376#64) 1 ⋆
            VkstWord64Slots (pInfo + 384#64) 4) at b2
          change VkstWord64Slots (pInfo + 384#64) 4 = (VkstWord64Slots (pInfo + 384#64) 1 ⋆
            VkstWord64Slots (pInfo + 392#64) 3) at b3
          change VkstWord64Slots (pInfo + 392#64) 3 = (VkstWord64Slots (pInfo + 392#64) 1 ⋆
            VkstWord64Slots (pInfo + 400#64) 2) at b4
          change VkstWord64Slots (pInfo + 400#64) 2 = (VkstWord64Slots (pInfo + 400#64) 1 ⋆
            VkstWord64Slots (pInfo + 408#64) 1) at b5
          rw [b1, b2, b3, b4, b5]; funext mx
          exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
        rw [vkst_march_out_split102 pInfo, h6] at hM2Back
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, VkstRatPt3ArrayAt]
        fperm hM2Back
      obtain ⟨okP0, okP1, okP2, okP3, mp4⟩ :=
        vkst_march_store_pt_one pPts [] cfg.outCap cfg.pStart _ m2
        (by simpa using hCapPos) hSx64 hSy64 hSz64 hSq64 (fperm% hM2Flat)
      simp only [List.nil_append, List.length_nil, List.length_singleton, Nat.mul_zero,
        BitVec.add_zero, Nat.mul_one] at okP0 okP1 okP2 okP3 mp4
      obtain ⟨okC0, mc0⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.pStart.q) (fperm% mp4 :
        (VkstWord64Slots (pInfo + 368#64) 1 ⋆ _) _)
      obtain ⟨okC1, mc1⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.tolANum) (fperm% mc0 :
        (VkstWord64Slots (pInfo + 376#64) 1 ⋆ _) _)
      obtain ⟨okC2, mc2⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.tolADen) (fperm% mc1 :
        (VkstWord64Slots (pInfo + 384#64) 1 ⋆ _) _)
      obtain ⟨okC3, mc3⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.tolBNum) (fperm% mc2 :
        (VkstWord64Slots (pInfo + 392#64) 1 ⋆ _) _)
      obtain ⟨okC4, mc4⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.tolBDen) (fperm% mc3 :
        (VkstWord64Slots (pInfo + 400#64) 1 ⋆ _) _)
      obtain ⟨okC5, mc5⟩ := vkst_word64Slots_one_store (BitVec.ofNat 64 cfg.newtonIters) (fperm%
        mc4 : (VkstWord64Slots (pInfo + 408#64) 1 ⋆ _) _)
      obtain ⟨okL0, ml0⟩ := vkst_word64Slots_one_store 0#64 (fperm% mc5 : (VkstWord64Slots (pInfo +
        16#64) 1 ⋆ _) _)
      obtain ⟨okL1, ml1⟩ := vkst_word64Slots_one_store 0#64 (fperm% ml0 : (VkstWord64Slots (pInfo +
        24#64) 1 ⋆ _) _)
      obtain ⟨okL2, ml2⟩ := vkst_word64Slots_one_store 0#64 (fperm% ml1 : (VkstWord64Slots (pInfo +
        32#64) 1 ⋆ _) _)
      obtain ⟨okL3, ml3⟩ := vkst_word64Slots_one_store 0#64 (fperm% ml2 : (VkstWord64Slots (pInfo +
        40#64) 1 ⋆ _) _)
      obtain ⟨okL4, ml4⟩ := vkst_word64Slots_one_store 0#64 (fperm% ml3 : (VkstWord64Slots (pInfo +
        48#64) 1 ⋆ _) _)
      obtain ⟨okL5, ml5⟩ := vkst_word64Slots_one_store 0#64 (fperm% ml4 : (VkstWord64Slots (pInfo +
        56#64) 1 ⋆ _) _)
      have hP0z : pPts + (0 : BitVec 64) * (32 : BitVec 64) = pPts := by simp
      with_reducible apply vkst_mc_mul_ii; with_reducible apply vkst_mc_add_vv; rw [hP0z]
      with_reducible apply vkst_mc_store64_0 okP0
      with_reducible apply vkst_mc_mul_ii; with_reducible apply vkst_mc_add_vv; rw [hP0z]
      with_reducible apply vkst_mc_store64_off okP1
      with_reducible apply vkst_mc_mul_ii; with_reducible apply vkst_mc_add_vv; rw [hP0z]
      with_reducible apply vkst_mc_store64_off okP2
      with_reducible apply vkst_mc_mul_ii; with_reducible apply vkst_mc_add_vv; rw [hP0z]
      with_reducible apply vkst_mc_store64_off okP3
      with_reducible apply vkst_mc_store64_off okC0
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% mc0 : (Eq mR ⋆ _) _) lTan)
      with_reducible apply vkst_mc_store64_off okC1
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% mc1 : (Eq mR ⋆ _) _) lTad)
      with_reducible apply vkst_mc_store64_off okC2
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% mc2 : (Eq mR ⋆ _) _) lTbn)
      with_reducible apply vkst_mc_store64_off okC3
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% mc3 : (Eq mR ⋆ _) _) lTbd)
      with_reducible apply vkst_mc_store64_off okC4
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% mc4 : (Eq mR ⋆ _) _) lNi)
      with_reducible apply vkst_mc_store64_off okC5
      with_reducible apply vkst_mc_store64_off_imm okL0
      with_reducible apply vkst_mc_store64_off_imm okL1
      with_reducible apply vkst_mc_store64_off_imm okL2
      with_reducible apply vkst_mc_store64_off_imm okL3
      with_reducible apply vkst_mc_store64_off_imm okL4
      with_reducible apply vkst_mc_store64_off_imm okL5
      with_reducible apply vkst_mc_mul_vv
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% ml5 : (Eq mR ⋆ _) _) lSms)
      with_reducible apply vkst_mc_mul_vv
      with_reducible apply vkst_mc_load64_off (hLiftOf (fperm% ml5 : (Eq mR ⋆ _) _) lCts)
      with_reducible apply vkst_mc_mul_vv
      have hqqBv : BitVec.ofNat 64 cfg.pStart.q * BitVec.ofNat 64 cfg.pStart.q =
          BitVec.ofNat 64 (cfg.pStart.q * cfg.pStart.q) := by
        apply BitVec.eq_of_toNat_eq; unfold vkstMaxQ at hq2
        have hqq := Nat.mul_le_mul hq2 hq2
        rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega),
          vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hStepLimBv : BitVec.ofNat 64 cfg.stepMaxSq * BitVec.ofNat 64 (cfg.pStart.q *
        cfg.pStart.q) =
          BitVec.ofNat 64 (cfg.stepMaxSq * (cfg.pStart.q * cfg.pStart.q)) := by
        apply BitVec.eq_of_toNat_eq; unfold vkstMaxStepSq at hsms2; unfold vkstMaxQ at hq2
        have hqq := Nat.mul_le_mul hq2 hq2; have h1 := Nat.mul_le_mul hsms2 hqq
        rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega),
          vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hCloseLimBv : BitVec.ofNat 64 cfg.closeTolSq * BitVec.ofNat 64 (cfg.pStart.q *
        cfg.pStart.q) =
          BitVec.ofNat 64 (cfg.closeTolSq * (cfg.pStart.q * cfg.pStart.q)) := by
        apply BitVec.eq_of_toNat_eq; unfold vkstMaxStepSq at hctsLe; unfold vkstMaxQ at hq2
        have hqq := Nat.mul_le_mul hq2 hq2; have h1 := Nat.mul_le_mul hctsLe hqq
        rw [BitVec.toNat_mul, vkst_bv64_ofNat_toNat (by omega), vkst_bv64_ofNat_toNat (by omega),
          vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hqqBv, hStepLimBv, hCloseLimBv]
      with_reducible exact (vkst_march_loop_wp hTan hNewt hDot hPred hSaNe hSbNe hPtsNe
        hInfoNw hPtsNw hSubInfoNe hSaRo hSbRo hCfgRoFull hRmR hCapPos hCfgVFull hStartBox
        (by fperm ml5) hFinalPost)

private theorem vkst_march_u64_le_of_not_ugt {v lim : Nat} (hv64 : v < 2 ^ 64)
    (hLim64 : lim < 2 ^ 64)
    (h : (Arg.var (liftCmp (fun {_} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (Arg.var (BitVec.ofNat 64 v)).val (Arg.imm (BitVec.ofNat 64 lim)).val, ()).1).val = false) :
    v ≤ lim := by
  have h1 := of_decide_eq_false h; dsimp only [Arg.val] at h1
  rw [vkst_bv64_ofNat_toNat hv64, vkst_bv64_ofNat_toNat hLim64] at h1; omega

private theorem vkst_march_u64_pos_of_not_eq0 {v : Nat}
    (h : (Arg.var (liftCmp (fun {_} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64
      (Arg.var (BitVec.ofNat 64 v)).val (Arg.imm 0).val, ()).1).val = false) :
    1 ≤ v := by
  have : v ≠ 0 := fun h0 => of_decide_eq_false h (by rw [h0]; rfl); omega

/-- 17. `brep_vkst_march_ssi_segment` [EXPORT]: bounded certified SSI curve marcher WP. -/
public theorem vkst_march_ssi_segment_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkst_check_surf" vkstCheckSurfSpec)
    (hTol : Γ.Has "brep_vkst_i128_abs_le_tol" vkstI128AbsLeTolSpec)
    (hEval : Γ.Has "brep_vkst_eval_surf_grad_q" vkstEvalSurfGradQSpec)
    (hTan : Γ.Has "brep_vkst_ssi_tangent_q" vkstSsiTangentQSpec)
    (hNewt : Γ.Has "brep_vkst_newton_project_step" vkstNewtonProjectStepSpec)
    (hDot : Γ.Has "brep_vkst_dot3_pos" vkstDot3PosSpec)
    (hPred : Γ.Has "brep_vkst_predict_step" vkstPredictStepSpec) :
    ∀ xs m Q X, vkstMarchSsiSegmentSpec xs m Q X →
      Func.wp Γ brep_vkst_march_ssi_segment.body xs m Q X := by
  dsimp [brep_vkst_march_ssi_segment, vkstMarchSsiSegmentSpec]
  rintro ⟨pSa, pSb, pCfg, pPts, pInfo, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pSa = 0#64 ∨ pSb = 0#64 ∨ pCfg = 0#64 ∨ pPts = 0#64 ∨ pInfo = 0#64
  · rw [ite_eq_left hNull] at hPre
    by_cases h1 : pSa = 0#64
    · subst h1; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
    · refine ⟨fun hc => absurd (of_decide_eq_true hc) h1, fun _ => ?_⟩
      by_cases h2 : pSb = 0#64
      · subst h2; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
      · refine ⟨fun hc => absurd (of_decide_eq_true hc) h2, fun _ => ?_⟩
        by_cases h3 : pCfg = 0#64
        · subst h3; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
        · refine ⟨fun hc => absurd (of_decide_eq_true hc) h3, fun _ => ?_⟩
          by_cases h4 : pPts = 0#64
          · subst h4; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
          · refine ⟨fun hc => absurd (of_decide_eq_true hc) h4, fun _ => ?_⟩
            have h5 : pInfo = 0#64 := by
              rcases hNull with h | h | h | h | h
              · exact absurd h h1
              · exact absurd h h2
              · exact absurd h h3
              · exact absurd h h4
              · exact h
            subst h5; exact ⟨fun _ => hPre, fun hc => absurd rfl (of_decide_eq_false hc)⟩
  · rw [ite_eq_right hNull] at hPre
    have hSaNe : pSa ≠ 0#64 := fun h => hNull (Or.inl h)
    have hSbNe : pSb ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hCfgNe : pCfg ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hPtsNe : pPts ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hInfoNe : pInfo ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨sa, sb, cfg, R, mR, hRmR, hInfoNw, hPtsNw, hCfgNw, hSaRo, hSbRo, hCfgRo, hMem, hRest⟩ :=
      hPre
    dsimp only at hInfoNw hPtsNw hCfgNw hSaRo hSbRo hCfgRo hMem hRest
    have hLiftM : ∀ {t a v}, loadVal mR t a = some v → loadVal m t a = some v := fun hld =>
      loadVal_frame (fperm% hMem : (Eq mR ⋆ _) m) hld
    have hSaM := vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ _) m) hSaRo
    have hSbM := vkst_surfRoAt_frame (fperm% hMem : (Eq mR ⋆ _) m) hSbRo
    have hCfgRoFull := hCfgRo
    rcases hCfgRo with ⟨hDir64, hhn64, hhd64, hXmn64, hYmn64, hZmn64, hXmx64, hYmx64, hZmx64,
      hms64, hsms64, hcts64, htan64, htad64, htbn64, htbd64, hni64, hcap64,
      hStartRo, lDir, lHn, lHd, lXmn, lYmn, lZmn, lXmx, lYmx, lZmx,
      lMs, lSms, lCts, lTan, lTad, lTbn, lTbd, lNi, lCap⟩
    have hhnN := vkst_bv64_ofNat_toNat hhn64; have hhdN := vkst_bv64_ofNat_toNat hhd64
    have hmsN := vkst_bv64_ofNat_toNat hms64; have hsmsN := vkst_bv64_ofNat_toNat hsms64
    have hctsN := vkst_bv64_ofNat_toNat hcts64; have htanN := vkst_bv64_ofNat_toNat htan64
    have htadN := vkst_bv64_ofNat_toNat htad64; have htbnN := vkst_bv64_ofNat_toNat htbn64
    have htbdN := vkst_bv64_ofNat_toNat htbd64; have hniN := vkst_bv64_ofNat_toNat hni64
    have hcapN := vkst_bv64_ofNat_toNat hcap64
    have hCoordFail := @vkst_march_coord_fail
    have hCoordOk := @vkst_march_coord_ok
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hSaNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hSbNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hCfgNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hPtsNe, fun _ => ?_⟩
    refine ⟨fun hc => absurd (of_decide_eq_true hc) hInfoNe, fun _ => ?_⟩
    refine ⟨_, hLiftM lCap, ?_⟩
    refine ⟨fun hc => by
      have h0 : cfg.outCap = 0 := by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hcapN, show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
      rw [ite_eq_left h0] at hRest; exact hRest, fun hCapNe0 => ?_⟩
    have hCapPos : 0 < cfg.outCap := by
      have : cfg.outCap ≠ 0 := fun h0 => of_decide_eq_false hCapNe0 (by rw [h0]; rfl); omega
    rw [ite_eq_right (by omega : ¬ cfg.outCap = 0)] at hRest
    have hHold : VkstHold (
        (¬ VkstMarchCfgValid sa sb cfg ∧ Q (3#64, ()) m) ∨
        (VkstMarchCfgValid sa sb cfg ∧ ¬ VkstMarchStartOk sa sb cfg ∧
          ∀ m', (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ R) m' →
            Q (6#64, ()) m') ∨
        (VkstMarchCfgValid sa sb cfg ∧ VkstMarchStartOk sa sb cfg ∧
          let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
          ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
            VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
            VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m')) := ⟨hRest⟩
    clear hRest
    have hFail3 : VkstHold (¬ VkstMarchCfgValid sa sb cfg → Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val.elim (fun h => h.2) (fun h => h.elim (fun h => absurd h.1 hN) (fun h =>
        absurd h.1 hN))⟩
    apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧ (cfg.dirSgn = 1 ∨ cfg.dirSgn = -1))
    · rintro _ ⟨⟩ _ ⟨rfl, hDirV⟩
      with_reducible apply vkst_mc_join0_head
      refine ⟨_, hLiftM lHn, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hhnN, show (0 : BitVec 64).toNat = 0 from rfl] at this; have := h.2.1
        omega, fun hhnNe => ?_⟩
      refine ⟨_, hLiftM lHn, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hhnN, show (65536 : BitVec 64).toNat = 65536 from rfl] at hgt
        have := h.2.2.1; unfold vkstMaxH at this; omega, fun hhnLe => ?_⟩
      refine ⟨_, hLiftM lHd, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hhdN, show (0 : BitVec 64).toNat = 0 from rfl] at this; have := h.2.2.2.1
        omega, fun hhdNe => ?_⟩
      refine ⟨_, hLiftM lHd, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hhdN, show (65536 : BitVec 64).toNat = 65536 from rfl] at hgt
        have := h.2.2.2.2.1; unfold vkstMaxH at this; omega, fun hhdLe => ?_⟩
      refine ⟨_, hLiftM lXmn, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => hCoordFail hXmn64 (by
        have := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at this; exact this)
        h.2.2.2.2.2.1, fun hXmnB => ?_⟩
      refine ⟨_, hLiftM lYmn, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => hCoordFail hYmn64 (by
        have := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at this; exact this)
        h.2.2.2.2.2.2.1, fun hYmnB => ?_⟩
      refine ⟨_, hLiftM lZmn, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => hCoordFail hZmn64 (by
        have := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at this; exact this)
        h.2.2.2.2.2.2.2.1, fun hZmnB => ?_⟩
      refine ⟨_, hLiftM lXmx, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => hCoordFail hXmx64 (by
        have := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at this; exact this)
        h.2.2.2.2.2.2.2.2.1, fun hXmxB => ?_⟩
      refine ⟨_, hLiftM lYmx, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => hCoordFail hYmx64 (by
        have := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at this; exact this)
        h.2.2.2.2.2.2.2.2.2.1, fun hYmxB => ?_⟩
      refine ⟨_, hLiftM lZmx, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => hCoordFail hZmx64 (by
        have := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at this; exact this)
        h.2.2.2.2.2.2.2.2.2.2.1, fun hZmxB => ?_⟩
      refine ⟨_, hLiftM lXmn, _, hLiftM lXmx, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := (vkst_bv64_slt_iff hXmx64 hXmn64).mp
          (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc; exact hc)
        have := h.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun hXleB => ?_⟩
      refine ⟨_, hLiftM lYmn, _, hLiftM lYmx, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := (vkst_bv64_slt_iff hYmx64 hYmn64).mp
          (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc; exact hc)
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun hYleB => ?_⟩
      refine ⟨_, hLiftM lZmn, _, hLiftM lZmx, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := (vkst_bv64_slt_iff hZmx64 hZmn64).mp
          (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hc; exact hc)
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun hZleB => ?_⟩
      refine ⟨_, hLiftM lMs, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hmsN, show (0 : BitVec 64).toNat = 0 from rfl] at this
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun hmsNe => ?_⟩
      refine ⟨_, hLiftM lMs, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hmsN, show (256 : BitVec 64).toNat = 256 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxSteps at this
        omega, fun hmsLe => ?_⟩
      refine ⟨_, hLiftM lSms, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hsmsN, show (0 : BitVec 64).toNat = 0 from rfl] at this
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun hsmsNe => ?_⟩
      refine ⟨_, hLiftM lSms, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hsmsN, show (1073741824 : BitVec 64).toNat = 1073741824 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxStepSq at this
        omega, fun hsmsLe => ?_⟩
      refine ⟨_, hLiftM lCts, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hctsN, show (1073741824 : BitVec 64).toNat = 1073741824 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxStepSq at this
        omega, fun hctsLeB => ?_⟩
      refine ⟨_, hLiftM lTan, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [htanN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxTol at this
        omega, fun htanLeB => ?_⟩
      refine ⟨_, hLiftM lTad, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [htadN, show (0 : BitVec 64).toNat = 0 from rfl] at this
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun htadNe => ?_⟩
      refine ⟨_, hLiftM lTad, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [htadN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxTol at this
        omega, fun htadLeB => ?_⟩
      refine ⟨_, hLiftM lTbn, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [htbnN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxTol at this
        omega, fun htbnLeB => ?_⟩
      refine ⟨_, hLiftM lTbd, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [htbdN, show (0 : BitVec 64).toNat = 0 from rfl] at this
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun htbdNe => ?_⟩
      refine ⟨_, hLiftM lTbd, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [htbdN, show (1048576 : BitVec 64).toNat = 1048576 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkstMaxTol at this
        omega, fun htbdLeB => ?_⟩
      refine ⟨_, hLiftM lNi, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hniN, show (0 : BitVec 64).toNat = 0 from rfl] at this
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega, fun hniNe => ?_⟩
      refine ⟨_, hLiftM lNi, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hniN, show (8 : BitVec 64).toNat = 8 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        unfold vkstMaxNewtonIters at this; omega, fun hniLe => ?_⟩
      refine vkst_mc_call_check_surf hChk hSaNe hSaM fun rcA hIffA => ?_
      refine ⟨fun hNeA => hFail3.val fun h => of_decide_eq_true hNeA (hIffA.mpr
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), fun hEqA => ?_⟩
      have hSaV : VkabSurfValid sa := hIffA.mp (Decidable.of_not_not (of_decide_eq_false hEqA))
      refine vkst_mc_call_check_surf hChk hSbNe hSbM fun rcB hIffB => ?_
      refine ⟨fun hNeB => hFail3.val fun h => of_decide_eq_true hNeB (hIffB.mpr
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1), fun hEqB => ?_⟩
      have hSbV : VkabSurfValid sb := hIffB.mp (Decidable.of_not_not (of_decide_eq_false hEqB))
      have hqN := vkst_bv64_ofNat_toNat hStartRo.2.2.2.1
      have hscA := vkst_bv64_ofNat_toNat hSaRo.1.2.2.1
      have hscB := vkst_bv64_ofNat_toNat hSbRo.1.2.2.1
      refine ⟨_, hLiftM hStartRo.2.2.2.2.2.2.2, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have := congrArg BitVec.toNat (of_decide_eq_true hc); dsimp only [Arg.val] at this
        rw [hqN, show (0 : BitVec 64).toNat = 0 from rfl] at this
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        omega, fun hqNe => ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val] at hgt
        rw [hqN, show (256 : BitVec 64).toNat = 256 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        unfold vkstMaxQ at this; omega, fun hqLe => ?_⟩
      have hq1 : 1 ≤ cfg.pStart.q := vkst_march_u64_pos_of_not_eq0 hqNe
      have hq2 : cfg.pStart.q ≤ vkstMaxQ :=
        vkst_march_u64_le_of_not_ugt hStartRo.2.2.2.1 (by decide) hqLe
      refine ⟨_, hLiftM hSaRo.2.2.2.1, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at hgt
        rw [BitVec.toNat_mul, hqN, hscA,
          Nat.mod_eq_of_lt (by
            have hsc := hSaV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hq2
            have := Nat.mul_le_mul hq2 hsc; omega),
          show (4096 : BitVec 64).toNat = 4096 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        unfold vkstMaxQS at this; omega, fun hqsAOk => ?_⟩
      refine ⟨_, hLiftM hSbRo.2.2.2.1, ?_⟩
      refine ⟨fun hc => hFail3.val fun h => by
        have hgt := of_decide_eq_true hc; dsimp only [Arg.val, lift2] at hgt
        rw [BitVec.toNat_mul, hqN, hscB,
          Nat.mod_eq_of_lt (by
            have hsc := hSbV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hq2
            have := Nat.mul_le_mul hq2 hsc; omega),
          show (4096 : BitVec 64).toNat = 4096 from rfl] at hgt
        have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        unfold vkstMaxQS at this; omega, fun hqsBOk => ?_⟩
      have hCfgV : VkstMarchCfgValid sa sb cfg := by
        have hhn1 : 1 ≤ cfg.hNum := vkst_march_u64_pos_of_not_eq0 hhnNe
        have hhn2 : cfg.hNum ≤ vkstMaxH := vkst_march_u64_le_of_not_ugt hhn64 (by decide) hhnLe
        have hhd1 : 1 ≤ cfg.hDen := vkst_march_u64_pos_of_not_eq0 hhdNe
        have hhd2 : cfg.hDen ≤ vkstMaxH := vkst_march_u64_le_of_not_ugt hhd64 (by decide) hhdLe
        have hXmnV := hCoordOk hXmn64 (by
          have := of_decide_eq_false hXmnB; dsimp only [Arg.val, lift2] at this; exact this)
        have hYmnV := hCoordOk hYmn64 (by
          have := of_decide_eq_false hYmnB; dsimp only [Arg.val, lift2] at this; exact this)
        have hZmnV := hCoordOk hZmn64 (by
          have := of_decide_eq_false hZmnB; dsimp only [Arg.val, lift2] at this; exact this)
        have hXmxV := hCoordOk hXmx64 (by
          have := of_decide_eq_false hXmxB; dsimp only [Arg.val, lift2] at this; exact this)
        have hYmxV := hCoordOk hYmx64 (by
          have := of_decide_eq_false hYmxB; dsimp only [Arg.val, lift2] at this; exact this)
        have hZmxV := hCoordOk hZmx64 (by
          have := of_decide_eq_false hZmxB; dsimp only [Arg.val, lift2] at this; exact this)
        have hXle : cfg.xmin ≤ cfg.xmax := by
          have := mt (vkst_bv64_slt_iff hXmx64 hXmn64).mpr
            (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hXleB; rw [hXleB]; decide); omega
        have hYle : cfg.ymin ≤ cfg.ymax := by
          have := mt (vkst_bv64_slt_iff hYmx64 hYmn64).mpr
            (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hYleB; rw [hYleB]; decide); omega
        have hZle : cfg.zmin ≤ cfg.zmax := by
          have := mt (vkst_bv64_slt_iff hZmx64 hZmn64).mpr
            (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hZleB; rw [hZleB]; decide); omega
        have hms1 : 1 ≤ cfg.maxSteps := vkst_march_u64_pos_of_not_eq0 hmsNe
        have hms2 : cfg.maxSteps ≤ vkstMaxSteps :=
          vkst_march_u64_le_of_not_ugt hms64 (by decide) hmsLe
        have hsms1 : 1 ≤ cfg.stepMaxSq := vkst_march_u64_pos_of_not_eq0 hsmsNe
        have hsms2 : cfg.stepMaxSq ≤ vkstMaxStepSq :=
          vkst_march_u64_le_of_not_ugt hsms64 (by decide) hsmsLe
        have hctsLe : cfg.closeTolSq ≤ vkstMaxStepSq :=
          vkst_march_u64_le_of_not_ugt hcts64 (by decide) hctsLeB
        have htanLe : cfg.tolANum ≤ vkstMaxTol :=
          vkst_march_u64_le_of_not_ugt htan64 (by decide) htanLeB
        have htad1 : 1 ≤ cfg.tolADen := vkst_march_u64_pos_of_not_eq0 htadNe
        have htad2 : cfg.tolADen ≤ vkstMaxTol :=
          vkst_march_u64_le_of_not_ugt htad64 (by decide) htadLeB
        have htbnLe : cfg.tolBNum ≤ vkstMaxTol :=
          vkst_march_u64_le_of_not_ugt htbn64 (by decide) htbnLeB
        have htbd1 : 1 ≤ cfg.tolBDen := vkst_march_u64_pos_of_not_eq0 htbdNe
        have htbd2 : cfg.tolBDen ≤ vkstMaxTol :=
          vkst_march_u64_le_of_not_ugt htbd64 (by decide) htbdLeB
        have hni1 : 1 ≤ cfg.newtonIters := vkst_march_u64_pos_of_not_eq0 hniNe
        have hni2 : cfg.newtonIters ≤ vkstMaxNewtonIters :=
          vkst_march_u64_le_of_not_ugt hni64 (by decide) hniLe
        have hqsA : cfg.pStart.q * sa.frameScale ≤ vkstMaxQS := by
          have hle := of_decide_eq_false hqsAOk; dsimp only [Arg.val, lift2] at hle
          rw [BitVec.toNat_mul, hqN, hscA,
            Nat.mod_eq_of_lt (by
              have hsc := hSaV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hq2
              have := Nat.mul_le_mul hq2 hsc; omega),
            show (4096 : BitVec 64).toNat = 4096 from rfl] at hle; unfold vkstMaxQS; omega
        have hqsB : cfg.pStart.q * sb.frameScale ≤ vkstMaxQS := by
          have hle := of_decide_eq_false hqsBOk; dsimp only [Arg.val, lift2] at hle
          rw [BitVec.toNat_mul, hqN, hscB,
            Nat.mod_eq_of_lt (by
              have hsc := hSbV.2.2.2.1; unfold vkabFrameScaleMax at hsc; unfold vkstMaxQ at hq2
              have := Nat.mul_le_mul hq2 hsc; omega),
            show (4096 : BitVec 64).toNat = 4096 from rfl] at hle; unfold vkstMaxQS; omega
        exact ⟨hDirV, hhn1, hhn2, hhd1, hhd2, hXmnV, hYmnV, hZmnV, hXmxV, hYmxV, hZmxV,
          hXle, hYle, hZle, hms1, hms2, hsms1, hsms2, hctsLe, htanLe, htad1, htad2, htbnLe, htbd1,
          htbd2, hni1, hni2, hSaV, hSbV, hq1, hq2, hqsA, hqsB⟩
      have hRestH : VkstHold (
          (¬ VkstMarchStartOk sa sb cfg ∧
            ∀ m', (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ R) m' →
              Q (6#64, ()) m') ∨
          (VkstMarchStartOk sa sb cfg ∧
            let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
            ∀ m', (VkstRatPt3ArrayAt pPts pts ⋆
              VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
              VkstMarchOutAt pInfo info ⋆ R) m' → Q (BitVec.ofNat 64 rc, ()) m')) :=
        ⟨hHold.val.elim (fun h => absurd hCfgV h.1) (fun h => h.elim (fun h => Or.inl h.2) (fun h =>
          Or.inr h.2))⟩
      have hSubInfoNe : ∀ off : Nat, off < 816 → pInfo + BitVec.ofNat 64 off ≠ 0#64 :=
        fun off hoff h0 => by
        have hPpos : 0 < pInfo.toNat :=
          Classical.byContradiction fun h => hInfoNe (BitVec.eq_of_toNat_eq (by simp; omega))
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_add, vkst_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)] at this
        simp at this; omega
      have hMulQ : ∀ c : Int, BitVec.ofInt 64 c * BitVec.ofNat 64 cfg.pStart.q =
          BitVec.ofInt 64 (c * (cfg.pStart.q : Int)) := fun c => by
        change BitVec.ofInt 64 c * BitVec.ofInt 64 (cfg.pStart.q : Int) = _
        exact vkst_bv64_ofInt_mul _ _
      have hMulQL : ∀ c : Int,
          lift2 (· * ·) (· && ·) i64 (Arg.var (BitVec.ofInt 64 c)).val
            (Arg.var (BitVec.ofNat 64 cfg.pStart.q)).val =
          BitVec.ofInt 64 (c * (cfg.pStart.q : Int)) := fun c => by
        dsimp only [lift2, Arg.val]; exact hMulQ c
      have hSBoxIff := vkst_march_aabb_bv_iff cfg cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ
        hCfgV.2.2.2.2.2.1 hCfgV.2.2.2.2.2.2.1 hCfgV.2.2.2.2.2.2.2.1
        hCfgV.2.2.2.2.2.2.2.2.1 hCfgV.2.2.2.2.2.2.2.2.2.1 hCfgV.2.2.2.2.2.2.2.2.2.2.1
        hq1 hq2 hStartRo.1 hStartRo.2.1 hStartRo.2.2.1
      have hFail6M : ¬ VkstMarchStartOk sa sb cfg → Q (6#64, ()) m := fun hNot => by
        have hF := hRestH.val.elim (fun h => h.2) (fun h => absurd h.1 hNot)
        apply hF; obtain ⟨m1, m2, hu, hdj, hS, rfl⟩ := sep_iff.mp (fperm% hMem : (_ ⋆ Eq mR) m)
        have := sep_iff.mpr ⟨m1, mR, hu, hdj, hS, hRmR⟩; fperm this
      refine ⟨_, hLiftM lXmn, _, hLiftM lXmx, _, hLiftM lYmn, _, hLiftM lYmx,
        _, hLiftM lZmn, _, hLiftM lZmx, _, hLiftM hStartRo.2.2.2.2.1,
        _, hLiftM hStartRo.2.2.2.2.2.1, _, hLiftM hStartRo.2.2.2.2.2.2.1, ?_⟩
      refine ⟨fun h1 => hFail6M fun h => by
          have h1' := h.1
          rw [hSBoxIff.1.mp (Or.inl (by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h1; rwa [hMulQ] at h1))] at h1'
          exact Bool.noConfusion h1', fun h1 =>
        ⟨fun h2 => hFail6M fun h => by
          have h1' := h.1
          rw [hSBoxIff.1.mp (Or.inr (Or.inl (by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h2; rwa [hMulQ] at h2)))] at h1'
          exact Bool.noConfusion h1', fun h2 =>
        ⟨fun h3 => hFail6M fun h => by
          have h1' := h.1
          rw [hSBoxIff.1.mp (Or.inr (Or.inr (Or.inl (by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h3
            rwa [hMulQ] at h3))))] at h1'
          exact Bool.noConfusion h1', fun h3 =>
        ⟨fun h4 => hFail6M fun h => by
          have h1' := h.1
          rw [hSBoxIff.1.mp (Or.inr (Or.inr (Or.inr (Or.inl (by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h4
            rwa [hMulQ] at h4)))))] at h1'
          exact Bool.noConfusion h1', fun h4 =>
        ⟨fun h5 => hFail6M fun h => by
          have h1' := h.1
          rw [hSBoxIff.1.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h5
            rwa [hMulQ] at h5))))))] at h1'
          exact Bool.noConfusion h1', fun h5 =>
        ⟨fun h6 => hFail6M fun h => by
          have h1' := h.1
          rw [hSBoxIff.1.mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
            dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h6
            rwa [hMulQ] at h6))))))] at h1'
          exact Bool.noConfusion h1', fun h6 => ?_⟩⟩⟩⟩⟩⟩
      have hStartBox : vkstInAabbQB cfg cfg.pStart.xQ cfg.pStart.yQ cfg.pStart.zQ = true := by
        apply hSBoxIff.2.mp
        rintro (h | h | h | h | h | h)
        · rw [← hMulQ] at h; dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h1
          rw [h] at h1; exact Bool.noConfusion h1
        · rw [← hMulQ] at h; dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h2
          rw [h] at h2; exact Bool.noConfusion h2
        · rw [← hMulQ] at h; dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h3
          rw [h] at h3; exact Bool.noConfusion h3
        · rw [← hMulQ] at h; dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h4
          rw [h] at h4; exact Bool.noConfusion h4
        · rw [← hMulQ] at h; dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h5
          rw [h] at h5; exact Bool.noConfusion h5
        · rw [← hMulQ] at h; dsimp only [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h6
          rw [h] at h6; exact Bool.noConfusion h6
      have hStartInit := vkst_march_start_init_wp (X := X) hTol hEval hTan hNewt hDot hPred
        hSaNe hSbNe hCfgNe hPtsNe hInfoNw hPtsNw hSubInfoNe hSaRo hSbRo hCfgRoFull hRmR
        hCapPos hCfgV hStartBox hMem hRestH
      rw [← hMulQL cfg.xmin, ← hMulQL cfg.xmax, ← hMulQL cfg.ymin, ← hMulQL cfg.ymax,
        ← hMulQL cfg.zmin, ← hMulQL cfg.zmax] at hStartInit
      with_reducible exact hStartInit
    · intro J hJ
      refine ⟨_, hLiftM lDir, fun hne1 => ⟨_, hLiftM lDir, fun hneM1 => ?_, fun hEqM1 => ?_⟩,
        fun hEq1 => ?_⟩
      · exact hFail3.val fun h => by
          rcases h.1 with h1 | hm1
          · exact of_decide_eq_true hne1 (by rw [h1]; rfl)
          · exact of_decide_eq_true hneM1 (by rw [hm1]; rfl)
      · apply hJ () m; refine ⟨rfl, Or.inr ?_⟩
        have hBv := Decidable.of_not_not (of_decide_eq_false hEqM1)
        dsimp only [Arg.val, lift2] at hBv
        rw [show (0 : BitVec 64) - (1 : BitVec 64) = BitVec.ofInt 64 (-1) from rfl] at hBv
        exact (vkst_bv64_ofInt_eq_iff hDir64 ⟨by omega, by omega⟩).mp hBv
      · apply hJ () m; refine ⟨rfl, Or.inl ?_⟩
        have hBv := Decidable.of_not_not (of_decide_eq_false hEq1)
        dsimp only [Arg.val] at hBv
        rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl] at hBv
        exact (vkst_bv64_ofInt_eq_iff hDir64 ⟨by omega, by omega⟩).mp hBv

#assert_std3 vkst_march_ssi_segment_wp

end LeanQbe.T.Examples.BRep.Proofs
