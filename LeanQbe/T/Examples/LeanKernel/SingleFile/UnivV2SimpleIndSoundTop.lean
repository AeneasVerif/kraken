/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Master `WFStd3CastB` Soundness (`SingleFile/UnivV2SimpleIndSoundTop`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) master soundness theorem
for compiled **`lk_sf_v2_ad_add_inductive`** (`32/32` of `lkSfV2SimpleIndMod`) directly over
**`MR 123` (`UnivTcBudgetStepSound*` Pass-1 Plain at `M = 0, fl = 128` on `SfL2BudgetApi`!)**:

1. **Function `32/32` (`lk_sf_v2_ad_add_inductive_wp`)**:
   - Direct zero-grind `Func.wp` proof for `lk_sf_v2_ad_add_inductive`, completing all `32/32`
     compiled functions of `lkSfV2SimpleIndMod` (`Base` 1..11, `Helpers` 12..21, `Checks` 22..25,
     `Ctors` 26..27, `Build` 28..29, `Rec` 30..31, `Top` 32/32).
2. **Full `32/32` Acyclic Lifting & `MR 123` Pass-1 Plain Wiring (`M = 0, fl = 128`)**:
   - Lifts ALL `554` Layer-1 functions, ALL `6` TC-lifecycle/runtime functions, and ALL `7` cyclic
     TypeChecker entry points (`sfTcAll7CicIn` at `M = 0, fl = 128`,
     `minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB`, `26 * 129 = 3354`) directly
     into `sfV2IndCanonΓ` (`sfV2SimpleIndEnv ro sfBotCodeSpec (sfCanonΓ2Plain ...)`), together
     with all `32/32` compiled `SimpleInductV2` functions.
3. **Conditional `InductWFB → WFStd3CastB` Preservation & `Sort 0..8` Consistency (All 3 Regimes):**
   - Each top theorem explicitly takes `(hwfb : InductWFB ...)` (or `hwfb7 : InductWFB (≤ 7) ...`),
     `(hstd : RespectsStdHooks (.induct vd))`, and the compiled CPS execution hypothesis `hExec`
     (`v2AdAddInductiveSpec ...`), combining the `32/32` compiled CPS WP with
     `UnivV2SimpleIndSoundSem`'s `InductWFB → WFStd3CastB` soundness bridges (extracting `InductWFB`
     from `rc = 0#32` is deferred to follow-up `S2-C2`):
   - **Regime A (Large-Elim)** & **Regime B (`Prop`-Impredicative Small-Elim, `¬ vd.CanLargeElim`,
     `rv.rules = []`)**: `lk_sf_v2_ad_add_inductive_wfStd3CastB_direct_sound`.
   - **Regime C (`Prop`-Impredicative Small-Elim, `has_large_elim = 0, has_projs = 0,
     result_level = 0, rv.rules = []` even when `vd.CanLargeElim`)**:
     `lk_sf_v2_ad_add_inductive_wfStd3CastB_smallElim_emptyRules_sound`.
   - **End-to-End `Sort 0..8` Consistency**:
     `lk_sf_v2_ad_add_inductive_wfStd3CastB_consistent_sort8`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2SimpleIndSoundTop: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Core.Spec Core.ProofsTwoZone
open Env.Spec Env.AddDeclProofs Env.QuotProofs Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicClose SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundHelpers
open SingleFile.UnivV2SimpleIndSoundChecks SingleFile.UnivV2SimpleIndSoundCtors
open SingleFile.UnivV2SimpleIndSoundBuild SingleFile.UnivV2SimpleIndSoundRec
open SingleFile.UnivV2SimpleIndSoundSem
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ2

public section

/-! ## 1. CPS Specification & `Func.wp` for `lk_sf_v2_ad_add_inductive` (`32/32`) -/

/-- Shared optional `*out_err = rc; return rc;` epilogue for `lk_sf_v2_ad_add_inductive`. -/
@[expose] def v2AdRetErr (out_err : BitVec 64) (rc : BitVec 32) (Q : Post [i32])
    (m : Mem 64) : Prop :=
  if out_err ≠ 0#64 then v2Wr32 out_err rc (Q (rc, ())) m else Q (rc, ()) m

/-- Finalize step of `lk_sf_v2_ad_add_inductive`: update clean induct block + destroy(0) on
`rc = 0`, else rollback destroy(1), then `*out_err = rc; return rc`. -/
@[expose] def v2AdFin (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (mF : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Rd64 (st + 8#64) (fun p1 =>
      v2Rd64 (st + 256#64) (fun nadd =>
        v2Call Γc "lk_env_update_clean_induct_block" [i64, i64, i64, i64, i64] [i32]
          (rt, p1, env, st + 1040#64, nadd, ()) (fun _ mU =>
            v2Call0 Γc "lk_v2_ind_destroy" [i64, i32] (st, 0#32, ())
              (v2AdRetErr out_err 0#32 Q) mU))) mF
  else
    v2Call0 Γc "lk_v2_ind_destroy" [i64, i32] (st, 1#32, ())
      (v2AdRetErr out_err rc Q) mF

/-- Stage `6/6` continuation (`lk_v2_ind_check_rec`). -/
@[expose] def v2AdStage6 (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v2_ind_check_rec" [i64] i32 (st, ())
    (v2AdFin Γc st rt env out_err Q) m
  else v2AdFin Γc st rt env out_err Q rc m

/-- Stage `5/6` continuation (`lk_v2_ind_declare_rec`). -/
@[expose] def v2AdStage5 (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v2_ind_declare_rec" [i64] i32 (st, ())
    (v2AdStage6 Γc st rt env out_err Q) m
  else v2AdStage6 Γc st rt env out_err Q rc m

/-- Stage `4/6` continuation (`lk_v2_ind_declare_ind_ctors`). -/
@[expose] def v2AdStage4 (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v2_ind_declare_ind_ctors" [i64] i32 (st, ())
    (v2AdStage5 Γc st rt env out_err Q) m
  else v2AdStage5 Γc st rt env out_err Q rc m

/-- Stage `3/6` continuation (`lk_v2_ind_check_ctors`). -/
@[expose] def v2AdStage3 (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v2_ind_check_ctors" [i64] i32 (st, ())
    (v2AdStage4 Γc st rt env out_err Q) m
  else v2AdStage4 Γc st rt env out_err Q rc m

/-- Stage `2/6` continuation (`lk_v2_ind_check_flags_and_elim`). -/
@[expose] def v2AdStage2 (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v2_ind_check_flags_and_elim" [i64] i32 (st, ())
    (v2AdStage3 Γc st rt env out_err Q) m
  else v2AdStage3 Γc st rt env out_err Q rc m

/-- CPS spec for the 6-stage checking/declaration/finalize pipeline of
`lk_sf_v2_ad_add_inductive` once `st`, `lctx`, and `ngen` are initialized. -/
@[expose] def v2AdPipeline (Γc : Env) (st rt env out_err : BitVec 64) (Q : Post [i32])
    (m : Mem 64) : Prop :=
  v2Call1 Γc "lk_v2_ind_check_type" [i64] i32 (st, ()) (v2AdStage2 Γc st rt env out_err Q) m

/-- Second half of `LkSimpleIndSt` field initialization (`tc_ctx`, `lctx`, `ngen`, pipeline). -/
@[expose] def v2AdInitTail (Γc : Env) (st tc_ctx rt pool env out_err : BitVec 64)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  v2Wr64 (st + 208#64) 0#64 (fun m28 =>
  v2Wr64 (st + 216#64) 0#64 (fun m29 =>
  v2Wr64 (st + 224#64) 0#64 (fun m30 =>
  v2Wr64 (st + 232#64) 0#64 (fun m31 =>
  v2Wr64 (st + 240#64) 0#64 (fun m32 =>
  v2Wr64 (st + 248#64) 0#64 (fun m33 =>
  v2Wr64 (st + 256#64) 0#64 (fun m34 =>
  v2Wr64 (st + 264#64) 0#64 (fun m35 =>
  v2Rd64 tc_ctx (fun pst2 m35a =>
  v2Wr64 (st + 4912#64) pst2 (fun m36 =>
  v2Wr64 (st + 4920#64) 0#64 (fun m37 =>
  v2Wr64 (st + 4928#64) 64#64 (fun m38 =>
  v2Wr64 (st + 4936#64) 128#64 (fun m39 =>
  v2Wr32 (st + 4944#64) 0#32 (fun m40 =>
  v2Wr32 (st + 4948#64) 0#32 (fun m41 =>
  v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 168#64, pool, ()) (fun m42 =>
  v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ()) (fun ok m43 =>
    if ok = 0#32 then
      v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ()) (fun m44 =>
      v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ())
        (v2AdRetErr out_err 15#32 Q) m44) m43
    else
      v2AdPipeline Γc st rt env out_err Q m43) m42) m41) m40) m39) m38) m37) m36) m35a) m35)
    m34) m33) m32) m31) m30) m29) m28) m

/-- First half of `LkSimpleIndSt` field initialization (`0..164`), then `v2AdInitTail`. -/
@[expose] def v2AdInitFields (Γc : Env)
    (st tc_ctx rt pool env lps np it ct nc out_err : BitVec 64)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  v2Wr64 st rt (fun m1 =>
  v2Wr64 (st + 8#64) pool (fun m2 =>
  v2Wr64 (st + 16#64) env (fun m3 =>
  v2Rd64 tc_ctx (fun pst1 m3a =>
  v2Wr64 (st + 24#64) pst1 (fun m4 =>
  v2Rd64 (tc_ctx + 8#64) (fun phk m4a =>
  v2Wr64 (st + 32#64) phk (fun m5 =>
  v2Wr64 (st + 40#64) lps (fun m6 =>
  v2Wr64 (st + 48#64) np (fun m7 =>
  v2Wr64 (st + 56#64) it (fun m8 =>
  v2Call1 Γc "lk_indtype_name" [i64] i64 (it, ()) (fun inm m9 =>
  v2Wr64 (st + 64#64) inm (fun m10 =>
  v2Call1 Γc "lk_indtype_type" [i64] i64 (it, ()) (fun oty m11 =>
  v2Wr64 (st + 72#64) oty (fun m12 =>
  v2Wr64 (st + 80#64) ct (fun m13 =>
  v2Wr64 (st + 88#64) nc (fun m14 =>
  v2Wr64 (st + 96#64) 0#64 (fun m15 =>
  v2Wr64 (st + 104#64) 0#64 (fun m16 =>
  v2Wr64 (st + 112#64) 0#64 (fun m17 =>
  v2Wr64 (st + 120#64) 0#64 (fun m18 =>
  v2Wr64 (st + 128#64) 0#64 (fun m19 =>
  v2Wr32 (st + 136#64) 0#32 (fun m20 =>
  v2Wr32 (st + 140#64) 0#32 (fun m21 =>
  v2Wr32 (st + 144#64) 0#32 (fun m22 =>
  v2Wr32 (st + 148#64) 0#32 (fun m23 =>
  v2Wr32 (st + 152#64) 0#32 (fun m24 =>
  v2Wr32 (st + 156#64) 0#32 (fun m25 =>
  v2Wr32 (st + 160#64) 0#32 (fun m26 =>
  v2Wr32 (st + 164#64) 0#32 (v2AdInitTail Γc st tc_ctx rt pool env out_err Q)
    m26) m25) m24) m23) m22) m21) m20) m19) m18) m17) m16) m15) m14) m13) m12) m11) m10) m9)
    m8) m7) m6) m5) m4a) m4) m3a) m3) m2) m1) m

/-- Full CPS spec for Function `32/32`: `lk_sf_v2_ad_add_inductive(tc_ctx, rt, pool, env, decl,
out_err)`. -/
@[expose] def v2AdAddInductiveSpec (Γc : Env) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tc_ctx, rt, pool, env, decl, out_err, ()) m Q _ =>
    if tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then
      v2AdRetErr out_err 13#32 Q m
    else
      v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ()) (fun scD m1 =>
        if scD ≠ 0#32 then v2AdRetErr out_err 13#32 Q m1
        else
          v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ()) (fun dk m2 =>
            if dk ≠ 6#32 then v2AdRetErr out_err 13#32 Q m2
            else
              v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ()) (fun iu m3 =>
                if iu ≠ 0#32 then v2AdRetErr out_err 13#32 Q m3
                else
                  v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ()) (fun npb m4 =>
                    v2Call1 Γc "lk_is_scalar" [i64] i32 (npb, ()) (fun scN m5 =>
                      if scN = 0#32 then v2AdRetErr out_err 13#32 Q m5
                      else
                        let np := npb >>> 1
                        v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ()) (fun tys m6 =>
                          if (16#64 : BitVec 64).ult np = true then
                            v2AdRetErr out_err 13#32 Q m6
                          else
                            v2Call1 Γc "lk_is_scalar" [i64] i32 (tys, ()) (fun scT m7 =>
                              if scT ≠ 0#32 then v2AdRetErr out_err 13#32 Q m7
                              else
                                v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tys, 1#32, ())
                                  (fun tl m8 =>
                                    v2Call1 Γc "lk_is_scalar" [i64] i32 (tl, ()) (fun scTl m9 =>
                                      if scTl = 0#32 then v2AdRetErr out_err 13#32 Q m9
                                      else
                                        v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ())
                                          (fun lps m10 =>
                                            v2Call1 Γc "lk_v2_ind_check_dup_lparams" [i64, i64] i32
                                              (pool, lps, ()) (fun drc m11 =>
                                                if drc ≠ 0#32 then v2AdRetErr out_err drc Q m11
                                                else
                                                  v2Call1 Γc "lk_ctor_get" [i64, i32] i64
                                                    (tys, 0#32, ()) (fun it m12 =>
                                                      v2Call1 Γc "lk_indtype_ctors" [i64] i64
                                                        (it, ()) (fun ct m13 =>
                                                          v2Call1 Γc "lk_list_len" [i64] i64
                                                            (ct, ()) (fun nc m14 =>
                                                              if (64#64 : BitVec 64).ult nc = true
                                                              then v2AdRetErr out_err 13#32 Q m14
                                                              else
                                                                v2Rd64 tc_ctx (fun pst m15 =>
                                                                  if pst = 0#64 then
                                                                    v2AdRetErr out_err 13#32 Q m15
                                                                  else
                                                                    v2Call1 Γc "c0_mheap_malloc"
                                                                      [i64, i64] i64
                                                                      (rt, 4952#64, ())
                                                                      (fun st m16 =>
                                                                        if st = 0#64 then
                                                                          v2AdRetErr out_err 15#32
                                                                            Q m16
                                                                        else
                                                                          v2AdInitFields Γc st
                                                                            tc_ctx rt pool env lps
                                                                            np it ct nc out_err Q
                                                                            m16) m15) m14)
                                                            m13) m12) m11) m10) m9) m8) m7) m6)
                      m5) m4) m3) m2) m1) m

end

private theorem wp_v2AdRetErr {Γ : Env} {Q : Post [i32]} {X : XPost} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64} (h : v2AdRetErr out_err rc Q m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (.var rc, ())) Blocks.nil)
      fun J => v2Cmp .ne (.var out_err) (.imm 0#64)
        (.store (t := i32) (.var rc) (.var out_err) (.jump J.1 ())) (.jump J.1 ())) m := by
  dsimp only [v2AdRetErr] at h
  refine wp_join_group (ts := []) (fun _ m1 => Q (rc, ()) m1) (fun _ _ _ hq => hq) fun _ hJ =>
    wp_v2Ne64 (fun hne => by
        have hne' : out_err ≠ 0#64 := hne; rw [ite_eq_left hne'] at h
        exact wp_v2Wr32 h fun m1 h1 => hJ () m1 h1)
      (fun h0 => by
        have h0' : out_err = 0#64 := h0
        rw [ite_eq_right (Classical.not_not.mpr h0')] at h; exact hJ () m h)

private theorem wp_v2AdRetErrImm {Γ : Env} {Q : Post [i32]} {X : XPost} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64} (h : v2AdRetErr out_err rc Q m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret (.imm rc, ())) Blocks.nil)
      fun J => v2Cmp .ne (.var out_err) (.imm 0#64)
        (.store (t := i32) (.imm rc) (.var out_err) (.jump J.1 ())) (.jump J.1 ())) m := by
  dsimp only [v2AdRetErr] at h
  refine wp_join_group (ts := []) (fun _ m1 => Q (rc, ()) m1) (fun _ _ _ hq => hq) fun _ hJ =>
    wp_v2Ne64 (fun hne => by
        have hne' : out_err ≠ 0#64 := hne; rw [ite_eq_left hne'] at h
        exact wp_v2Wr32 h fun m1 h1 => hJ () m1 h1)
      (fun h0 => by
        have h0' : out_err = 0#64 := h0
        rw [ite_eq_right (Classical.not_not.mpr h0')] at h; exact hJ () m h)

private theorem wp_v2Lshr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .lshr i64, args := (a, b, ()) } k) m := by
  rw [wp_let_lshr_eq]; exact hk

section
/-- Function `32/32`: `lk_sf_v2_ad_add_inductive` WP (zero-grind direct stepper). -/
public theorem lk_sf_v2_ad_add_inductive_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2AdAddInductiveSpec Γc xs m Q X →
      Func.wp Γ lk_sf_v2_ad_add_inductive.body xs m Q X := by
  dsimp [lk_sf_v2_ad_add_inductive]
  rintro ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_ad_add_inductive_body
  dsimp only [v2AdAddInductiveSpec] at h
  refine wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err 13#32 Q m')
    (fun _ _ _ hm => wp_v2AdRetErrImm hm) fun _ hErr1 => ?_
  refine wp_v2Eq64 (fun h0 => by
      have h0' : tc_ctx = 0#64 := h0; rw [ite_eq_left (Or.inl h0')] at h; exact hErr1 () m h)
    (fun htc => wp_v2Eq64 (fun h0 => by
        have h0' : rt = 0#64 := h0
        rw [ite_eq_left (Or.inr (Or.inl h0'))] at h; exact hErr1 () m h)
      (fun hrt => wp_v2Eq64 (fun h0 => by
          have h0' : env = 0#64 := h0
          rw [ite_eq_left (Or.inr (Or.inr (Or.inl h0')))] at h; exact hErr1 () m h)
        (fun henv => wp_v2Eq64 (fun h0 => by
            have h0' : decl = 0#64 := h0
            rw [ite_eq_left (Or.inr (Or.inr (Or.inr h0')))] at h; exact hErr1 () m h)
          (fun hdecl => ?_))))
  have hnn : ¬ (tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact htc rfl
    · exact hrt rfl
    · exact henv rfl
    · exact hdecl rfl
  rw [ite_eq_right hnn] at h
  refine wp_v2Call1 hsub h fun scD m1 hscD => wp_v2Ne32 (fun h1 => by
      have h1' : scD ≠ 0#32 := h1; rw [ite_eq_left h1'] at hscD; exact hErr1 () m1 hscD)
    fun hsc0 => ?_
  have hsc0' : scD = 0#32 := hsc0; rw [ite_eq_right (Classical.not_not.mpr hsc0')] at hscD
  refine wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err 13#32 Q m')
    (fun _ _ _ hm => wp_v2AdRetErrImm hm) fun _ hErr2 => ?_
  refine wp_v2Call1 hsub hscD fun dk m2 hdk => wp_v2Ne32 (fun h1 => by
      have h1' : dk ≠ 6#32 := h1; rw [ite_eq_left h1'] at hdk; exact hErr2 () m2 hdk)
    fun hdk6 => ?_
  have hdk6' : dk = 6#32 := hdk6; rw [ite_eq_right (Classical.not_not.mpr hdk6')] at hdk
  refine wp_v2Call1 hsub hdk fun iu m3 hiu => wp_v2Ne32 (fun h1 => by
      have h1' : iu ≠ 0#32 := h1; rw [ite_eq_left h1'] at hiu; exact hErr2 () m3 hiu)
    fun hiu0 => ?_
  have hiu0' : iu = 0#32 := hiu0; rw [ite_eq_right (Classical.not_not.mpr hiu0')] at hiu
  refine wp_v2Call1 hsub hiu fun npb m4 h4 => wp_v2Call1 hsub h4 fun scN m5 hscN =>
    wp_v2Eq32 (fun h1 => by
        have h1' : scN = 0#32 := h1; rw [ite_eq_left h1'] at hscN; exact wp_v2AdRetErrImm hscN)
      fun hscNn => ?_
  have hscNn' : scN ≠ 0#32 := hscNn; rw [ite_eq_right hscNn'] at hscN
  refine wp_v2Lshr <| wp_v2Call1 hsub hscN fun tys m6 h6 =>
    wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err 13#32 Q m')
      (fun _ _ _ hm => wp_v2AdRetErrImm hm) fun _ hErr3 =>
    wp_v2Ugt64 (fun h1 => by
        have h1' : (16#64 : BitVec 64).ult (npb >>> 1) = true := h1
        rw [ite_eq_left h1'] at h6; exact hErr3 () m6 h6) fun hle16 => ?_
  have hle16' : (16#64 : BitVec 64).ult (npb >>> 1) = false := hle16
  rw [ite_eq_right (by simp [hle16'])] at h6
  refine wp_v2Call1 hsub h6 fun scT m7 hscT => wp_v2Ne32 (fun h1 => by
      have h1' : scT ≠ 0#32 := h1; rw [ite_eq_left h1'] at hscT; exact hErr3 () m7 hscT)
    fun hscT0 => ?_
  have hscT0' : scT = 0#32 := hscT0; rw [ite_eq_right (Classical.not_not.mpr hscT0')] at hscT
  refine wp_v2Call1 hsub hscT fun tl m8 h8 => wp_v2Call1 hsub h8 fun scTl m9 hscTl =>
    wp_v2Eq32 (fun h1 => by
        have h1' : scTl = 0#32 := h1; rw [ite_eq_left h1'] at hscTl; exact hErr3 () m9 hscTl)
      fun hscTln => ?_
  have hscTln' : scTl ≠ 0#32 := hscTln; rw [ite_eq_right hscTln'] at hscTl
  refine wp_v2Call1 hsub hscTl fun lps m10 h10 => wp_v2Call1 hsub h10 fun drc m11 hdrc =>
    wp_v2Ne32 (fun h1 => by
        have h1' : drc ≠ 0#32 := h1; rw [ite_eq_left h1'] at hdrc; exact wp_v2AdRetErr hdrc)
      fun hdrc0 => ?_
  have hdrc0' : drc = 0#32 := hdrc0; rw [ite_eq_right (Classical.not_not.mpr hdrc0')] at hdrc
  refine wp_v2Call1 hsub hdrc fun it m12 h12 => wp_v2Call1 hsub h12 fun ct m13 h13 =>
    wp_v2Call1 hsub h13 fun nc m14 h14 =>
    wp_v2Ugt64 (fun h1 => by
        have h1' : (64#64 : BitVec 64).ult nc = true := h1
        rw [ite_eq_left h1'] at h14; exact wp_v2AdRetErrImm h14) fun hle64 => ?_
  have hle64' : (64#64 : BitVec 64).ult nc = false := hle64
  rw [ite_eq_right (by simp [hle64'])] at h14
  refine wp_v2Rd64 h14 fun pst h15 => wp_v2Eq64 (fun h1 => by
      have h1' : pst = 0#64 := h1; rw [ite_eq_left h1'] at h15; exact wp_v2AdRetErrImm h15)
    fun hpstn => ?_
  have hpstn' : pst ≠ 0#64 := hpstn; rw [ite_eq_right hpstn'] at h15
  refine wp_v2Call1 hsub h15 fun st m16 h16 => wp_v2Eq64 (fun h1 => by
      have h1' : st = 0#64 := h1; rw [ite_eq_left h1'] at h16; exact wp_v2AdRetErrImm h16)
    fun hstn => ?_
  have hstn' : st ≠ 0#64 := hstn; rw [ite_eq_right hstn'] at h16
  dsimp only [v2AdInitFields] at h16
  refine wp_v2Wr64 h16 fun m17 h17 => wp_v2Wr64_off h17 fun m18 h18 =>
    wp_v2Wr64_off h18 fun m19 h19 => wp_v2Rd64 h19 fun pst1 h20 =>
    wp_v2Wr64_off h20 fun m21 h21 => wp_v2Rd64_off h21 fun phk h22 =>
    wp_v2Wr64_off h22 fun m23 h23 => wp_v2Wr64_off h23 fun m24 h24 => ?_
  refine wp_v2Wr64_off h24 fun m25 h25 => wp_v2Wr64_off h25 fun m26 h26 =>
    wp_v2Call1 hsub h26 fun inm m27 h27 => wp_v2Wr64_off h27 fun m28 h28 =>
    wp_v2Call1 hsub h28 fun oty m29 h29 => wp_v2Wr64_off h29 fun m30 h30 =>
    wp_v2Wr64_off h30 fun m31 h31 => wp_v2Wr64_off h31 fun m32 h32 => ?_
  refine wp_v2Wr64_off h32 fun m33 h33 => wp_v2Wr64_off h33 fun m34 h34 =>
    wp_v2Wr64_off h34 fun m35 h35 => wp_v2Wr64_off h35 fun m36 h36 =>
    wp_v2Wr64_off h36 fun m37 h37 => wp_v2Wr32_off h37 fun m38 h38 =>
    wp_v2Wr32_off h38 fun m39 h39 => wp_v2Wr32_off h39 fun m40 h40 => ?_
  refine wp_v2Wr32_off h40 fun m41 h41 => wp_v2Wr32_off h41 fun m42 h42 =>
    wp_v2Wr32_off h42 fun m43 h43 => wp_v2Wr32_off h43 fun m44 h44 =>
    wp_v2Wr32_off h44 fun m45 h45 => ?_
  dsimp only [v2AdInitTail] at h45
  refine wp_v2Wr64_off h45 fun m46 h46 => wp_v2Wr64_off h46 fun m47 h47 =>
    wp_v2Wr64_off h47 fun m48 h48 => wp_v2Wr64_off h48 fun m49 h49 =>
    wp_v2Wr64_off h49 fun m50 h50 => wp_v2Wr64_off h50 fun m51 h51 =>
    wp_v2Wr64_off h51 fun m52 h52 => wp_v2Wr64_off h52 fun m53 h53 => ?_
  refine wp_v2Rd64 h53 fun pst2 h54 => wp_v2Wr64_off h54 fun m55 h55 =>
    wp_v2Wr64_off h55 fun m56 h56 => wp_v2Wr64_off h56 fun m57 h57 =>
    wp_v2Wr64_off h57 fun m58 h58 => wp_v2Wr32_off h58 fun m59 h59 =>
    wp_v2Wr32_off h59 fun m60 h60 => wp_v2Add <| wp_v2Call0 hsub h60 fun m61 h61 =>
    wp_v2Add <| wp_v2Call1 hsub h61 fun ok m62 hok => ?_
  refine wp_v2Eq32 (fun h1 => by
      have h1' : ok = 0#32 := h1; rw [ite_eq_left h1'] at hok
      exact wp_v2Add <| wp_v2Call0 hsub hok fun m63 h63 =>
        wp_v2Call0 hsub h63 fun _ h64 => wp_v2AdRetErrImm h64) fun hokn => ?_
  have hokn' : ok ≠ 0#32 := hokn; rw [ite_eq_right hokn'] at hok
  dsimp only [v2AdPipeline] at hok
  refine wp_v2Call1 hsub hok fun rc0 m63 hrc0 =>
    wp_join_group (ts := [i32]) (fun r mA => v2AdStage3 Γc st rt env out_err Q r.1 mA)
      (fun _ r mA hA =>
      wp_join_group (ts := [i32]) (fun r mB => v2AdStage4 Γc st rt env out_err Q r.1 mB)
        (fun _ r mB hB =>
        wp_join_group (ts := [i32]) (fun r mC => v2AdStage5 Γc st rt env out_err Q r.1 mC)
          (fun _ r mC hC =>
          wp_join_group (ts := [i32]) (fun r mD => v2AdStage6 Γc st rt env out_err Q r.1 mD)
            (fun _ r mD hD =>
            wp_join_group (ts := [i32]) (fun r mE => v2AdFin Γc st rt env out_err Q r.1 mE)
              (fun _ r mE hE =>
              wp_join_group (ts := []) (fun _ mF => v2AdRetErr out_err r.1 Q mF)
                (fun _ _ _ hF => wp_v2AdRetErr hF) fun _ hDone =>
              wp_v2Eq32 (fun h0 => by
                  dsimp only [v2AdFin] at hE
                  have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hE
                  exact wp_v2Rd64_off hE fun p1 h64 => wp_v2Add <| wp_v2Rd64_off h64 fun nadd h65 =>
                    wp_v2Call hsub h65 fun _ m66 h66 =>
                      wp_v2Call0 hsub h66 fun m67 h67 => hDone () m67 (h0'.symm ▸ h67))
                (fun hn => by
                  dsimp only [v2AdFin] at hE
                  have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hE
                  exact wp_v2Call0 hsub hE fun m66 h66 => hDone () m66 h66))
              fun _ hJ5 => wp_v2Eq32 (fun h0 => by
                  dsimp only [v2AdStage6] at hD
                  have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hD
                  exact wp_v2Call1 hsub hD fun rc5 m65 h65 => hJ5 (rc5, ()) m65 h65)
                (fun hn => by
                  dsimp only [v2AdStage6] at hD
                  have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hD
                  exact hJ5 (r.1, ()) mD hD))
            fun _ hJ4 => wp_v2Eq32 (fun h0 => by
                dsimp only [v2AdStage5] at hC
                have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hC
                exact wp_v2Call1 hsub hC fun rc4 m65 h65 => hJ4 (rc4, ()) m65 h65)
              (fun hn => by
                dsimp only [v2AdStage5] at hC
                have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hC
                exact hJ4 (r.1, ()) mC hC))
          fun _ hJ3 => wp_v2Eq32 (fun h0 => by
              dsimp only [v2AdStage4] at hB
              have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hB
              exact wp_v2Call1 hsub hB fun rc3 m65 h65 => hJ3 (rc3, ()) m65 h65)
            (fun hn => by
              dsimp only [v2AdStage4] at hB
              have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hB
              exact hJ3 (r.1, ()) mB hB))
        fun _ hJ2 => wp_v2Eq32 (fun h0 => by
            dsimp only [v2AdStage3] at hA
            have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hA
            exact wp_v2Call1 hsub hA fun rc2 m65 h65 => hJ2 (rc2, ()) m65 h65)
          (fun hn => by
            dsimp only [v2AdStage3] at hA
            have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hA
            exact hJ2 (r.1, ()) mA hA))
      fun _ hJ1 => wp_v2Eq32 (fun h0 => by
          dsimp only [v2AdStage2] at hrc0
          have h0' : rc0 = 0#32 := h0; rw [ite_eq_left h0'] at hrc0
          exact wp_v2Call1 hsub hrc0 fun rc1 m64 h64 => hJ1 (rc1, ()) m64 h64)
        (fun hn => by
          dsimp only [v2AdStage2] at hrc0
          have hn' : rc0 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hrc0
          exact hJ1 (rc0, ()) m63 hrc0)
end

/-! ## 2. Full `32/32` Acyclic Module Lifting & `MR 123` Pass-1 Plain Wiring (`M = 0, fl = 128`) -/

private theorem extendFnEnv_mono_t {ro : RoState} {Ψ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (f : Fn) :
    Env.le (extendFnEnv ro Ψ Γ₁ f) (extendFnEnv ro Ψ Γ₂ f) := by
  intro g as bs xs m P E h
  unfold extendFnEnv at h ⊢
  by_cases hg : g = f.name
  · rw [ite_eq_left hg] at h ⊢
    rcases h with ⟨rfl, rfl, hwp⟩
    exact ⟨rfl, rfl, wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
      hle (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwp⟩
  · rw [ite_eq_right hg] at h ⊢
    exact hle g as bs xs m P _ h

private theorem foldFnEnv_mono_t {ro : RoState} {Ψ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) : ∀ fns, Env.le (foldFnEnv ro Ψ Γ₁ fns) (foldFnEnv ro Ψ Γ₂ fns)
  | [] => fun g a b xs m P _ h => hle g a b xs m P _ h
  | f :: fs => foldFnEnv_mono_t (extendFnEnv_mono_t hle f) fs

private theorem sfV2Ind_l1l2_disj_b :
    ((lkSfV2SimpleInd_fns.map Fn.name).all fun nm =>
      !sfLiveTree.mem nm &&
      !(["lk_tc_state_clear_caches", "c0_mheap_malloc", "lk_tc_init", "lk_tc_destroy",
         "c0_mheap_free", "lk_inc"].contains nm) &&
      !(lkTcFullRecMod.fns.map Fn.name).contains nm) = true := by t_kernel_rfl

private theorem sfV2Ind_not_live {s : String} (hf : sfLiveTree.mem s = false) :
    s ∉ lkSfRtLiveMod.fns.map Fn.name := fun hm => by
  obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
    (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2)
  rw [hf] at h1; cases h1

private theorem sfV2Ind_base_not_mem_all {g : Sym}
    (h : g ∈ lkSfRtLiveMod.fns.map Fn.name ∨
      g ∈ ["lk_tc_state_clear_caches", "c0_mheap_malloc", "lk_tc_init", "lk_tc_destroy",
           "c0_mheap_free", "lk_inc"] ∨
      g ∈ lkTcFullRecMod.fns.map Fn.name) :
    g ∉ lkSfV2SimpleInd_fns.map Fn.name := by
  intro hm
  have hc := List.all_eq_true.mp sfV2Ind_l1l2_disj_b g hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases h with h1 | h2 | h3
  · exact sfV2Ind_not_live hc.1.1 h1
  · have hct := List.contains_iff_mem.mpr h2; rw [hct] at hc; cases hc.1.2
  · have hct := List.contains_iff_mem.mpr h3; rw [hct] at hc; cases hc.2

local macro "mlistV2" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
local macro "mcoreV2" : tactic =>
  `(tactic| exact lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistV2))

public section

/-- Explicit `31`-function prefix (`1..31/32`) of `lkSfV2SimpleInd_fns` directly beneath
`lk_sf_v2_ad_add_inductive` (`32/32`). -/
@[expose] def sfV2IndPreFns : List Fn :=
  lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++ lkSfV2IndCheckSrc_fns ++
  lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]

theorem sfV2Ind_split32_eq :
    lkSfV2SimpleInd_fns = sfV2IndPreFns ++ [lk_sf_v2_ad_add_inductive] := by
  simp only [lkSfV2SimpleInd_fns, sfV2IndPreFns, lkSfV2IndEntrySrc_fns, List.append_assoc]; rfl

/-- Compiled `31`-function prefix environment (`1..31/32`) directly beneath
`lk_sf_v2_ad_add_inductive` (`32/32`). -/
@[expose] def sfV2IndPreEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) : Env :=
  foldFnEnv ro Ψ Γbase sfV2IndPreFns

/-- Canonical `MR 123` Pass-1 Plain (`M = 0, fl = 128`) Layer-1 + Layer-2 call base:
unions all `554` Layer-1 functions (`sfCanonΓL1 lkSfRtLiveMod ro`), all `6` TC lifecycle/runtime
functions (`sfFullCompiledTcEnv sfBotCodeSpec`), and all `7` cyclic TypeChecker entry points
up to `kBudget 0 128 6 0 + 1` (`sfTcSoundBudgetC 0 * 129 = 3354`). -/
@[expose] def sfV2IndL1L2Base (ro : RoState) : Env :=
  fun g as bs xs m Q _ =>
    (g ∈ lkSfRtLiveMod.fns.map Fn.name ∧
      sfCanonΓL1 lkSfRtLiveMod ro g as bs xs m Q (fun _ _ _ _ => False)) ∨
    ((g, as, bs) ∈
      [("lk_tc_state_clear_caches", [i64], []), ("c0_mheap_malloc", [i64, i64], [i64]),
       ("lk_tc_init", [i64, i64, i32, i64, i64, i64], []), ("lk_tc_destroy", [i64], []),
       ("c0_mheap_free", [i64, i64], []), ("lk_inc", [i64], [])] ∧
      sfFullCompiledTcEnv sfBotCodeSpec g as bs xs m Q (fun _ _ _ _ => False)) ∨
    (∃ fn ∈ lkTcFullRecMod.fns, fn.name = g ∧ fn.as = as ∧ fn.rs = bs ∧
      ∃ n, n ≤ kBudget 0 128 6 0 ∧
        lkTcFullRecEnv (sfTcCompiledExtEnv sfBotCodeSpec) n g as bs xs m Q
          (fun _ _ _ _ => False))

/-- Canonical compiled environment for `SimpleInductV2` (`32` fns) directly over `MR 123`'s
Pass-1 Plain `sfCanonΓ2Plain` (`modeV = false`, `Ψ = sfBotCodeSpec`). -/
@[expose] def sfV2IndCanonΓ (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) : Env :=
  sfV2SimpleIndEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro)

theorem sfV2IndL1L2Base_xFree (ro : RoState) : EnvXFree (sfV2IndL1L2Base ro) :=
  fun _ _ _ _ _ _ _ _ h => h

theorem sfV2SimpleIndEnv_mono {ro : RoState} {Ψ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    Env.le (sfV2SimpleIndEnv ro Ψ Γ₁) (sfV2SimpleIndEnv ro Ψ Γ₂) :=
  foldFnEnv_mono_t hle lkSfV2SimpleInd_fns

theorem sfV2IndPreEnv_mono {ro : RoState} {Ψ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    Env.le (sfV2IndPreEnv ro Ψ Γ₁) (sfV2IndPreEnv ro Ψ Γ₂) :=
  foldFnEnv_mono_t hle sfV2IndPreFns

theorem sfV2IndL1L2Base_le_preEnv (ro : RoState) (Ψ : CodeSpecEnv) :
    Env.le (sfV2IndL1L2Base ro) (sfV2IndPreEnv ro Ψ (sfV2IndL1L2Base ro)) := by
  intro g a b xs m P E h
  have hnotAll : g ∉ lkSfV2SimpleInd_fns.map Fn.name := by
    refine sfV2Ind_base_not_mem_all ?_
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨fn, hfn, rfl, _, _, _⟩
    · exact Or.inl h1
    · refine Or.inr (Or.inl ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (have hg := congrArg Prod.fst h2; dsimp only at hg; subst hg; simp)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hfn))
  have hnin : g ∉ sfV2IndPreFns.map Fn.name := fun hm =>
    hnotAll (by rw [sfV2Ind_split32_eq, List.map_append]; exact List.mem_append_left _ hm)
  exact (foldFnEnv_eq_of_not_mem hnin).mpr h

theorem sfV2IndL1L2Base_le_simpleIndEnv (ro : RoState) (Ψ : CodeSpecEnv) :
    Env.le (sfV2IndL1L2Base ro) (sfV2SimpleIndEnv ro Ψ (sfV2IndL1L2Base ro)) := by
  intro g a b xs m P E h
  have hnotAll : g ∉ lkSfV2SimpleInd_fns.map Fn.name := by
    refine sfV2Ind_base_not_mem_all ?_
    rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨fn, hfn, rfl, _, _, _⟩
    · exact Or.inl h1
    · refine Or.inr (Or.inl ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
        (have hg := congrArg Prod.fst h2; dsimp only at hg; subst hg; simp)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hfn))
  exact (foldFnEnv_eq_of_not_mem hnotAll).mpr h

/-- **Direct `MR 123` Pass-1 Plain (`M = 0, fl = 128`) Base Lifting on `SfL2BudgetApi`:**
for `minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB` (`26 * 129 = 3354`),
lifts ALL `554` Layer-1 functions, ALL `6` TC lifecycle/runtime functions, and ALL `7` cyclic
TypeChecker entry points up to `kBudget 0 128 6 0 + 1` directly into `sfCanonΓ2Plain`! -/
theorem sfV2IndL1L2Base_le_sfCanonΓ2Plain {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    Env.le (sfV2IndL1L2Base ro) (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
  have hBotM : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hBotLe : CodeSpecLe sfBotCodeSpec
      (sfCanonΨ1b L1Mod L2PlainMod semL2Plain false ro) := fun _ _ _ _ _ _ _ h => h.elim
  have hC0 : sfTcSoundBudgetC 0 * (128 + 1) = 3354 := by
    rw [sfTcSoundBudgetC_zero]
  have hB4 : minFloor + 4 * stepCost ≤ maxB := by
    have := Nat.mul_le_mul_right stepCost (by decide : 4 ≤ 3354); rw [hC0] at hB128; omega
  have hCal := (sfTcCompiledLiftCore deps api hL2Sub false ro hL1Le hBotM hBotLe).2.2 hB4
  have hΓ2Eq : sfCanonΓ2 L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain false ro =
      sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro := by
    unfold sfCanonΓ2 sfCanonΓ2Plain sfCanonΓ1b sfCanonΓ1bPlain sfCanonΨ1b; rfl
  intro g as bs xs m Q X h
  rcases h with ⟨_, hL1⟩ | ⟨hSig, hTc⟩ | ⟨fn, hfn, rfl, rfl, rfl, hRec⟩
  · rw [← hΓ2Eq]
    have hxfL1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
      unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
    exact sfCanonΓ2_of_L1 deps false ro hL1Le g as bs xs m Q X (hxfL1 _ _ _ _ _ _ _ _ hL1)
  · rw [← hΓ2Eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSig
    rcases hSig with hs | hs | hs | hs | hs | hs <;> cases hs
    · exact hCal.1 xs m Q X hTc
    · exact hCal.2.1 xs m Q X hTc
    · exact hCal.2.2.1 xs m Q X hTc
    · exact hCal.2.2.2.1 xs m Q X hTc
    · exact hCal.2.2.2.2.1 xs m Q X hTc
    · exact hCal.2.2.2.2.2 xs m Q X hTc
  · rw [← hΓ2Eq]
    obtain ⟨n, hle, hn⟩ := hRec
    have hSte := sfTcSound_steps_le_C 0 128 6 (by decide)
    have hBn : minFloor + (sfTcNonRecDepth + n) * stepCost ≤ maxB := by
      have h1 : sfTcNonRecDepth + n ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
      have := Nat.mul_le_mul_right stepCost h1; omega
    exact lkTcFullRecEnv_compiled_le_sfCanonΓ2 deps api hL2Sub false ro hL1Le hBotM hBotLe hBn
      hfn hn

/-- Transport `sfTcAll7CicIn` across any environment refinement `Env.le Γ₁ Γ₂`. -/
theorem sfTcAll7CicIn_mono {Frame : Type} {InBound bud env oc lkenv v okV tc invH fl}
    {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂)
    (h : sfTcAll7CicIn (Frame := Frame) InBound bud env oc lkenv v okV tc invH fl Γ₁) :
    sfTcAll7CicIn (Frame := Frame) InBound bud env oc lkenv v okV tc invH fl Γ₂ :=
  ⟨fun hk hv hm hfp hSe hd heT => hle _ _ _ _ _ _ _ (h.1 hk hv hm hfp hSe hd heT),
   fun hk hv hm hfp hSe hd hlc hpre => hle _ _ _ _ _ _ _ (h.2.1 hk hv hm hfp hSe hd hlc hpre),
   fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
     hle _ _ _ _ _ _ _ (h.2.2.1 hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp),
   fun hk hv hm hfp hSe hd hdlp hΔ hLvlB =>
     hle _ _ _ _ _ _ _ (h.2.2.2.1 hk hv hm hfp hSe hd hdlp hΔ hLvlB),
   fun hk hv hm hfp hSe hSs hd hBw hx heT =>
     let hE := h.2.2.2.2.1 hk hv hm hfp hSe hSs hd hBw hx heT
     ⟨hle _ _ _ _ _ _ _ hE.1, hle _ _ _ _ _ _ _ hE.2⟩,
   fun hk hv hm hfp hSe hd hlc hpre => hle _ _ _ _ _ _ _ (h.2.2.2.2.2 hk hv hm hfp hSe hd hlc hpre)⟩

/-- Direct `7/7` CIC soundness (`M = 0, fl = 128`) inside `sfV2IndL1L2Base ro`. -/
theorem sfV2IndL1L2Base_has_tc_all7_m0_fl128
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH} (ro : RoState)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128 (sfV2IndL1L2Base ro) := by
  have hfull := lkTcFullCicH_ind hmE hs hdI hdE 128
  have hLift : ∀ {fn : Fn} {rk k : Nat} {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
      {X : XPost}, fn ∈ lkTcFullRecMod.fns → rk ≤ 6 → k ≤ 128 →
      lkTcFullRecEnv (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 k rk 0) fn.name fn.as fn.rs
        xs m Q (fun _ _ _ _ => False) → sfV2IndL1L2Base ro fn.name fn.as fn.rs xs m Q X := by
    intro fn rk k xs m Q X hfn hrk hk hrec
    refine Or.inr (Or.inr ⟨fn, hfn, rfl, rfl, rfl, kBudget 0 k rk 0, ?_, hrec⟩)
    have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := rk) hk
    unfold kBudget at hm1 ⊢; have := Nat.mul_le_mul_right 2 hrk; omega
  refine ⟨fun hk hv hm hfp hSe hd heT => hLift (fn := lk_tc_whnf) (by mcoreV2) (by decide) hk
      (hfull.lkWhnf_ok hk hv hm hfp hSe hd heT fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_infer) (by mcoreV2) (by decide) hk
      (hfull.lkInfer_ok hk hv hm hfp hSe hd hlc hpre fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp =>
      hLift (fn := lk_tc_is_def_eq) (by mcoreV2) (by decide) hk
        (hfull.lkIsDefEq_ok hk hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp
          fun _ H' _ hbr hm' h =>
            ⟨H', hbr, hm', fun h1 => h (by rw [h1]; decide) (by rw [h1]; decide)⟩),
    fun hk hv hm hfp hSe hd hdlp hΔ hLvlB => hLift (fn := lk_tc_check) (by mcoreV2) (by decide) hk
      (hfull.lkCheck_ok hk hv hm hfp hSe hd hdlp hΔ hLvlB
        fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩),
    fun {H S Fr k Δ lps _ _ x' _ _ _ _} hk hv hm hfp hSe hSs hd hBw hx heT =>
      let P (H' : LkHeapMap) (r : BitVec 64) : Prop := FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
          InBound (u'.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')
      ⟨hLift (fn := lk_tc_ensure_sort_core) (rk := 4) (by mcoreV2) (by decide) hk
        (hfull.lkEnsureSortCore_ok (Q := fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (r ≠ 0#64 → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hr =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hr
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩),
       hLift (fn := lk_tc_ensure_sort) (rk := 5) (by mcoreV2) (by decide) (Nat.le_refl 128) (by
        have hWrap := hfull.ensureSort_ok (Q := fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
          invH H' Fr Δ lps k m' ∧ (ok = true → P H' r)) hk hv hm hfp hSe hSs hd hBw heT
          fun _ _ _ H' _ hbr hm' h => ⟨H', hbr, hm', fun hok =>
            let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := h hok
            ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
        have hpos := kBudget_pos 0 128 5 0
        rw [show kBudget 0 128 5 0 = (kBudget 0 128 5 0 - 1) + 1 by omega]
        refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort)
          (by dsimp only [lkTcCoreRecFns]; mlistV2) ?_
        dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
        have hLe : kBudget 0 k 4 0 ≤ kBudget 0 128 5 0 - 1 := by
          have hm1 := sfTcSound_kBudget_mono (M := 0) (rk := 4) hk
          unfold kBudget at hm1 ⊢; omega
        exact fullWrapExpEH hs hLe lean__tc_ensure_sort (by mcoreV2) _ rfl hm hfp
          (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)⟩,
    fun hk hv hm hfp hSe hd hlc hpre => hLift (fn := lk_tc_is_prop) (by mcoreV2) (by decide) hk
      (hfull.lkIsProp_ok hk hv hm hfp hSe hd hlc hpre
        fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩)⟩

/-- Direct `7/7` CIC soundness (`M = 0, fl = 128`) lifted into BOTH `sfV2IndPreEnv` and
`sfV2IndCanonΓ` over `MR 123` Pass-1 Plain `SfL2BudgetApi`! -/
theorem sfV2IndCanonΓ_has_tc_all7_m0_fl128
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH}
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (sfV2IndPreEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro)) ∧
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro) := by
  have hBase := sfV2IndL1L2Base_has_tc_all7_m0_fl128 ro hmE hs hdI hdE
  have hLe2 := sfV2IndL1L2Base_le_sfCanonΓ2Plain deps api hL2Sub ro hL1Le hB128
  have hPre : Env.le (sfV2IndL1L2Base ro)
      (sfV2IndPreEnv ro sfBotCodeSpec (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro)) :=
    fun g a b xs m P E h =>
      sfV2IndPreEnv_mono hLe2 g a b xs m P E (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec
        g a b xs m P E h)
  have hCan : Env.le (sfV2IndL1L2Base ro) (sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro) :=
    fun g a b xs m P E h =>
      sfV2SimpleIndEnv_mono hLe2 g a b xs m P E (sfV2IndL1L2Base_le_simpleIndEnv ro sfBotCodeSpec
        g a b xs m P E h)
  exact ⟨sfTcAll7CicIn_mono hPre hBase, sfTcAll7CicIn_mono hCan hBase⟩

/-- **Complete `32/32` Acyclic Entrypoint & Stage Lifting into `sfV2IndCanonΓ`:**
over `MR 123` Pass-1 Plain (`M = 0, fl = 128`, `minFloor + 3354 * stepCost ≤ maxB` on
`SfL2BudgetApi`), proves that `sfV2IndCanonΓ` realizes `lk_sf_v2_ad_add_inductive` (`32/32`)
over `sfV2IndPreEnv`, together with ALL key pipeline stages (`lk_sf_v2_tc_err_to_ad_err`,
`lk_v2_ind_destroy`, `lk_v2_ind_check_type`, `lk_v2_ind_check_flags_and_elim`,
`lk_v2_ind_check_ctors`, `lk_v2_ind_declare_ind_ctors`, `lk_v2_ind_build_minor`,
`lk_v2_ind_build_rule`, `lk_v2_ind_declare_rec`, `lk_v2_ind_check_rec`) in `sfV2IndPreEnv`! -/
theorem sfV2IndCanonΓ_has_ad_add_inductive_and_stages
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    let Γ0 := sfV2IndL1L2Base ro
    let Γpre := sfV2IndPreEnv ro sfBotCodeSpec Γ0
    let Γcan := sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro
    let pSync := lkSfV2SyncSrc_fns
    let pHelp := pSync ++ lkSfV2IndHelperSrc_fns
    let pChk := pHelp ++ lkSfV2IndCheckSrc_fns
    let pBld := pChk ++ lkSfV2IndBuildSrc_fns
    Γcan.Has "lk_sf_v2_ad_add_inductive" (v2AdAddInductiveSpec Γpre) ∧
    Γpre.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γpre.Has "lk_v2_ind_destroy"
      (v2IndDestroySpec (foldFnEnv ro sfBotCodeSpec Γ0 pHelp)) ∧
    Γpre.Has "lk_v2_ind_check_type"
      (v2IndCheckTypeSpec (foldFnEnv ro sfBotCodeSpec Γ0
        (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const]))) ∧
    Γpre.Has "lk_v2_ind_check_flags_and_elim"
      (v2IndCheckFlagsAndElimSpec (foldFnEnv ro sfBotCodeSpec Γ0
        (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type]))) ∧
    Γpre.Has "lk_v2_ind_check_ctors"
      (v2IndCheckCtorsSpec (foldFnEnv ro sfBotCodeSpec Γ0
        (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
          lk_v2_ind_check_flags_and_elim]))) ∧
    Γpre.Has "lk_v2_ind_declare_ind_ctors"
      (v2IndDeclareIndCtorsSpec (foldFnEnv ro sfBotCodeSpec Γ0
        (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
          lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors]))) ∧
    Γpre.Has "lk_v2_ind_build_minor"
      (v2IndBuildMinorSpec (foldFnEnv ro sfBotCodeSpec Γ0 pChk)) ∧
    Γpre.Has "lk_v2_ind_build_rule"
      (v2IndBuildRuleSpec (foldFnEnv ro sfBotCodeSpec Γ0 (pChk ++ [lk_v2_ind_build_minor]))) ∧
    Γpre.Has "lk_v2_ind_declare_rec"
      (v2IndDeclareRecSpec (foldFnEnv ro sfBotCodeSpec Γ0 pBld)) ∧
    Γpre.Has "lk_v2_ind_check_rec"
      (v2IndCheckRecSpec (foldFnEnv ro sfBotCodeSpec Γ0 (pBld ++ [lk_v2_ind_declare_rec]))) := by
  have hLe2 := sfV2IndL1L2Base_le_sfCanonΓ2Plain deps api hL2Sub ro hL1Le hB128
  have hx0 : EnvXFree (sfV2IndL1L2Base ro) := sfV2IndL1L2Base_xFree ro
  have hnd31 : (sfV2IndPreFns.map Fn.name).Nodup := by
    have hnd := lkSfV2SimpleInd_names_nodup
    rw [sfV2Ind_split32_eq, List.map_append, List.nodup_append] at hnd
    exact hnd.1
  have hAdd32 : (sfV2SimpleIndEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has
      "lk_sf_v2_ad_add_inductive"
      (v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))) := by
    unfold sfV2SimpleIndEnv
    rw [sfV2Ind_split32_eq]
    exact foldFnEnv_has_of_funcWp_split (f := lk_sf_v2_ad_add_inductive) hx0 (by simp)
      (fun xs m Q hs => lk_sf_v2_ad_add_inductive_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs)
  have hSplit : ∀ {pre post : List Fn} {f : Fn} {S : Spec f.as f.rs},
      sfV2IndPreFns = pre ++ f :: post →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wp (foldFnEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro) pre) f.body xs m Q
          (fun _ _ _ _ => False)) →
      S.XFree →
      (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)).Has f.name S := by
    intro pre post f S hsp hwp hxf
    have hnp : f.name ∉ post.map Fn.name := by
      have hnd := hnd31
      rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.2.1).1
    unfold sfV2IndPreEnv
    rw [hsp]
    exact foldFnEnv_has_of_funcWp_split (f := f) hx0 hnp hwp hxf
  have hSpErr : sfV2IndPreFns = [] ++ lk_sf_v2_tc_err_to_ad_err ::
      ([lk_sf_v2_sync_ctx_env, lk_sf_v2_alloc_tc, lk_sf_v2_free_tc] ++ lkSfV2IndHelperSrc_fns ++
       lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2SyncSrc_fns, List.nil_append, List.cons_append,
      List.append_assoc]
  have hSpDest : sfV2IndPreFns = (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns) ++
      lk_v2_ind_destroy :: ([lk_v2_ind_add_const, lk_v2_ind_check_type,
        lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors] ++
       lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2IndCheckSrc_fns, List.cons_append, List.append_assoc]
  have hSpChkTy : sfV2IndPreFns = ((lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns) ++
      [lk_v2_ind_destroy, lk_v2_ind_add_const]) ++ lk_v2_ind_check_type ::
      ([lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors] ++
       lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2IndCheckSrc_fns, List.cons_append, List.nil_append,
      List.append_assoc]
  have hSpFlg : sfV2IndPreFns = ((lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns) ++
      [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type]) ++
      lk_v2_ind_check_flags_and_elim ::
      ([lk_v2_ind_check_ctors, lk_v2_ind_declare_ind_ctors] ++
       lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2IndCheckSrc_fns, List.cons_append, List.nil_append,
      List.append_assoc]
  have hSpCtors : sfV2IndPreFns = ((lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns) ++
      [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
        lk_v2_ind_check_flags_and_elim]) ++ lk_v2_ind_check_ctors ::
      ([lk_v2_ind_declare_ind_ctors] ++
       lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2IndCheckSrc_fns, List.cons_append, List.nil_append,
      List.append_assoc]
  have hSpDecl : sfV2IndPreFns = ((lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns) ++
      [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
        lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors]) ++ lk_v2_ind_declare_ind_ctors ::
      (lkSfV2IndBuildSrc_fns ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2IndCheckSrc_fns, List.cons_append, List.nil_append,
      List.append_assoc]
  have hSpMin : sfV2IndPreFns = (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++
      lkSfV2IndCheckSrc_fns) ++ lk_v2_ind_build_minor ::
      ([lk_v2_ind_build_rule] ++ [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]) := by
    simp only [sfV2IndPreFns, lkSfV2IndBuildSrc_fns, List.cons_append, List.nil_append,
      List.append_assoc]
  have hSpRule : sfV2IndPreFns = ((lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++
      lkSfV2IndCheckSrc_fns) ++ [lk_v2_ind_build_minor]) ++ lk_v2_ind_build_rule ::
      [lk_v2_ind_declare_rec, lk_v2_ind_check_rec] := by
    simp only [sfV2IndPreFns, lkSfV2IndBuildSrc_fns, List.cons_append, List.nil_append,
      List.append_assoc]
  have hSpRecD : sfV2IndPreFns = (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++
      lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns) ++ lk_v2_ind_declare_rec ::
      [lk_v2_ind_check_rec] := by
    simp only [sfV2IndPreFns, List.append_assoc]
  have hSpRecC : sfV2IndPreFns = ((lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns ++
      lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns) ++ [lk_v2_ind_declare_rec]) ++
      lk_v2_ind_check_rec :: [] := by
    simp only [sfV2IndPreFns, List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨fun xs m Q X hs => sfV2SimpleIndEnv_mono hLe2 _ _ _ xs m Q X (hAdd32 xs m Q X hs),
    hSplit hSpErr (fun xs m Q hs => lk_sf_v2_tc_err_to_ad_err_wp _ xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpDest (fun xs m Q hs => lk_v2_ind_destroy_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpChkTy (fun xs m Q hs => lk_v2_ind_check_type_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpFlg (fun xs m Q hs => lk_v2_ind_check_flags_and_elim_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpCtors (fun xs m Q hs => lk_v2_ind_check_ctors_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpDecl (fun xs m Q hs => lk_v2_ind_declare_ind_ctors_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpMin (fun xs m Q hs => lk_v2_ind_build_minor_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpRule (fun xs m Q hs => lk_v2_ind_build_rule_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpRecD (fun xs m Q hs => lk_v2_ind_declare_rec_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs),
    hSplit hSpRecC (fun xs m Q hs => lk_v2_ind_check_rec_wp (v2EnvSub_refl _) xs m Q _ hs)
      (fun _ _ _ _ _ hs => hs)⟩

end

private theorem sfV2IndCanonΓ_ad_post_mono {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {ro : RoState} {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X : XPost} (himp : ∀ r m', Q1 r m' → Q2 r m')
    (h : sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m Q1 X) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m Q2 X := by
  unfold sfV2IndCanonΓ sfV2SimpleIndEnv at h ⊢
  have hx : EnvXFree (sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro) := by
    unfold sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  rw [sfV2Ind_split32_eq, foldFnEnv_append _ _ hx, foldFnEnv, foldFnEnv] at h ⊢
  dsimp only [extendFnEnv] at h ⊢
  have hnm : "lk_sf_v2_ad_add_inductive" = lk_sf_v2_ad_add_inductive.name := rfl
  rw [ite_eq_left hnm] at h ⊢
  rcases h with ⟨ha, hr, hwp⟩
  exact ⟨ha, hr, wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)
    (fun r m' hq => by cases hr; exact himp r m' hq) (fun _ _ _ _ h => h) _ m hwp⟩

public section

/-! ## 3. Master `WFStd3CastB`-Preservation & `Sort 0..8` Consistency (`All 3 Regimes`) -/

/-- **`InductWFB → WFStd3CastB + TrEnvCastB` Preservation for `lk_sf_v2_ad_add_inductive`
(Regime A: Large-Elim AND Regime B: `Prop`-Impredicative `has_large_elim = 0, has_projs = 0,
result_level = 0, ¬ vd.CanLargeElim, rv.rules = []`):**
directly over `MR 123` Pass-1 Plain (`M = 0, fl = 128`, `minFloor + 3354 * stepCost ≤ maxB` on
`SfL2BudgetApi`). Takes explicit `(htr : TrEnvCastB ...)`, `(hwfb : InductWFB ...)`,
`(hstd : RespectsStdHooks (.induct vd))`, and CPS execution premise
`(hExec : v2AdAddInductiveSpec ...)` whose `r.1 = 0#32` branch supplies `lkenv'` matching `vd`;
concludes compiled execution in `sfV2IndCanonΓ` preserving `AddDeclCastB`, `WFStd3CastB`,
`TrEnvCastB`, and `env.LE (vd.addInduct env)` whenever `r.1 = 0#32` (`rc = 0 → InductWFB`
extraction is deferred to follow-up `S2-C2`). -/
theorem lk_sf_v2_ad_add_inductive_wfStd3CastB_direct_sound
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hSingle : vd.types = [vIt])
    (hwfb : InductWFB InBound budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd))
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    (hCtorsLen : lkIt.ctors.length = vIt.ctors.length)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hExec : v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)) xs m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → ∃ lkenv' : LkEnv,
        lkenv'.quotInit = lkenv.quotInit ∧
        (∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci) ∧
        AddInductDomainClosed lkenv lkenv' [lkIt] ∧
        (∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
          TrConstVal (vd.addInduct env) lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩) ∧
        (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
          lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
          lkNameToVName lkC.name = vC.name ∧
          ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
            TrConstVal (vd.addInduct env) lkenv' cv.toConstantVal
              ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩) ∧
        (∃ rv : LkRecursorVal,
          lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
          TrConstVal (vd.addInduct env) lkenv' rv.toConstantVal
            ⟨vd.recUvars, vd.recTypeExpr 0 vIt⟩)))
      (fun _ _ _ _ => False)) :
    let budSub' := addInductBudget (InBound := InBound) budSub vd okInd
    let bud' := addInductBudget (InBound := InBound) bud vd okInd
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → ∃ lkenv' : LkEnv,
        AddDeclCastB InBound budSub bud env oc (.induct vd) budSub' bud' (vd.addInduct env) ∧
        WFStd3CastB InBound budSub' bud' (vd.addInduct env) oc' ∧
        TrEnvCastB InBound budSub' bud' (vd.addInduct env) oc' lkenv' ∧
        env.LE (vd.addInduct env))) X := by
  have hHas := (sfV2IndCanonΓ_has_ad_add_inductive_and_stages deps api hL2Sub ro hL1Le hB128).1
  refine sfV2IndCanonΓ_ad_post_mono ?_ (hHas xs m _ X hExec)
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hQ, hOk⟩
  refine ⟨hQ, fun h0 => ?_⟩
  obtain ⟨lkenv', hQuotEq, hPresOld, hDomClosed, hIndOk, hCtorsOk, hRecOk⟩ := hOk h0
  exact ⟨lkenv', v2Ind_direct_wfStd3CastB_trEnvCastB htr hSingle hwfb hstd hNameEq hCtorsLen
    hQuotEq hPresOld hDomClosed hIndOk hCtorsOk hRecOk⟩

/-- **`InductWFB → WFStd3CastB + SemHierarchy Model` Soundness for `lk_sf_v2_ad_add_inductive`
(Regime C: `Prop`-Impredicative Small-Elim with `has_large_elim = 0, has_projs = 0,
result_level = 0, rv.rules = []` even when `vd.CanLargeElim` holds, e.g. `False`, `Eq`, `Iff`):**
directly over `MR 123` Pass-1 Plain (`M = 0, fl = 128`, `minFloor + 3354 * stepCost ≤ maxB` on
`SfL2BudgetApi`). Takes explicit `(htr : TrEnvCastB ...)`, `(hwfb : InductWFB ...)`,
`(hstd : RespectsStdHooks (.induct vd))`, and CPS execution premise
`(hExec : v2AdAddInductiveSpec ...)` whose `r.1 = 0#32` branch supplies `lkenv'` with
`rv.rules = [] ∧ rv.k = false`; concludes compiled execution in `sfV2IndCanonΓ` preserving
`AddDeclCastB`, `WFStd3CastB`, `SemHierarchy` `Model`, and `HasTypeCastB` at `u = 0` whenever
`r.1 = 0#32`. -/
theorem lk_sf_v2_ad_add_inductive_wfStd3CastB_smallElim_emptyRules_sound
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {vd : VInductDecl} {vIt : VInductType} {lkIt : LkInductiveType}
    {okInd : List Nat → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hSingle : vd.types = [vIt])
    (hLE : vd.largeElim = true)
    (hwfb : InductWFB InBound budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd))
    (hNameEq : lkNameToVName lkIt.name = vIt.name)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hExec : v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro)) xs m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → ∃ lkenv' : LkEnv,
        (∃ iv : LkInductiveVal, lkenv'.find? lkIt.name = some (.inductInfo iv) ∧
          TrConstVal (vd.addInduct env) lkenv' iv.toConstantVal ⟨vd.uvars, vd.indTypeExpr vIt⟩) ∧
        (∀ (ci : Nat) (lkC : LkConstructor) (vC : VInductCtor),
          lkIt.ctors[ci]? = some lkC → vIt.ctors[ci]? = some vC →
          lkNameToVName lkC.name = vC.name ∧
          ∃ cv : LkConstructorVal, lkenv'.find? lkC.name = some (.ctorInfo cv) ∧
            TrConstVal (vd.addInduct env) lkenv' cv.toConstantVal
              ⟨vd.uvars, vd.ctorTypeExpr vIt vC⟩) ∧
        (∃ rv : LkRecursorVal,
          lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
          rv.rules = [] ∧ rv.k = false ∧
          TrConstVal (vd.addInduct env) lkenv' rv.toConstantVal
            ⟨vd.uvars, ({ vd with largeElim := false, isK := false }).recTypeExpr 0 vIt⟩)))
      (fun _ _ _ _ => False)) :
    let budSub' := addInductBudget (InBound := InBound) budSub vd okInd
    let bud' := addInductBudget (InBound := InBound) bud vd okInd
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    let env' := vd.addInduct env
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → ∃ lkenv' : LkEnv,
        AddDeclCastB InBound budSub bud env oc (.induct vd) budSub' bud' env' ∧
        WFStd3CastB InBound budSub' bud' env' oc' ∧
        env.LE env' ∧
        (∀ H : SemHierarchy InBound,
          ∃ M' : ConstInterp H,
            EnvModel H bud' env' M' ∧ DefEqSubtermOk H budSub' env' M' ∧
            HasAllStdHooks H env' M' ∧ DefEqSemHasType H bud' env' M' ∧
            OneCtorProjSem H bud' env' M' oc') ∧
        (∃ rv : LkRecursorVal, lkenv'.find? (vNameToLkName vIt.name.mkRec) = some (.recInfo rv) ∧
          rv.rules = [] ∧ rv.k = false ∧
          TrConstVal env' lkenv' rv.toConstantVal
            ⟨vd.uvars, (vd.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vd.uvars)⟩ ∧
          ∀ (v : Nat → Nat),
            bud'.okConst vIt.name.mkRec (0 :: (VLevel.params vd.uvars).map (·.eval v)) →
            HasTypeCastB InBound bud' env' oc' vd.uvars v []
              (.const vIt.name.mkRec (.zero :: VLevel.params vd.uvars))
              ((vd.recTypeExpr 0 vIt).instL (.zero :: VLevel.params vd.uvars))))) X := by
  have hHas := (sfV2IndCanonΓ_has_ad_add_inductive_and_stages deps api hL2Sub ro hL1Le hB128).1
  refine sfV2IndCanonΓ_ad_post_mono ?_ (hHas xs m _ X hExec)
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hQ, hOk⟩
  refine ⟨hQ, fun h0 => ?_⟩
  obtain ⟨lkenv', hIndOk, hCtorsOk, hRecOk⟩ := hOk h0
  have hS := v2Ind_smallElim_emptyRules_wfStd3CastB_model_sound htr hSingle hLE hwfb hstd
    hNameEq hIndOk hCtorsOk hRecOk
  exact ⟨lkenv', hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2⟩

/-- **`InductWFB (≤ 7) → Sort 0..8` Consistency Corollary for `lk_sf_v2_ad_add_inductive`:**
takes explicit `(hwf : WFStd3CastB (fun k => k ≤ 8) ...)`, headroom-7
`(hwfb7 : InductWFB (fun k => k ≤ 7) ...)`, `(hstd : RespectsStdHooks (.induct vd))`,
`(hFalse : (vd.addInduct env).constants stdFalseName = some ⟨0, .sort .zero⟩)`, and CPS execution
premise `(hExec : v2AdAddInductiveSpec ...)` over `MR 123` Pass-1 Plain (`M = 0, fl = 128` on
`SfL2BudgetApi`); lifts `hwfb7` to `Sort 0..8` (`v2Ind_inductWFB_inBound7_to_8`), executes
`lk_sf_v2_ad_add_inductive` in `sfV2IndCanonΓ`, and concludes `WFStd3CastB (fun k => k ≤ 8)` AND
`0` inhabitants of `False` (`<= std3`). -/
theorem lk_sf_v2_ad_add_inductive_wfStd3CastB_consistent_sort8
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hwfb7 : InductWFB (fun k => k ≤ 7) budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd))
    (hFalse : (vd.addInduct env).constants stdFalseName = some ⟨0, .sort .zero⟩)
    {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hExec : v2AdAddInductiveSpec (sfV2IndPreEnv ro sfBotCodeSpec (sfV2IndL1L2Base ro))
      xs m Q (fun _ _ _ _ => False)) :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub vd okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud vd okInd
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] xs m
      (fun r m' => Q r m' ∧
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' (vd.addInduct env) oc' ∧
        ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' (vd.addInduct env) oc' 0 (fun _ => 0) [] t
          (.const stdFalseName [])) X := by
  have hHas := (sfV2IndCanonΓ_has_ad_add_inductive_and_stages deps api hL2Sub ro hL1Le hB128).1
  have hCons := v2Ind_wfStd3CastB_consistent_bounded hwf
    (v2Ind_inductWFB_inBound7_to_8 hwfb7) hstd hFalse
  refine sfV2IndCanonΓ_ad_post_mono ?_ (hHas xs m Q X hExec)
  exact fun r m' hQ => ⟨hQ, hCons.1, hCons.2⟩

end

#assert_std3 v2AdRetErr
#assert_std3 v2AdFin
#assert_std3 v2AdStage6
#assert_std3 v2AdStage5
#assert_std3 v2AdStage4
#assert_std3 v2AdStage3
#assert_std3 v2AdStage2
#assert_std3 v2AdPipeline
#assert_std3 v2AdInitTail
#assert_std3 v2AdInitFields
#assert_std3 v2AdAddInductiveSpec
#assert_std3 lk_sf_v2_ad_add_inductive_wp
#assert_std3 sfV2IndPreFns
#assert_std3 sfV2Ind_split32_eq
#assert_std3 sfV2IndPreEnv
#assert_std3 sfV2IndL1L2Base
#assert_std3 sfV2IndCanonΓ
#assert_std3 sfV2IndL1L2Base_xFree
#assert_std3 sfV2SimpleIndEnv_mono
#assert_std3 sfV2IndPreEnv_mono
#assert_std3 sfV2IndL1L2Base_le_preEnv
#assert_std3 sfV2IndL1L2Base_le_simpleIndEnv
#assert_std3 sfV2IndL1L2Base_le_sfCanonΓ2Plain
#assert_std3 sfTcAll7CicIn_mono
#assert_std3 sfV2IndL1L2Base_has_tc_all7_m0_fl128
#assert_std3 sfV2IndCanonΓ_has_tc_all7_m0_fl128
#assert_std3 sfV2IndCanonΓ_has_ad_add_inductive_and_stages
#assert_std3 lk_sf_v2_ad_add_inductive_wfStd3CastB_direct_sound
#assert_std3 lk_sf_v2_ad_add_inductive_wfStd3CastB_smallElim_emptyRules_sound
#assert_std3 lk_sf_v2_ad_add_inductive_wfStd3CastB_consistent_sort8

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop
