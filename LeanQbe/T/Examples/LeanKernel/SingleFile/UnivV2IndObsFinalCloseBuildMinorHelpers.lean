/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalClosePass5Rule
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorTr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargePass5Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — `lk_v2_ind_build_minor` Soundness Lift, `outIdxs ≠ 0` Valid-App Walk,
  & Pure Constructor Telescope Lemmas (`SingleFile/UnivV2IndObsFinalCloseBuildMinorHelpers`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2Obs_canon_has_buildMinor_sound`:** lifts `v2IndBuildMinorSpec (sfV2IndCanonPreEnv ...)`
   directly into compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` via
   `UnivV2SimpleIndSoundBuild.lk_v2_ind_build_minor_wp`!
2. **`v2Obs_validAppOut_walk`:** generalizes `v2Obs_validApp_walk` to non-null `outIdxs`
   (`st + 2352#64` / `st + 2480#64`), proving exact `out'[0..nindices)` live index expressions
   and `tE = v2Obs_lkMkAppN (.const indNm (lps.map .param)) (parFids.map .fvar ++ idxEs)`!
3. **Pure Layer-1 Constructor Telescope & Rec-Field Lemmas:**
   - `v2Obs_bm_trExprS_bvarRange`
   - `v2Obs_bm_ctorType_shiftRec`
   - `v2Obs_bm_liftN_comm`
   - `v2Obs_bm_foralls_shiftRec`, `v2Obs_bm_apps_shiftRec`, `v2Obs_bm_bvars_shiftRec`
   - `v2Obs_bm_trExprS_apps_inv`
   - `v2Obs_bm_parseRecField_spec`
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFinalCloseBuildMinorHelpers leaked arch: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorHelpers

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicUnifiedWpExprEq (lkExprEqvHeapSpec)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
  UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsStage3Base UnivV2IndObsStage3Pos
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePass5Tr UnivV2IndObsDischargePass5Base
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalClosePass5Rule UnivV2IndObsFinalCloseBuildMinorTr
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. Compiled `v2IndBuildMinorSpec` Soundness Lift (`v2Obs_canon_has_buildMinor_sound`) -/

private def bm_buildMinorCallees : List Sym :=
  ["lk_ctor_decl_name", "lk_ctor_decl_type", "lk_inc", "lk_dec", "lk_obj_tag", "lk_ctor_get",
   "lk_expr_instantiate1", "lk_v2_ind_mk_local_for", "lk_v2_ind_is_rec_arg",
   "lk_v2_ind_is_valid_app", "lk_v2_ind_mk_app_n", "lk_expr_mk_const", "lk_expr_mk_app",
   "lk_v2_ind_tc_infer", "lk_v2_ind_tc_whnf", "lk_lctx_mk_pi", "lk_v2_ind_dec_arr",
   "lk_lctx_find_decl", "lk_ldecl_user_name", "lk_name_append_after", "lk_lctx_mk_cdecl_fresh",
   "lk_name_anon", "lk_name_replace_prefix"]

private theorem bm_v2Call0_mono {Γ : Env} {fn : Sym} {as : List Ty} {xs : Tup Val as}
    {K1 K2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Call0 Γ fn as xs K1 m) (imp : ∀ m', K1 m' → K2 m') :
    v2Call0 Γ fn as xs K2 m :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun r m' hp => imp m' (h2 r m' hp)⟩

private theorem bm_buildMinorSpec_restrict {Γ1 Γ2 : Env}
    (hAg : ∀ g ∈ bm_buildMinorCallees, ∀ as bs xs m P E, Γ1 g as bs xs m P E → Γ2 g as bs xs m P E)
      :
    ∀ xs m Q X, v2IndBuildMinorSpec Γ1 xs m Q X → v2IndBuildMinorSpec Γ2 xs m Q X := by
  have cG : ∀ {fn as bs xs m K}, fn ∈ bm_buildMinorCallees →
      v2Call Γ1 fn as bs xs K m → v2Call Γ2 fn as bs xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c1 : ∀ {fn as r xs m K}, fn ∈ bm_buildMinorCallees →
      v2Call1 Γ1 fn as r xs K m → v2Call1 Γ2 fn as r xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have c0 : ∀ {fn as xs m K}, fn ∈ bm_buildMinorCallees →
      v2Call0 Γ1 fn as xs K m → v2Call0 Γ2 fn as xs K m :=
    fun hm ⟨P, h1, h2⟩ => ⟨P, hAg _ hm _ _ _ _ _ _ h1, h2⟩
  have hDecO : ∀ {rt x K1 K2 m}, (∀ m', K1 m' → K2 m') →
      v2IndDecOpt Γ1 rt x K1 m → v2IndDecOpt Γ2 rt x K2 m := by
    intro rt x K1 K2 m imp h
    unfold v2IndDecOpt at h ⊢
    by_cases hx : x ≠ 0#64
    · rw [ite_eq_left hx] at h ⊢; exact v2Call_mono (cG (by decide) h) fun _ _ h1 => imp _ h1
    · rw [ite_eq_right hx] at h ⊢; exact imp _ h
  have hDecH : ∀ {rt a b K1 K2 m}, (∀ m', K1 m' → K2 m') →
      v2IndDecHalves Γ1 rt a b K1 m → v2IndDecHalves Γ2 rt a b K2 m := by
    intro rt a b K1 K2 m imp h
    unfold v2IndDecHalves at h ⊢
    have hd2 : ∀ {m1}, (if b ≠ 0#64 ∧ a = 0#64 then v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, b, ())
        (fun _ => K1) m1 else K1 m1) →
        (if b ≠ 0#64 ∧ a = 0#64 then v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, b, ())
          (fun _ => K2) m1 else K2 m1) := fun h1 => by
      by_cases hb : b ≠ 0#64 ∧ a = 0#64
      · rw [ite_eq_left hb] at h1 ⊢; exact v2Call_mono (cG (by decide) h1) fun _ _ hk => imp _ hk
      · rw [ite_eq_right hb] at h1 ⊢; exact imp _ h1
    by_cases ha : a ≠ 0#64 ∧ b = 0#64
    · rw [ite_eq_left ha] at h ⊢; exact v2Call_mono (cG (by decide) h) fun _ _ h1 => hd2 h1
    · rw [ite_eq_right ha] at h ⊢; exact hd2 h
  have hTele : ∀ {st rt onD1 onD2 k cur nbu nu i m},
      (∀ c b u r m', onD1 c b u r m' → onD2 c b u r m') →
      v2IndBuildTeleLoop Γ1 st rt onD1 k cur nbu nu i m →
      v2IndBuildTeleLoop Γ2 st rt onD2 k cur nbu nu i m := by
    intro st rt onD1 onD2 k; induction k with
    | zero =>
      intro c b u i m hD h; dsimp only [v2IndBuildTeleLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ _ _ _ h2⟩
    | succ n ih =>
      intro c b u i m hD h; dsimp only [v2IndBuildTeleLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun tg _ h1 => ?_
      by_cases htg : tg ≠ 7#32
      · rw [ite_eq_left htg] at h1 ⊢; exact hD _ _ _ _ _ h1
      · rw [ite_eq_right htg] at h1 ⊢
        refine v2Rd64_mono h1 fun np _ h2 => ?_
        by_cases hlt : i.ult np = true
        · rw [ite_eq_left hlt] at h2 ⊢
          refine v2Call1_mono (c1 (by decide) h2) fun _ _ h3 =>
            v2Rd64_mono h3 fun _ _ h4 => v2Call1_mono (c1 (by decide) h4) fun nxt _ h5 =>
              v2Call_mono (cG (by decide) h5) fun _ _ h6 => ?_
          by_cases hn : nxt = 0#64
          · rw [ite_eq_left hn] at h6 ⊢; exact hD _ _ _ _ _ h6
          · rw [ite_eq_right hn] at h6 ⊢; exact ih hD h6
        · rw [ite_eq_right hlt] at h2 ⊢
          refine v2Call1_mono (c1 (by decide) h2) fun loc _ h3 => ?_
          by_cases hl : loc = 0#64
          · rw [ite_eq_left hl] at h3 ⊢; exact hD _ _ _ _ _ h3
          · rw [ite_eq_right hl] at h3 ⊢
            refine v2Wr64_mono h3 fun _ h4 => v2Call1_mono (c1 (by decide) h4) fun _ _ h5 =>
              v2Call1_mono (c1 (by decide) h5) fun isr _ h6 => v2Rd32_mono h6 fun te _ h7 => ?_
            by_cases hte : te ≠ 0#32
            · rw [ite_eq_left hte] at h7 ⊢; exact hD _ _ _ _ _ h7
            · rw [ite_eq_right hte] at h7 ⊢
              have hAft : ∀ {nu' m8},
                  v2Call1 Γ1 "lk_ctor_get" [i64, i32] i64 (c, 2#32, ()) (fun bd m9 =>
                    v2Call1 Γ1 "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                      (fun nxt m10 => v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, c, ()) (fun _ m11 =>
                        if nxt = 0#64 then onD1 0#64 (b + 1#64) nu' 15#32 m11
                        else v2IndBuildTeleLoop Γ1 st rt onD1 n nxt (b + 1#64) nu' (i + 1#64) m11)
                        m10) m9) m8 →
                  v2Call1 Γ2 "lk_ctor_get" [i64, i32] i64 (c, 2#32, ()) (fun bd m9 =>
                    v2Call1 Γ2 "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, loc, ())
                      (fun nxt m10 => v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, c, ()) (fun _ m11 =>
                        if nxt = 0#64 then onD2 0#64 (b + 1#64) nu' 15#32 m11
                        else v2IndBuildTeleLoop Γ2 st rt onD2 n nxt (b + 1#64) nu' (i + 1#64) m11)
                        m10) m9) m8 := fun h8 =>
                v2Call1_mono (c1 (by decide) h8) fun _ _ h9 =>
                  v2Call1_mono (c1 (by decide) h9) fun nxt _ h10 =>
                    v2Call_mono (cG (by decide) h10) fun _ _ h11 => by
                      by_cases hn : nxt = 0#64
                      · rw [ite_eq_left hn] at h11 ⊢; exact hD _ _ _ _ _ h11
                      · rw [ite_eq_right hn] at h11 ⊢; exact ih hD h11
              by_cases hr : isr ≠ 0#32
              · rw [ite_eq_left hr] at h7 ⊢; exact v2Wr64_mono h7 fun _ h8 => hAft h8
              · rw [ite_eq_right hr] at h7 ⊢; exact hAft h7
  have hXs : ∀ {st rt onD1 onD2 k ut nxs m},
      (∀ u x r m', onD1 u x r m' → onD2 u x r m') →
      v2IndBuildXsLoop Γ1 st rt onD1 k ut nxs m → v2IndBuildXsLoop Γ2 st rt onD2 k ut nxs m := by
    intro st rt onD1 onD2 k; induction k with
    | zero =>
      intro u x m hD h; dsimp only [v2IndBuildXsLoop] at h ⊢
      exact v2Call1_mono (c1 (by decide) h) fun _ _ ⟨h1, h2⟩ => ⟨h1, hD _ _ _ _ h2⟩
    | succ n ih =>
      intro u x m hD h; dsimp only [v2IndBuildXsLoop] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun tg _ h1 => ?_
      by_cases htg : tg ≠ 7#32
      · rw [ite_eq_left htg] at h1 ⊢; exact hD _ _ _ _ h1
      · rw [ite_eq_right htg] at h1 ⊢
        by_cases h32 : x.ult 32#64 = false
        · rw [ite_eq_left h32] at h1 ⊢; exact hD _ _ _ _ h1
        · rw [ite_eq_right h32] at h1 ⊢
          refine v2Call1_mono (c1 (by decide) h1) fun xfv _ h2 => ?_
          by_cases hx : xfv = 0#64
          · rw [ite_eq_left hx] at h2 ⊢; exact hD _ _ _ _ h2
          · rw [ite_eq_right hx] at h2 ⊢
            refine v2Wr64_mono h2 fun _ h3 => v2Call1_mono (c1 (by decide) h3) fun _ _ h4 =>
              v2Call1_mono (c1 (by decide) h4) fun inst _ h5 =>
                v2Call_mono (cG (by decide) h5) fun _ _ h6 => ?_
            by_cases hi : inst = 0#64
            · rw [ite_eq_left hi] at h6 ⊢; exact hD _ _ _ _ h6
            · rw [ite_eq_right hi] at h6 ⊢
              refine v2Call1_mono (c1 (by decide) h6) fun u2 _ h7 =>
                v2Call_mono (cG (by decide) h7) fun _ _ h8 => ?_
              by_cases hu2 : u2 = 0#64
              · rw [ite_eq_left hu2] at h8 ⊢; exact v2Rd32_mono h8 fun _ _ h9 => hD _ _ _ _ h9
              · rw [ite_eq_right hu2] at h8 ⊢; exact ih hD h8
  have hIhCln : ∀ {st rt ihs ui xsh xsn nv ut nxs onN1 onN2 onB1 onB2 vt rc m},
      (∀ v r m', onN1 v r m' → onN2 v r m') → (∀ v r m', onB1 v r m' → onB2 v r m') →
      v2IndBuildMinorIhCln Γ1 st rt ihs ui xsh xsn nv ut nxs onN1 onB1 vt rc m →
      v2IndBuildMinorIhCln Γ2 st rt ihs ui xsh xsn nv ut nxs onN2 onB2 vt rc m := by
    intro st rt ihs ui xsh xsn nv ut nxs onN1 onN2 onB1 onB2 vt rc m hN hB h
    unfold v2IndBuildMinorIhCln at h ⊢
    refine hDecO (fun _ h1 => v2Call_mono (cG (by decide) h1) fun _ _ h2 =>
      v2Rd64_mono h2 fun _ _ h3 => v2Wr64_mono h3 fun _ h4 => v2Wr64_mono h4 fun _ h5 =>
        v2Call_mono (cG (by decide) h5) fun _ _ h6 => ?_) h
    by_cases hrc : rc = 0#32
    · rw [ite_eq_left hrc] at h6 ⊢
      refine v2Call1_mono (c1 (by decide) h6) fun _ _ h7 =>
        v2Call1_mono (c1 (by decide) h7) fun _ _ h8 =>
          v2Call1_mono (c1 (by decide) h8) fun _ _ h9 =>
            v2Call1_mono (c1 (by decide) h9) fun vnm _ h10 => ?_
      by_cases hv : vnm = 0#64
      · rw [ite_eq_left hv] at h10 ⊢
        exact v2Call_mono (cG (by decide) h10) fun _ _ h11 => hB _ _ _ h11
      · rw [ite_eq_right hv] at h10 ⊢
        refine v2Call1_mono (c1 (by decide) h10) fun vi _ h11 =>
          v2Call_mono (cG (by decide) h11) fun _ _ h12 =>
            v2Call_mono (cG (by decide) h12) fun _ _ h13 => ?_
        by_cases hvi : vi = 0#64
        · rw [ite_eq_left hvi] at h13 ⊢; exact hB _ _ _ h13
        · rw [ite_eq_right hvi] at h13 ⊢; exact v2Wr64_mono h13 fun _ h14 => hN _ _ _ h14
    · rw [ite_eq_right hrc] at h6 ⊢; exact hN _ _ _ h6
  have hIhVal : ∀ {st rt ui nxs ac1 ac2 rc m}, (∀ v r m', ac1 v r m' → ac2 v r m') →
      v2IndBuildMinorIhVal Γ1 st rt ui nxs ac1 rc m →
      v2IndBuildMinorIhVal Γ2 st rt ui nxs ac2 rc m := by
    intro st rt ui nxs ac1 ac2 rc m hA h; unfold v2IndBuildMinorIhVal at h ⊢
    by_cases hrc : rc = 0#32
    · rw [ite_eq_left hrc] at h ⊢
      refine v2Rd64_mono h fun _ _ h1 => bm_v2Call0_mono (c0 (by decide) h1) fun _ h2 =>
        v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
          v2Call1_mono (c1 (by decide) h4) fun uc0 _ h5 =>
            bm_v2Call0_mono (c0 (by decide) h5) fun _ h6 =>
              v2Call1_mono (c1 (by decide) h6) fun ua _ h7 => ?_
      have hUc2 : ∀ {uc2 m5},
          (if uc2 = 0#64 then v2IndDecHalves Γ1 rt uc0 ua (ac1 0#64 15#32) m5
           else v2Call1 Γ1 "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
             (rt, st + 168#64, nxs, st + 4144#64, uc2, 0#32, ()) (fun vi_ty mV6 =>
               v2Call Γ1 "lk_dec" [i64, i64] [i32] (rt, uc2, ()) (fun _ mV7 =>
                 ac1 vi_ty (if vi_ty = 0#64 then 15#32 else 0#32) mV7) mV6) m5) →
          (if uc2 = 0#64 then v2IndDecHalves Γ2 rt uc0 ua (ac2 0#64 15#32) m5
           else v2Call1 Γ2 "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] i64
             (rt, st + 168#64, nxs, st + 4144#64, uc2, 0#32, ()) (fun vi_ty mV6 =>
               v2Call Γ2 "lk_dec" [i64, i64] [i32] (rt, uc2, ()) (fun _ mV7 =>
                 ac2 vi_ty (if vi_ty = 0#64 then 15#32 else 0#32) mV7) mV6) m5) := by
        intro uc2 m5 hm
        by_cases hu : uc2 = 0#64
        · rw [ite_eq_left hu] at hm ⊢; exact hDecH (fun _ h8 => hA _ _ _ h8) hm
        · rw [ite_eq_right hu] at hm ⊢
          exact v2Call1_mono (c1 (by decide) hm) fun _ _ h8 =>
            v2Call_mono (cG (by decide) h8) fun _ _ h9 => hA _ _ _ h9
      by_cases hboth : uc0 ≠ 0#64 ∧ ua ≠ 0#64
      · rw [ite_eq_left hboth] at h7 ⊢; exact v2Call1_mono (c1 (by decide) h7) fun _ _ h8 => hUc2 h8
      · rw [ite_eq_right hboth] at h7 ⊢; exact hUc2 h7
    · rw [ite_eq_right hrc] at h ⊢; exact hA _ _ _ h
  have hIhLp : ∀ {st rt ihs nu onD1 onD2 k ui nv rc m},
      (∀ v r m', onD1 v r m' → onD2 v r m') →
      v2IndBuildMinorIhLoop Γ1 st rt ihs nu onD1 k ui nv rc m →
      v2IndBuildMinorIhLoop Γ2 st rt ihs nu onD2 k ui nv rc m := by
    intro st rt ihs nu onD1 onD2 k; induction k with
    | zero => intro _ _ _ _ hD ⟨h1, h2⟩; exact ⟨h1, hD _ _ _ h2⟩
    | succ n ih =>
      intro ui nv rc m hD h; dsimp only [v2IndBuildMinorIhLoop] at h ⊢
      by_cases hc : ui.ult nu = true ∧ rc = 0#32
      · rw [ite_eq_left hc] at h ⊢
        refine v2Rd64_mono h fun _ _ h1 => v2Call1_mono (c1 (by decide) h1) fun uinf _ h2 => ?_
        by_cases hu1 : uinf = 0#64
        · rw [ite_eq_left hu1] at h2 ⊢; exact v2Rd32_mono h2 fun _ _ h3 => hD _ _ _ h3
        · rw [ite_eq_right hu1] at h2 ⊢
          refine v2Call1_mono (c1 (by decide) h2) fun uty _ h3 =>
            v2Call_mono (cG (by decide) h3) fun _ _ h4 => ?_
          by_cases hu2 : uty = 0#64
          · rw [ite_eq_left hu2] at h4 ⊢; exact v2Rd32_mono h4 fun _ _ h5 => hD _ _ _ h5
          · rw [ite_eq_right hu2] at h4 ⊢
            refine v2Rd64_mono h4 fun _ _ h5 => v2Rd64_mono h5 fun _ _ h6 =>
              bm_v2Call0_mono (c0 (by decide) h6) fun _ ⟨kxs, hkxs⟩ => ⟨kxs, hXs (fun _ _ rc0 _ h7
                => by
                unfold v2IndBuildMinorIhAfterXs at h7 ⊢
                by_cases hrc0 : rc0 = 0#32
                · rw [ite_eq_left hrc0] at h7 ⊢
                  refine v2Call1_mono (c1 (by decide) h7) fun uv _ h8 => ?_
                  by_cases huv : uv ≠ 1#32
                  · rw [ite_eq_left huv] at h8 ⊢
                    exact hIhVal (fun _ _ _ h9 => hIhCln (fun _ _ _ h10 => ih hD h10) hD h9) h8
                  · rw [ite_eq_right huv] at h8 ⊢
                    exact hIhVal (fun _ _ _ h9 => hIhCln (fun _ _ _ h10 => ih hD h10) hD h9) h8
                · rw [ite_eq_right hrc0] at h7 ⊢
                  exact hIhVal (fun _ _ _ h8 => hIhCln (fun _ _ _ h9 => ih hD h9) hD h8) h7) hkxs⟩
      · rw [ite_eq_right hc] at h ⊢; exact hD _ _ _ h
  have hFin : ∀ {st rt cnm sh sn cur nbu capp nv Q mty rc m},
      v2IndBuildMinorFinish Γ1 st rt cnm sh sn cur nbu capp nv Q mty rc m →
      v2IndBuildMinorFinish Γ2 st rt cnm sh sn cur nbu capp nv Q mty rc m := by
    intro st rt cnm sh sn cur nbu capp nv Q mty rc m h; unfold v2IndBuildMinorFinish at h ⊢
    refine hDecO (fun _ h1 => hDecO (fun _ h2 => v2Call_mono (cG (by decide) h2) fun _ _ h3 =>
      v2Call_mono (cG (by decide) h3) fun _ _ h4 => v2Rd64_mono h4 fun _ _ h5 =>
        v2Wr64_mono h5 fun _ h6 => v2Wr64_mono h6 fun _ h7 =>
          v2Call_mono (cG (by decide) h7) fun _ _ h8 => ?_) h1) h
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at h8 ⊢; exact hDecO (fun _ h9 => h9) h8
    · rw [ite_eq_right hrc] at h8 ⊢
      refine v2Rd64_mono h8 fun _ _ h9 => v2Rd64_mono h9 fun _ _ h10 =>
        v2Call1_mono (c1 (by decide) h10) fun _ _ h11 =>
          v2Call1_mono (c1 (by decide) h11) fun mnm _ h12 => ?_
      by_cases hm : mnm = 0#64
      · rw [ite_eq_left hm] at h12 ⊢; exact v2Call_mono (cG (by decide) h12) fun _ _ h13 => h13
      · rw [ite_eq_right hm] at h12 ⊢
        exact v2Call1_mono (c1 (by decide) h12) fun _ _ h13 =>
          v2Call_mono (cG (by decide) h13) fun _ _ h14 =>
            v2Call_mono (cG (by decide) h14) fun _ _ h15 => h15
  have hTail : ∀ {st rt cnm sh sn cur nbu capp Q nv rc m},
      v2IndBuildMinorTail Γ1 st rt cnm sh sn cur nbu capp Q nv rc m →
      v2IndBuildMinorTail Γ2 st rt cnm sh sn cur nbu capp Q nv rc m := by
    intro st rt cnm sh sn cur nbu capp Q nv rc m h; unfold v2IndBuildMinorTail at h ⊢
    by_cases hrc : rc = 0#32
    · rw [ite_eq_left hrc] at h ⊢
      refine v2Call1_mono (c1 (by decide) h) fun mt1 _ h1 => ?_
      by_cases hmt : mt1 = 0#64
      · rw [ite_eq_left hmt] at h1 ⊢; exact hFin h1
      · rw [ite_eq_right hmt] at h1 ⊢
        exact v2Call1_mono (c1 (by decide) h1) fun _ _ h2 =>
          v2Call_mono (cG (by decide) h2) fun _ _ h3 => hFin h3
    · rw [ite_eq_right hrc] at h ⊢; exact hFin h
  have hAftVid : ∀ {st rt cnm nbu ac1 ac2 rc m}, (∀ c r m', ac1 c r m' → ac2 c r m') →
      v2IndBuildMinorAfterVid Γ1 st rt cnm nbu ac1 rc m →
      v2IndBuildMinorAfterVid Γ2 st rt cnm nbu ac2 rc m := by
    intro st rt cnm nbu ac1 ac2 rc m hA h; unfold v2IndBuildMinorAfterVid at h ⊢
    by_cases hrc : rc = 0#32
    · rw [ite_eq_left hrc] at h ⊢
      refine v2Rd64_mono h fun _ _ h1 => bm_v2Call0_mono (c0 (by decide) h1) fun _ h2 =>
        v2Rd64_mono h2 fun _ _ h3 => v2Rd64_mono h3 fun _ _ h4 =>
          v2Call1_mono (c1 (by decide) h4) fun ca0 _ h5 =>
            bm_v2Call0_mono (c0 (by decide) h5) fun _ h6 =>
              v2Rd64_mono h6 fun _ _ h7 => bm_v2Call0_mono (c0 (by decide) h7) fun _ h8 =>
                v2Rd64_mono h8 fun _ _ h9 => v2Call1_mono (c1 (by decide) h9) fun in0 _ h10 => ?_
      have hOnIn1 : ∀ {in1 m6},
          (let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV7 =>
            if ca0 = 0#64 ∨ intro = 0#64 then
              v2IndDecOpt Γ1 rt ca0 (v2IndDecOpt Γ1 rt intro (ac1 0#64 15#32)) mV7
            else v2Call1 Γ1 "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ())
              (fun cap mV8 => ac1 cap (if cap = 0#64 then 15#32 else 0#32) mV8) mV7
           if in1 ≠ 0#64 then v2Call1 Γ1 "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
             (rt, in1, nbu, st + 2608#64, ()) onIntro m6 else onIntro 0#64 m6) →
          (let onIntro : BitVec 64 → Mem 64 → Prop := fun intro mV7 =>
            if ca0 = 0#64 ∨ intro = 0#64 then
              v2IndDecOpt Γ2 rt ca0 (v2IndDecOpt Γ2 rt intro (ac2 0#64 15#32)) mV7
            else v2Call1 Γ2 "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ())
              (fun cap mV8 => ac2 cap (if cap = 0#64 then 15#32 else 0#32) mV8) mV7
           if in1 ≠ 0#64 then v2Call1 Γ2 "lk_v2_ind_mk_app_n" [i64, i64, i64, i64] i64
             (rt, in1, nbu, st + 2608#64, ()) onIntro m6 else onIntro 0#64 m6) := by
        intro in1 m6 h11
        have hIntro : ∀ {intro m7},
            (if ca0 = 0#64 ∨ intro = 0#64 then
              v2IndDecOpt Γ1 rt ca0 (v2IndDecOpt Γ1 rt intro (ac1 0#64 15#32)) m7
             else v2Call1 Γ1 "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ())
               (fun cap mV8 => ac1 cap (if cap = 0#64 then 15#32 else 0#32) mV8) m7) →
            (if ca0 = 0#64 ∨ intro = 0#64 then
              v2IndDecOpt Γ2 rt ca0 (v2IndDecOpt Γ2 rt intro (ac2 0#64 15#32)) m7
             else v2Call1 Γ2 "lk_expr_mk_app" [i64, i64, i64] i64 (rt, ca0, intro, ())
               (fun cap mV8 => ac2 cap (if cap = 0#64 then 15#32 else 0#32) mV8) m7) := by
          intro intro m7 h12
          by_cases hci : ca0 = 0#64 ∨ intro = 0#64
          · rw [ite_eq_left hci] at h12 ⊢
            exact hDecO (fun _ h13 => hDecO (fun _ h14 => hA _ _ _ h14) h13) h12
          · rw [ite_eq_right hci] at h12 ⊢
            exact v2Call1_mono (c1 (by decide) h12) fun _ _ h13 => hA _ _ _ h13
        by_cases hi1 : in1 ≠ 0#64
        · rw [ite_eq_left hi1] at h11 ⊢; exact v2Call1_mono (c1 (by decide) h11) fun _ _ h12 =>
          hIntro h12
        · rw [ite_eq_right hi1] at h11 ⊢; exact hIntro h11
      by_cases hi0 : in0 ≠ 0#64
      · rw [ite_eq_left hi0] at h10 ⊢
        exact v2Rd64_mono h10 fun _ _ h11 => v2Call1_mono (c1 (by decide) h11) fun _ _ h12 => hOnIn1
          h12
      · rw [ite_eq_right hi0] at h10 ⊢; exact hOnIn1 h10
    · rw [ite_eq_right hrc] at h ⊢; exact hA _ _ _ h
  rintro ⟨st, cnstr, ihs, ⟨⟩⟩ m Q X h; dsimp only [v2IndBuildMinorSpec] at h ⊢
  refine v2Rd64_mono h fun rt _ h0 => v2Wr32_mono h0 fun _ h1 =>
    v2Call1_mono (c1 (by decide) h1) fun cnm _ h2 => v2Rd64_mono h2 fun sh _ h3 =>
      v2Rd64_mono h3 fun sn _ h4 => bm_v2Call0_mono (c0 (by decide) h4) fun _ h5 =>
        v2Call1_mono (c1 (by decide) h5) fun cur0 _ h6 =>
          bm_v2Call0_mono (c0 (by decide) h6) fun _ ⟨kt, hkt⟩ => ⟨kt, hTele (fun cur nbu nu rc0 _ h7
            => by
            unfold v2IndBuildMinorAfterTele at h7 ⊢
            have hAV : ∀ {rc m1},
                v2IndBuildMinorAfterVid Γ1 st rt cnm nbu (fun capp rc2 mC =>
                  ∃ kih, v2IndBuildMinorIhLoop Γ1 st rt ihs nu
                    (v2IndBuildMinorTail Γ1 st rt cnm sh sn cur nbu capp Q) kih 0#64 0#64 rc2 mC)
                  rc m1 →
                v2IndBuildMinorAfterVid Γ2 st rt cnm nbu (fun capp rc2 mC =>
                  ∃ kih, v2IndBuildMinorIhLoop Γ2 st rt ihs nu
                    (v2IndBuildMinorTail Γ2 st rt cnm sh sn cur nbu capp Q) kih 0#64 0#64 rc2 mC)
                  rc m1 := fun hv =>
              hAftVid (fun _ _ _ ⟨kih, hkih⟩ => ⟨kih, hIhLp (fun _ _ _ ht => hTail ht) hkih⟩) hv
            by_cases hrc0 : rc0 = 0#32
            · rw [ite_eq_left hrc0] at h7 ⊢
              refine v2Call1_mono (c1 (by decide) h7) fun vid _ h8 => ?_
              by_cases hvid : vid ≠ 1#32
              · rw [ite_eq_left hvid] at h8 ⊢; exact hAV h8
              · rw [ite_eq_right hvid] at h8 ⊢; exact hAV h8
            · rw [ite_eq_right hrc0] at h7 ⊢; exact hAV h7) hkt⟩

private theorem bm_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0, fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem bm_fold_fn_has {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {pre suf : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hx0 : EnvXFree Γ₀) (hxf : S.XFree)
    (hnot : (suf.map Fn.name).contains f.name = false)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (foldFnEnv ro Ψ Γ₀ pre) f.body xs m Q (fun _ _ _ _ => False)) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: suf)).Has f.name S := by
  rw [foldFnEnv_append _ _ hx0, foldFnEnv]
  have hnin : f.name ∉ suf.map Fn.name := fun hm => by
    have ht := List.contains_iff_mem.mpr hm; rw [ht] at hnot; cases hnot
  intro xs m Q X hs
  have h1 : extendFnEnv ro Ψ (foldFnEnv ro Ψ Γ₀ pre) f f.name f.as f.rs xs m Q
      (fun _ _ _ _ => False) := by
    dsimp only [extendFnEnv]; rw [ite_eq_left rfl]
    exact ⟨rfl, rfl, bm_wp_to_wpRoInd (hwp xs m Q (hxf xs m Q X _ hs))⟩
  have h2 := (foldFnEnv_eq_of_not_mem (ro := ro) (Ψ := Ψ)
    (Γ := extendFnEnv ro Ψ (foldFnEnv ro Ψ Γ₀ pre) f) (fns := suf) hnin (as := f.as)
    (bs := f.rs) (xs := xs) (m := m) (P := Q) (E := fun _ _ _ _ => False)).mpr h1
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ X h2

public section

/-- **Compiled `lk_v2_ind_build_minor` Soundness CPS Spec Lift
(`v2Obs_canon_has_buildMinor_sound`):**
discharges `(sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
(v2IndBuildMinorSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))` directly from
`UnivV2SimpleIndSoundBuild.lk_v2_ind_build_minor_wp`! -/
theorem v2Obs_canon_has_buildMinor_sound (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
      (v2IndBuildMinorSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)) := by
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  let pre27 := sfV2IndPreFns.take 27
  let suf27 := sfV2IndPreFns.drop 28
  have hsp : sfV2IndPreFns = pre27 ++ lk_v2_ind_build_minor :: suf27 := by
    dsimp only [pre27, suf27, sfV2IndPreFns]; rfl
  have hPreEq : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro =
      foldFnEnv ro sfBotCodeSpec Γ2 (pre27 ++ lk_v2_ind_build_minor :: suf27) := by
    unfold sfV2IndCanonPreEnv sfV2IndPreEnv; rw [← hsp]
  rw [hPreEq]
  refine bm_fold_fn_has hx2 (fun _ _ _ _ _ h => h) (by decide) fun xs m Q hs => ?_
  have hAg : ∀ g ∈ bm_buildMinorCallees, ∀ as bs ys my P E,
      foldFnEnv ro sfBotCodeSpec Γ2 (pre27 ++ lk_v2_ind_build_minor :: suf27) g as bs ys my P E →
      foldFnEnv ro sfBotCodeSpec Γ2 pre27 g as bs ys my P E := by
    intro g hg as bs ys my P E h
    have hnot : ((lk_v2_ind_build_minor :: suf27).map Fn.name).contains g = false := by
      have hall : bm_buildMinorCallees.all
          (fun nm => !((lk_v2_ind_build_minor :: suf27).map Fn.name).contains nm) = true := by
        decide
      have h1 := List.all_eq_true.mp hall g hg
      simpa using h1
    have hnin : g ∉ (lk_v2_ind_build_minor :: suf27).map Fn.name := fun hm => by
      have ht := List.contains_iff_mem.mpr hm; rw [ht] at hnot; cases hnot
    rw [foldFnEnv_append _ _ hx2, foldFnEnv_eq_of_not_mem hnin] at h
    exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ _ E h
  exact UnivV2SimpleIndSoundBuild.lk_v2_ind_build_minor_wp (v2EnvSub_refl _) xs m Q _
    (bm_buildMinorSpec_restrict hAg xs m Q _ hs)

end

/-! ## 2. Non-Null `outIdxs` Valid-App Observation Walk (`v2Obs_validAppOut_walk`) -/

private theorem bm_bv64_mul8 (x : BitVec 64) : x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

private theorem bm_list_getD_eq {α : Type} {xs : List α} {i : Nat} {d : α} (h : i < xs.length) :
    xs.getD i d = xs[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem bm_validApp_unwind {Γc : Env} {st rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {F : Mem 64 → Prop}
    (hIsSc : Γc.Has "lk_is_scalar" lkIsScalarSpec) (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γc.Has "lk_ctor_get" lkCtorGetSpec) (hInv : v2HeapInv H R) :
    ∀ (e : LkExpr) (curP cnt : BitVec 64) (ta : List (BitVec 64)) (revEs : List LkExpr)
      (m : Mem 64) (onDone : BitVec 64 → BitVec 64 → Mem 64 → Prop) (onFail : Mem 64 → Prop),
      ta.length = 32 → cnt.toNat = revEs.length → cnt.toNat ≤ 32 →
      LiveExprIn H curP e → HeapReach H (rcSupp R) curP →
      (∀ i (hi : i < revEs.length) (hl : i < ta.length),
        LiveExprIn H (ta[i]'hl) (revEs[i]'hi) ∧ HeapReach H (rcSupp R) (ta[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      (∀ m', onFail m') →
      (∀ (headP cnt' : BitVec 64) (headE : LkExpr) (revEs' : List LkExpr) (ta' : List (BitVec 64))
          (m' : Mem 64),
        ta'.length = 32 → cnt'.toNat = revEs'.length → cnt'.toNat ≤ 32 →
        v2Obs_lkMkAppN headE revEs'.reverse = v2Obs_lkMkAppN e revEs.reverse →
        LiveExprIn H headP headE → HeapReach H (rcSupp R) headP →
        (∀ i (hi : i < revEs'.length) (hl : i < ta'.length),
          LiveExprIn H (ta'[i]'hl) (revEs'[i]'hi) ∧ HeapReach H (rcSupp R) (ta'[i]'hl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta' ⋆ F) m' →
        onDone headP cnt' m') →
      v2IndValidAppUnwind Γc st onDone onFail (v2Obs_appDepth e) curP cnt m := by
  intro e; induction e with
  | app fnE argE ihf _ =>
    intro curP cnt ta revEs m onDone onFail htaL hcntEq hcntLe hcurL hcurR htaLive hm hFail hDone
    rcases hcurL with ⟨fnP, argP, hcApp, hfnL, haL⟩
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcApp
    dsimp only [v2Obs_appDepth, v2IndValidAppUnwind]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcApp.2.1]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun tag m2 => tag = 5#32 ∧ m2 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcApp.2.1]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tag m2 ⟨htag, hm2⟩ => ?_
    cases htag; cases hm2; rw [ite_eq_right (by decide)]
    by_cases hlt32 : ¬ (cnt.ult 32#64 = true)
    · rw [ite_eq_left hlt32]; exact hFail m
    · rw [ite_eq_right hlt32]
      have hcntLt : cnt.toNat < 32 := by
        have h1 : cnt.ult 32#64 = true := Classical.not_not.mp hlt32
        simpa [BitVec.ult] using h1
      have ⟨eFn, _, _, hGetFn⟩ := v2_ctor_obj_cell64 (rt := rt) hcApp (k := 0) (by simp) (by simp)
      have ⟨eA, _, _, hGetA⟩ := v2_ctor_obj_cell64 (rt := rt) hcApp (k := 1) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun a mx => a = argP ∧ mx = m) hGet
        (hGetA (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun a mx ⟨haEq, hmx⟩ => ?_
      cases haEq; cases hmx
      have hIdxLt : cnt.toNat < ta.length := by omega
      have hAddr : st + 2096#64 + cnt * 8#64 = st + 2096#64 + BitVec.ofNat 64 (cnt.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (bm_bv64_mul8 cnt)
      obtain ⟨Ra, hS1, hS2⟩ := v2Obs_array64_split_idx ta (st + 2096#64) cnt.toNat hIdxLt argP
      refine ⟨ta[cnt.toNat]'hIdxLt, _, by rw [hAddr]; have h1 := hm; rw [hS1] at h1; fperm h1,
        fun m3 hm3 => ?_⟩
      rw [hAddr] at hm3
      let ta1 := ta.set cnt.toNat argP
      have hm3' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta1 ⋆ F) m3
        := by
        dsimp only [ta1]; rw [hS2]; fperm hm3
      have hLh3 := lkTwoZoneExt_to_liveHeapInv (by fperm hm3' :
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m3) hInv.1.2.2.2.2.2.1
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun f mx => f = fnP ∧ mx = m3) hGet
        (hGetFn (by decide) m3 hLh3 _ _ ⟨rfl, rfl⟩)) fun f mx ⟨hfEq, hmx⟩ => ?_
      cases hfEq; cases hmx
      have hCnt1 : (cnt + 1#64).toNat = cnt.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : cnt.toNat + 1 < 2 ^ 64)]
      refine ihf fnP (cnt + 1#64) ta1 (revEs ++ [argE]) m3 onDone onFail (by simp [ta1, htaL])
        (by simp [hCnt1, hcntEq]) (by omega) hfnL (TwoZoneReach.step hcurR eFn) (fun i hi hl => ?_)
        hm3' hFail fun hP c' hE rE' t' m' ht' hc' hle' hApp hHL hHR hL' hm' =>
        hDone hP c' hE rE' t' m' ht' hc' hle' (by simpa [List.reverse_append, v2Obs_lkMkAppN] using
          hApp)
          hHL hHR hL' hm'
      by_cases hiC : i = cnt.toNat
      · subst hiC
        have hE : (revEs ++ [argE])[cnt.toNat]'hi = argE := by
          simp only [List.getElem_append_right (by omega : revEs.length ≤ cnt.toNat)]
          have hz : cnt.toNat - revEs.length = 0 := by omega
          simp [hz]
        rw [hE, List.getElem_set_self]; exact ⟨haL, TwoZoneReach.step hcurR eA⟩
      · have hi0 : i < revEs.length := by simp at hi; omega
        rw [List.getElem_append_left hi0, List.getElem_set_ne (Ne.symm hiC)]
        exact htaLive i hi0 _
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    intro curP cnt ta revEs m onDone onFail htaL hcntEq hcntLe hcurL hcurR htaLive hm _ hDone
    dsimp only [v2Obs_appDepth, v2IndValidAppUnwind]
    obtain ⟨_, hcurNs, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hcurL
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm :
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ _) m) hInv.1.2.2.2.2.2.1
    obtain ⟨hdr, _, htgEq, _, _, hmHdr⟩ := liveCtor_sep hLh hcCur
    have hNe5 : tg ≠ 5 := by
      have hTE : ∀ t0 objs0 sc0, LkTwoZoneCtor H LkPersistMap.empty curP t0 objs0 sc0 →
          tg = t0 := fun t0 objs0 sc0 hc0 => by
        rcases hcCur.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp, _⟩
        · rcases hc0.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩
          · rw [ho1] at ho2; cases ho2; omega
          · cases hp2
        · cases hp
      first
      | (rcases hcurL with ⟨_, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hcurL with ⟨_, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hcurL with ⟨_, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
      | (rcases hcurL with ⟨_, _, _, _, hc0, _⟩; have := hTE _ _ _ hc0; omega)
    refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
      (by dsimp only [lkIsScalarSpec]; rw [hcurNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
    cases hsc; cases hm1; rw [ite_eq_right (by decide)]
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun tag m2 => tag = BitVec.ofNat 32 tg ∧ m2 = m) hTag
      (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcurNs]; decide)]
          refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htgEq]))
      fun tag m2 ⟨htag, hm2⟩ => ?_
    cases htag; cases hm2
    have hlt256 : tg < 256 := by rw [← htgEq]; exact hdr.tag.isLt
    have hBvNe5 : BitVec.ofNat 32 tg ≠ 5#32 := fun h => hNe5 (by
      have h1 := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (by omega : tg < 2 ^ 32)] at h1; exact h1)
    exact ⟨hBvNe5, hDone curP cnt _ revEs ta m htaL hcntEq hcntLe rfl hcurL hcurR htaLive hm⟩

private theorem bm_validApp_rev {st rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {F : Mem 64 → Prop} :
    ∀ (k : Nat) (lo hi : BitVec 64) (ta : List (BitVec 64)) (es : List LkExpr) (m : Mem 64)
      (Q : Mem 64 → Prop),
      lo.toNat ≤ hi.toNat → hi.toNat ≤ es.length → es.length ≤ 32 → ta.length = 32 →
      hi.toNat - lo.toNat ≤ 2 * k + 1 →
      (∀ i (hiE : i < es.length) (hl : i < ta.length),
        LiveExprIn H (ta[i]'hl) (es[i]'hiE) ∧ HeapReach H (rcSupp R) (ta[i]'hl)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      (∀ (ta' : List (BitVec 64)) (es' : List LkExpr) (m' : Mem 64),
        ta'.length = 32 → es'.length = es.length →
        (∀ i (h1 : i < es.length) (h2 : i < es'.length),
          es'[i]'h2 = if lo.toNat ≤ i ∧ i < hi.toNat then
            es.getD (lo.toNat + hi.toNat - 1 - i) (.bvar 0) else es[i]'h1) →
        (∀ i (hiE : i < es'.length) (hl : i < ta'.length),
          LiveExprIn H (ta'[i]'hl) (es'[i]'hiE) ∧ HeapReach H (rcSupp R) (ta'[i]'hl)) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta' ⋆ F) m' →
        Q m') →
      v2IndValidAppRev st Q k lo hi m := by
  intro k; induction k with
  | zero =>
    intro lo hi ta es m Q hle hhi hes htaL hbd htaLive hm hQ
    have hNotLt : ¬ ((lo + 1#64).ult hi = true) := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
      simp [Nat.mod_eq_of_lt (by omega : lo.toNat + 1 < 2 ^ 64)]; omega
    refine ⟨hNotLt, hQ ta es m htaL rfl (fun i h1 _ => ?_) htaLive hm⟩
    by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
    · rw [ite_eq_left hIn, bm_list_getD_eq (by omega)]; congr 1; omega
    · rw [ite_eq_right hIn]
  | succ k ih =>
    intro lo hi ta es m Q hle hhi hes htaL hbd htaLive hm hQ
    unfold v2IndValidAppRev
    by_cases hlt : (lo + 1#64).ult hi = true
    · rw [ite_eq_left hlt]
      have hlo1 : (lo + 1#64).toNat = lo.toNat + 1 := by
        rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : lo.toNat + 1 < 2 ^ 64)]
      have hSpan : lo.toNat + 1 < hi.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
      have hHi1 : (hi - 1#64).toNat = hi.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hloLt : lo.toNat < ta.length := by omega
      have hhiLt : hi.toNat - 1 < ta.length := by omega
      have hAddrLo : st + 2096#64 + lo * 8#64 = st + 2096#64 + BitVec.ofNat 64 (lo.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (bm_bv64_mul8 lo)
      have hAddrHi : st + 2096#64 + (hi - 1#64) * 8#64 =
          st + 2096#64 + BitVec.ofNat 64 ((hi.toNat - 1) * 8) := by
        rw [← hHi1]; exact congrArg (st + 2096#64 + ·) (bm_bv64_mul8 (hi - 1#64))
      let sw := ta[lo.toNat]'hloLt; let hv := ta[hi.toNat - 1]'hhiLt
      obtain ⟨Rlo, hLo1, hLo2⟩ := v2Obs_array64_split_idx ta (st + 2096#64) lo.toNat hloLt hv
      obtain ⟨Rhi0, hHi0, _⟩ := v2Obs_array64_split_idx ta (st + 2096#64) (hi.toNat - 1) hhiLt sw
      have hmLo : (cell64 (st + 2096#64 + lo * 8#64) sw ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rlo ⋆ F)) m := by
        rw [hAddrLo]; have h1 := hm; rw [hLo1] at h1; fperm h1
      have hmHi0 : (cell64 (st + 2096#64 + (hi - 1#64) * 8#64) hv ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rhi0 ⋆ F)) m := by
        rw [hAddrHi]; have h1 := hm; rw [hHi0] at h1; fperm h1
      refine ⟨sw, _, hmLo, ⟨hv, _, hmHi0, ⟨sw, _, hmLo, fun m1 hm1 => ?_⟩⟩⟩
      rw [hAddrLo] at hm1
      let ta1 := ta.set lo.toNat hv
      have hm1' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta1 ⋆ F) m1
        := by
        dsimp only [ta1]; rw [hLo2]; fperm hm1
      have hhiLt1 : hi.toNat - 1 < ta1.length := by simp [ta1, htaL]; omega
      obtain ⟨Rhi1, hHi1a, hHi1b⟩ :=
        v2Obs_array64_split_idx ta1 (st + 2096#64) (hi.toNat - 1) hhiLt1 sw
      refine ⟨ta1[hi.toNat - 1]'hhiLt1, _,
        (by rw [hAddrHi]; have h1 := hm1'; rw [hHi1a] at h1; fperm h1),
        fun m2 hm2 => ?_⟩
      rw [hAddrHi] at hm2
      let ta2 := ta1.set (hi.toNat - 1) sw
      have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 (st + 2096#64) ta2 ⋆ F) m2
        := by
        dsimp only [ta2]; rw [hHi1b]; fperm hm2
      let es1 := (es.set lo.toNat (es[hi.toNat - 1]'(by omega))).set (hi.toNat - 1)
        (es[lo.toNat]'(by omega))
      have hes1L : es1.length = es.length := by simp [es1]
      have hta2Live : ∀ i (hiE : i < es1.length) (hl : i < ta2.length),
          LiveExprIn H (ta2[i]'hl) (es1[i]'hiE) ∧ HeapReach H (rcSupp R) (ta2[i]'hl) := by
        intro i hiE hl
        by_cases h1 : i = hi.toNat - 1
        · subst h1; simp only [ta2, ta1, es1, List.getElem_set_self]
          exact htaLive lo.toNat (by omega) hloLt
        · by_cases h2 : i = lo.toNat
          · subst h2
            simp only [ta2, ta1, es1, List.getElem_set_ne (Ne.symm h1), List.getElem_set_self]
            exact htaLive (hi.toNat - 1) (by omega) hhiLt
          · simp only [ta2, ta1, es1, List.getElem_set_ne (Ne.symm h1),
              List.getElem_set_ne (Ne.symm h2)]
            exact htaLive i _ _
      refine ih (lo + 1#64) (hi - 1#64) ta2 es1 m2 Q (by omega) (by omega) (by omega)
        (by simp [ta2, ta1, htaL]) (by omega) hta2Live hm2' fun ta' es' m' hta'L hes'L hMap hL' hm'
          =>
        hQ ta' es' m' hta'L (hes'L.trans hes1L) (fun i h1 h2 => ?_) hL' hm'
      have hM := hMap i (hes1L.symm ▸ h1) h2
      by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
      · rw [ite_eq_left hIn, bm_list_getD_eq (by omega)]
        by_cases hInner : (lo + 1#64).toNat ≤ i ∧ i < (hi - 1#64).toNat
        · rw [ite_eq_left hInner, bm_list_getD_eq (by omega)] at hM; rw [hM]
          have hIdx : (lo + 1#64).toNat + (hi - 1#64).toNat - 1 - i = lo.toNat + hi.toNat - 1 - i :=
            by
            omega
          simp only [es1, hIdx, List.getElem_set_ne (by omega : hi.toNat - 1 ≠ lo.toNat + hi.toNat -
            1 - i),
            List.getElem_set_ne (by omega : lo.toNat ≠ lo.toNat + hi.toNat - 1 - i)]
        · rw [ite_eq_right hInner] at hM; rw [hM]
          by_cases hiLo : i = lo.toNat
          · subst hiLo
            have hEq : lo.toNat + hi.toNat - 1 - lo.toNat = hi.toNat - 1 := by omega
            simp only [es1, hEq, List.getElem_set_ne (by omega : hi.toNat - 1 ≠ lo.toNat),
              List.getElem_set_self]
          · have hiHi : i = hi.toNat - 1 := by omega
            subst hiHi
            have hEq : lo.toNat + hi.toNat - 1 - (hi.toNat - 1) = lo.toNat := by omega
            simp only [es1, hEq, List.getElem_set_self]
      · rw [ite_eq_right hIn]
        rw [ite_eq_right (by omega : ¬ ((lo + 1#64).toNat ≤ i ∧ i < (hi - 1#64).toNat))] at hM
        rw [hM]; simp only [es1, List.getElem_set_ne (by omega : hi.toNat - 1 ≠ i),
          List.getElem_set_ne (by omega : lo.toNat ≠ i)]
    · rw [ite_eq_right hlt]
      have hSpan : hi.toNat ≤ lo.toNat + 1 := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add] at hlt
        simp [Nat.mod_eq_of_lt (by omega : lo.toNat + 1 < 2 ^ 64)] at hlt; omega
      refine hQ ta es m htaL rfl (fun i h1 _ => ?_) htaLive hm
      by_cases hIn : lo.toNat ≤ i ∧ i < hi.toNat
      · rw [ite_eq_left hIn, bm_list_getD_eq (by omega)]; congr 1; omega
      · rw [ite_eq_right hIn]

private theorem bm_validApp_params {Γc : Env}
    {st rt pool nparams indName indConst nindices : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {parFids : List LkName} {argEs : List LkExpr} {F : Mem 64 → Prop}
    (hEqv : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec) (hInv : v2HeapInv H R)
    (hnpLe : nparams.toNat ≤ 16) (hParLen : params.length = 16) (htaL : ta.length = 32)
    (hFidsLen : parFids.length = nparams.toNat) (hArgLen : nparams.toNat ≤ argEs.length)
    (hParLive : ∀ k (hk : k < nparams.toNat) (hl : k < params.length),
      LiveExprIn H (params[k]'hl) (.fvar (parFids[k]'(by omega))) ∧
      HeapReach H (rcSupp R) (params[k]'hl))
    (hArgLive : ∀ k (hk : k < argEs.length) (hl : k < ta.length),
      LiveExprIn H (ta[k]'hl) (argEs[k]'hk) ∧ HeapReach H (rcSupp R) (ta[k]'hl)) :
    ∀ (k : Nat) (i : BitVec 64) (m : Mem 64)
      (onDone : BitVec 64 → Mem 64 → Prop) (onRet : BitVec 32 → Mem 64 → Prop),
      i.toNat ≤ nparams.toNat → nparams.toNat - i.toNat ≤ k →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m →
      (∀ rc m', rc ≠ 1#32 → onRet rc m') →
      (∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m' →
        (∀ j, i.toNat ≤ j → ∀ (hj2 : j < nparams.toNat),
          argEs[j]'(by omega) = .fvar (parFids[j]'(by omega))) →
        onDone nparams m') →
      v2IndValidAppParams Γc st onDone onRet k i m := by
  intro k; induction k with
  | zero =>
    intro i m onDone _ hiLe hbd hm _ hDone
    have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by omega)
    rw [hiEq]; exact ⟨nparams, _, by fperm hm, by simp [BitVec.ult], hDone m hm fun _ h1 h2 => by
      omega⟩
  | succ k ih =>
    intro i m onDone onRet hiLe hbd hm hRet hDone
    unfold v2IndValidAppParams; refine ⟨nparams, _, by fperm hm, ?_⟩; dsimp only
    by_cases hlt : i.ult nparams = true
    · rw [ite_eq_left hlt]
      have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult] using hlt
      have hPiLt : i.toNat < params.length := by omega
      have hAiLt : i.toNat < ta.length := by omega
      have hAddrP : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 272#64 + ·) (bm_bv64_mul8 i)
      have hAddrA : st + 2096#64 + i * 8#64 = st + 2096#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (bm_bv64_mul8 i)
      obtain ⟨Rp, hP1, _⟩ := v2Obs_array64_split_idx params (st + 272#64) i.toNat hPiLt 0#64
      obtain ⟨Ra, hA1, _⟩ := v2Obs_array64_split_idx ta (st + 2096#64) i.toNat hAiLt 0#64
      refine ⟨rt, _, by fperm hm, ⟨pool, _, by fperm hm,
        ⟨params[i.toNat]'hPiLt, _, by rw [hAddrP]; have h1 := hm; rw [hP1] at h1; fperm h1,
         ⟨ta[i.toNat]'hAiLt, _, by rw [hAddrA]; have h1 := hm; rw [hA1] at h1; fperm h1, ?_⟩⟩⟩⟩
      dsimp only
      refine v2Call1_mono (v2Obs_twoZoneExt_expr_eqv hEqv hInv
        (hParLive i.toNat hiLt hPiLt).1 (hParLive i.toNat hiLt hPiLt).2
        (hArgLive i.toNat (by omega) hAiLt).1 (hArgLive i.toNat (by omega) hAiLt).2
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta ⋆ F)) m))
        fun peq m2 ⟨hm2', hpeq⟩ => ?_
      have hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆ F) m2 := by fperm hm2'
      by_cases h2 : peq = 2#32
      · rw [ite_eq_left h2]; exact hRet 2#32 m2 (by decide)
      · rw [ite_eq_right h2]
        by_cases h0 : peq = 0#32
        · rw [ite_eq_left h0]; exact hRet 0#32 m2 (by decide)
        · rw [ite_eq_right h0]
          have hEqvT : (LkExpr.fvar (parFids[i.toNat]'(by omega))).eqv
              (argEs[i.toNat]'(by omega)) = true := by
            rcases hpeq with rfl | rfl
            · cases h : (LkExpr.fvar (parFids[i.toNat]'(by omega))).eqv
                  (argEs[i.toNat]'(by omega))
              · simp [h] at h0
              · rfl
            · exact absurd rfl h2
          have hArgEq : argEs[i.toNat]'(by omega) = .fvar (parFids[i.toNat]'(by omega)) := by
            cases hA : argEs[i.toNat]'(by omega) with
            | fvar _ =>
              rw [hA] at hEqvT; simp only [LkExpr.eqv, LkExpr.eqWith, beq_iff_eq] at hEqvT
              rw [hEqvT]
            | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
              | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
              rw [hA] at hEqvT; simp [LkExpr.eqv, LkExpr.eqWith] at hEqvT
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
          exact ih (i + 1#64) m2 onDone onRet (by omega) (by omega) hm2 hRet
            fun m' hm' hRest => hDone m' hm' fun j hj1 hj2 => by
              by_cases hji : j = i.toNat
              · subst hji; exact hArgEq
              · exact hRest j (by omega) hj2
    · rw [ite_eq_right hlt]
      have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega)
      subst hiEq; exact hDone m hm fun _ h1 h2 => by omega

private theorem bm_validApp_idxs_out {Γc : Env}
    {st rt pool nparams indName indConst nindices cnt outIdxs : BitVec 64}
    {params ta : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {indNm : LkName} {argEs : List LkExpr} {F : Mem 64 → Prop}
    (hCal : V2IndObsPosHelperCallees Γc) (hInv : v2HeapInv H R) (houtNe : outIdxs ≠ 0#64)
    (hFrOf : ∀ out' : List (BitVec 64), out'.length = 16 →
      LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
        array64 outIdxs out' ⋆ F))
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (htaL : ta.length = 32) (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hcntEq : cnt.toNat = argEs.length) (hcntSum : cnt.toNat = nparams.toNat + nindices.toNat)
    (hArgLive : ∀ k (hk : k < argEs.length) (hl : k < ta.length),
      LiveExprIn H (ta[k]'hl) (argEs[k]'hk) ∧ HeapReach H (rcSupp R) (ta[k]'hl)) :
    ∀ (k : Nat) (i : BitVec 64) (out : List (BitVec 64)) (m : Mem 64)
      (Q : Post [i32]),
      out.length = 16 → nparams.toNat ≤ i.toNat → i.toNat ≤ cnt.toNat → cnt.toNat - i.toNat ≤ k →
      (∀ q (_hq : q < i.toNat - nparams.toNat) (hql : q < out.length) (hqa : nparams.toNat + q <
        argEs.length),
        LiveExprIn H (out[q]'hql) (argEs[nparams.toNat + q]'hqa) ∧
        HeapReach H (rcSupp R) (out[q]'hql)) →
      (∀ q (_hq : q < i.toNat - nparams.toNat) (hqa : nparams.toNat + q < argEs.length),
        v2Obs_lkExprHasOcc indNm (argEs[nparams.toNat + q]'hqa) = false) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
        array64 outIdxs out ⋆ F) m →
      (∀ rc m', rc ≠ 1#32 → Q (rc, ()) m') →
      (∀ (out' : List (BitVec 64)) (m' : Mem 64),
        out'.length = 16 →
        (∀ q (_hq : q < nindices.toNat) (hql : q < out'.length),
          LiveExprIn H (out'[q]'hql) (argEs[nparams.toNat + q]'(by omega)) ∧
          HeapReach H (rcSupp R) (out'[q]'hql)) →
        (∀ q (_hq : q < nindices.toNat),
          v2Obs_lkExprHasOcc indNm (argEs[nparams.toNat + q]'(by omega)) = false) →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
          array64 outIdxs out' ⋆ F) m' →
        Q (1#32, ()) m') →
      v2IndValidAppIdxs Γc st cnt outIdxs Q k i m := by
  intro k; induction k with
  | zero =>
    intro i out m Q houtL hiGe hiLe hbd hOutLive hNoPrev hm _ hDone
    have hNotLt : ¬ (i.ult cnt = true) := by simp [BitVec.ult]; omega
    exact ⟨hNotLt, hDone out m houtL (fun q hq hql => hOutLive q (by omega) hql (by omega))
      (fun q hq => hNoPrev q (by omega) (by omega)) hm⟩
  | succ k ih =>
    intro i out m Q houtL hiGe hiLe hbd hOutLive hNoPrev hm hFail hDone
    unfold v2IndValidAppIdxs
    by_cases hlt : i.ult cnt = true
    · rw [ite_eq_left hlt]
      have hiLt : i.toNat < cnt.toNat := by simpa [BitVec.ult] using hlt
      have hAiLt : i.toNat < ta.length := by omega
      have hAddrA : st + 2096#64 + i * 8#64 = st + 2096#64 + BitVec.ofNat 64 (i.toNat * 8) :=
        congrArg (st + 2096#64 + ·) (bm_bv64_mul8 i)
      obtain ⟨Ra, hA1, _⟩ := v2Obs_array64_split_idx ta (st + 2096#64) i.toNat hAiLt 0#64
      refine ⟨rt, _, by fperm hm, ⟨pool, _, by fperm hm, ⟨indName, _, by fperm hm,
        ⟨ta[i.toNat]'hAiLt, _, by rw [hAddrA]; have h1 := hm; rw [hA1] at h1; fperm h1, ?_⟩⟩⟩⟩
      dsimp only
      obtain ⟨hAiL, hAiR⟩ := hArgLive i.toNat (by omega) hAiLt
      refine v2Call1_mono (v2Obs_hasOcc_walk hCal hInv (hFrOf out houtL) hIndNm hIndNmR hAiL hAiR
        (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta ⋆ array64 outIdxs out ⋆ F)) m))
        fun ho m1 ⟨hm1', _, hno⟩ => ?_
      have hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
        array64 outIdxs out ⋆ F) m1 := by fperm hm1'
      by_cases h2 : ho = 2#32
      · rw [ite_eq_left h2]; exact hFail 2#32 m1 (by decide)
      · rw [ite_eq_right h2]
        by_cases h0 : ho ≠ 0#32
        · rw [ite_eq_left h0]; exact hFail 0#32 m1 (by decide)
        · rw [ite_eq_right h0, ite_eq_right houtNe]
          have hNoI : v2Obs_lkExprHasOcc indNm (argEs[i.toNat]'(by omega)) = false :=
            hno (Classical.not_not.mp h0)
          have hSubNat : (i - nparams).toNat = i.toNat - nparams.toNat :=
            BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)
          have hqLt : i.toNat - nparams.toNat < out.length := by omega
          have hAddrO : outIdxs + (i - nparams) * 8#64 =
              outIdxs + BitVec.ofNat 64 ((i.toNat - nparams.toNat) * 8) := by
            rw [← hSubNat]; exact congrArg (outIdxs + ·) (bm_bv64_mul8 (i - nparams))
          obtain ⟨Ro, hO1, hO2⟩ := v2Obs_array64_split_idx out outIdxs (i.toNat - nparams.toNat)
            hqLt (ta[i.toNat]'hAiLt)
          refine ⟨nparams, _, by fperm hm1,
            ⟨ta[i.toNat]'hAiLt, _, by rw [hAddrA]; have h1 := hm1; rw [hA1] at h1; fperm h1,
             ⟨out[i.toNat - nparams.toNat]'hqLt, _,
              by rw [hAddrO]; have h1 := hm1; rw [hO1] at h1; fperm h1, fun m2 hm2 => ?_⟩⟩⟩
          rw [hAddrO] at hm2
          let out1 := out.set (i.toNat - nparams.toNat) (ta[i.toNat]'hAiLt)
          have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
            array64 outIdxs out1 ⋆ F) m2 := by
            dsimp only [out1]; rw [hO2]; fperm hm2
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
          refine ih (i + 1#64) out1 m2 Q (by simp [out1, houtL]) (by omega) (by omega) (by omega)
            (fun q hq hql hqa => ?_) (fun q hq hqa => ?_) hm2' hFail hDone
          · by_cases hqe : q = i.toNat - nparams.toNat
            · subst hqe
              have hEqIdx : nparams.toNat + (i.toNat - nparams.toNat) = i.toNat := by omega
              simp only [out1, List.getElem_set_self, hEqIdx]; exact ⟨hAiL, hAiR⟩
            · simp only [out1, List.getElem_set_ne (Ne.symm hqe)]
              exact hOutLive q (by omega) (by simp [out1] at hql; exact hql) hqa
          · by_cases hqe : q = i.toNat - nparams.toNat
            · subst hqe
              have hEqIdx : nparams.toNat + (i.toNat - nparams.toNat) = i.toNat := by omega
              simp only [hEqIdx]; exact hNoI
            · exact hNoPrev q (by omega) hqa
    · rw [ite_eq_right hlt]
      have hge : cnt.toNat ≤ i.toNat := by simp [BitVec.ult] at hlt; omega
      exact hDone out m houtL (fun q hq hql => hOutLive q (by omega) hql (by omega))
        (fun q hq => hNoPrev q (by omega) (by omega)) hm

public section

/-- **Compiled `lk_v2_ind_is_valid_app` Observation Walk for Non-Null `outIdxs`
(`v2Obs_validAppOut_walk`):** walks all 4 loops of `v2IndIsValidAppSpec` conjoined with
`lkV2IndIsValidAppSpec` when `outIdxs ≠ 0#64` (`st + 2352#64` or `st + 2480#64`), proving on
`res = 1#32` BOTH the exact syntactic form of `tE` AND live index expressions in
  `out'[0..nindices)`! -/
theorem v2Obs_validAppOut_walk {Γc : Env}
    {st rt pool nparams indName indConst nindices t outIdxs : BitVec 64}
    {params ta out0 : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {R : Bag}
    {lps parFids : List LkName} {indNm : LkName} {tE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hEqvH : Γc.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (houtNe : outIdxs ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hniLe : nindices.toNat ≤ 16)
    (hParLen : params.length = 16) (htaL : ta.length = 32) (houtL : out0.length = 16)
    (hFidsLen : parFids.length = nparams.toNat)
    (hInv : v2HeapInv H R)
    (htL : LiveExprIn H t tE) (htR : HeapReach H (rcSupp R) t)
    (hIcL : LiveExprIn H indConst (.const indNm (lps.map LkLevel.param)))
    (hIcR : HeapReach H (rcSupp R) indConst)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (hParLive : ∀ k (hk : k < nparams.toNat) (hl : k < params.length),
      LiveExprIn H (params[k]'hl) (.fvar (parFids[k]'(by omega))) ∧
      HeapReach H (rcSupp R) (params[k]'hl))
    (hFrOf : ∀ (ta' out' : List (BitVec 64)), ta'.length = 32 → out'.length = 16 →
      LkExtFramed ext (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
        cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
        cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
        array64 (st + 2096#64) ta' ⋆ array64 outIdxs out' ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
      cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
      array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta ⋆
      array64 outIdxs out0 ⋆ F) m) :
    v2Call1 Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] i32 (st, t, outIdxs, ())
      (fun res m' =>
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) ∧
        ∃ ta' out', ta'.length = 32 ∧ out'.length = 16 ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
            cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
            cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
            array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆
            array64 outIdxs out' ⋆ F) m' ∧
          (res = 1#32 → ∃ idxEs : List LkExpr,
            idxEs.length = nindices.toNat ∧
            tE = v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param))
              (parFids.map LkExpr.fvar ++ idxEs) ∧
            (∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false) ∧
            (∀ q (_hq : q < nindices.toNat) (hql : q < out'.length) (hqi : q < idxEs.length),
              LiveExprIn H (out'[q]'hql) (idxEs[q]'hqi) ∧
              HeapReach H (rcSupp R) (out'[q]'hql)))) m := by
  have hCal' := hCal
  obtain ⟨_, hConj, _, _, hVaSpec, hVaSafe, hIsSc, hTag, hGet, _, _, _, _⟩ := hCal'
  let P_mem : Post [i32] := fun r m' =>
    (r.1 = 0#32 ∨ r.1 = 1#32 ∨ r.1 = 2#32) ∧
    ∃ ta' out', ta'.length = 32 ∧ out'.length = 16 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
        array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆
        array64 outIdxs out' ⋆ F) m'
  let P_sem : Post [i32] := fun r m' =>
    r.1 = 1#32 →
      ∃ ta' out', ∃ idxEs : List LkExpr, ta'.length = 32 ∧ out'.length = 16 ∧
        idxEs.length = nindices.toNat ∧
        tE = v2Obs_lkMkAppN (.const indNm (lps.map LkLevel.param))
          (parFids.map LkExpr.fvar ++ idxEs) ∧
        (∀ ie ∈ idxEs, v2Obs_lkExprHasOcc indNm ie = false) ∧
        (∀ q (_hq : q < nindices.toNat) (hql : q < out'.length) (hqi : q < idxEs.length),
          LiveExprIn H (out'[q]'hql) (idxEs[q]'hqi) ∧
          HeapReach H (rcSupp R) (out'[q]'hql)) ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta' ⋆
          array64 outIdxs out' ⋆ F) m'
  have hSafe : Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, outIdxs, ()) m
      P_mem (fun _ _ _ _ => False) :=
    hVaSafe (st, t, outIdxs, ()) m P_mem _
      ⟨rt, pool, nparams, indName, indConst, nindices, params, ta, out0, H, ext, R, tE,
       .const indNm (lps.map LkLevel.param), indNm, F,
       hnpLe, hniLe, hParLen, htaL, fun _ => ⟨by omega, by omega⟩,
       hInv, htL, htR, hIcL, hIcR, hIndNm, hIndNmR,
       fun k hk hl => ⟨_, (hParLive k hk hl).1, (hParLive k hk hl).2⟩,
       (by
         rw [ite_eq_right houtNe]
         exact fun q c hq mx hmx => hFrOf ta out0 htaL houtL q c hq mx (by fperm hmx)),
       by rw [ite_eq_right houtNe]; fperm hm,
       fun res ta' out' m' hres hta'L hout'L _ hm' =>
         ⟨hres, ta', out', hta'L, by omega, by rw [ite_eq_right houtNe] at hm'; fperm hm'⟩⟩
  have hSem : Γc "lk_v2_ind_is_valid_app" [i64, i64, i64] [i32] (st, t, outIdxs, ()) m
      P_sem (fun _ _ _ _ => False) := by
    refine hVaSpec (st, t, outIdxs, ()) m P_sem _ ?_
    dsimp only [v2IndIsValidAppSpec]
    refine ⟨nparams, _, by fperm hm, ⟨nindices, _, by fperm hm, ⟨v2Obs_appDepth tE, ?_⟩⟩⟩
    refine bm_validApp_unwind hIsSc hTag hGet hInv tE t 0#64 ta [] m _ _ htaL rfl (by decide)
      htL htR (fun _ hi _ => nomatch hi) (by fperm hm) (fun _ h1 => absurd h1 (by decide))
      fun headP cnt headE revEs ta1 m1 hta1L hcntEq hcntLe hAppEq hHeadL hHeadR hta1Live hm1 => ?_
    by_cases hNeCnt : cnt ≠ nparams + nindices
    · rw [ite_eq_left hNeCnt]; intro h1; exact absurd h1 (by decide)
    · rw [ite_eq_right hNeCnt]
      have hCntSum : cnt = nparams + nindices := Classical.not_not.mp hNeCnt
      have hCntNat : cnt.toNat = nparams.toNat + nindices.toNat := by
        rw [hCntSum, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨cnt.toNat, bm_validApp_rev cnt.toNat 0#64 cnt ta1 revEs m1 _
        (Nat.zero_le _) (by omega) (by omega) hta1L (by omega) hta1Live
        (by fperm hm1) fun ta2 argEs m2 hta2L hargLen hRevMap hta2Live hm2 => ?_⟩
      have hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆
          array64 outIdxs out0 ⋆ F) m2 := by fperm hm2
      have hArgEqRev : argEs = revEs.reverse := by
        apply List.ext_getElem (by simp [hargLen])
        intro i hi1 hi2
        have hM := hRevMap i (by omega) hi1
        have hIn : (0#64 : BitVec 64).toNat ≤ i ∧ i < cnt.toNat := by simp; omega
        rw [ite_eq_left hIn, bm_list_getD_eq (by simp; omega)] at hM
        rw [hM, List.getElem_reverse]; congr 1; simp; omega
      refine ⟨rt, _, by fperm hm2', ⟨pool, _, by fperm hm2', ⟨indConst, _, by fperm hm2', ?_⟩⟩⟩
      dsimp only
      refine v2Call1_mono (v2Obs_twoZoneExt_expr_eqv hEqvH hInv hHeadL hHeadR hIcL hIcR
        (by fperm hm2' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
           cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) indConst ⋆
           cell64 (st + 216#64) nindices ⋆ array64 (st + 272#64) params ⋆
           array64 (st + 2096#64) ta2 ⋆ array64 outIdxs out0 ⋆ F)) m2))
        fun heq m3 ⟨hm3', hheq⟩ => ?_
      have hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) indConst ⋆ cell64 (st + 216#64) nindices ⋆
          array64 (st + 272#64) params ⋆ array64 (st + 2096#64) ta2 ⋆
          array64 outIdxs out0 ⋆ F) m3 := by fperm hm3'
      by_cases h2 : heq = 2#32
      · rw [ite_eq_left h2]; intro h1; exact absurd h1 (by decide)
      · rw [ite_eq_right h2]
        by_cases h0 : heq = 0#32
        · rw [ite_eq_left h0]; intro h1; exact absurd h1 (by decide)
        · rw [ite_eq_right h0]
          have hHeadEq : headE = .const indNm (lps.map LkLevel.param) := by
            apply v2Obs_eqv_const_inv
            rcases hheq with rfl | rfl
            · cases h : headE.eqv (.const indNm (lps.map LkLevel.param))
              · simp [h] at h0
              · rfl
            · exact absurd rfl h2
          refine ⟨nparams.toNat, bm_validApp_params (F := array64 outIdxs out0 ⋆ F)
            hEqvH hInv hnpLe hParLen hta2L hFidsLen (by omega) hParLive hta2Live
            nparams.toNat 0#64 m3 _ _ (Nat.zero_le _) (by simp) (by fperm hm3)
            (fun rc _ hne h1 => absurd h1 hne) fun m4 hm4 hParEqs => ?_⟩
          refine ⟨nindices.toNat, bm_validApp_idxs_out hCal hInv houtNe
            (fun out' ho' => hFrOf ta2 out' hta2L ho') hIndNm hIndNmR hta2L hnpLe hniLe
            (by omega) hCntNat hta2Live nindices.toNat nparams out0 m4 P_sem houtL
            (Nat.le_refl _) (by omega) (by omega) (fun _ hq _ _ => by omega) (fun _ hq _ => by
              omega)
            (by fperm hm4) (fun rc _ hne h1 => absurd h1 hne)
            fun out' m' hout'L hOutL hNoOcc hm' _ => ?_⟩
          have hTake : argEs.take nparams.toNat = parFids.map LkExpr.fvar := by
            apply List.ext_getElem (by simp [hFidsLen, hargLen]; omega)
            intro j hj1 hj2; rw [List.getElem_take, List.getElem_map]
            exact hParEqs j (Nat.zero_le _) (by simp [hFidsLen] at hj2; omega)
          have hSplit : argEs = parFids.map LkExpr.fvar ++ argEs.drop nparams.toNat := by
            rw [← hTake, List.take_append_drop]
          refine ⟨ta2, out', argEs.drop nparams.toNat, hta2L, hout'L, by simp [hargLen]; omega, ?_,
            fun ie hie => ?_, fun q hq hql _ => ?_, hm'⟩
          · rw [← hSplit, hArgEqRev, ← hHeadEq]
            simpa [v2Obs_lkMkAppN] using hAppEq.symm
          · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hie
            rw [List.getElem_drop]; exact hNoOcc q (by simp [hargLen] at hq; omega)
          · simp only [List.getElem_drop]; exact hOutL q hq hql
  refine ⟨_, hConj hSafe hSem, fun r m' ⟨⟨hres, taS, outS, htaSL, houtSL, hmS⟩, hOk⟩ => ?_⟩
  by_cases h1 : r.1 = 1#32
  · obtain ⟨ta', out', idxEs, hta'L, hout'L, hidxL, htEq, hno, hOutL, hm'⟩ := hOk h1
    exact ⟨hres, ta', out', hta'L, hout'L, hm', fun _ => ⟨idxEs, hidxL, htEq, hno, hOutL⟩⟩
  · exact ⟨hres, taS, outS, htaSL, houtSL, hmS, fun h => absurd h h1⟩

end

/-! ## 3. Pure Layer-1 Constructor Telescope & Rec-Field Lemmas -/

public section

/-- Any `LkExpr` translated in `Δ` has `structLooseBVarRange ≤ Δ.entries.length`. -/
theorem v2Obs_bm_trExprS_bvarRange {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv lps Δ e e' → e.structLooseBVarRange ≤ Δ.entries.length := by
  intro Δ e e' h; induction h with
  | @bvar Δ i _ hlu =>
    have hlt : i < Δ.entries.length := by
      have go : ∀ (es : List (Option LkName × VLocalDecl)) (n : Nat) (v : VExpr),
          vLCtxLookupBVar es n = some v → n < es.length := by
        intro es; induction es with
        | nil => intro _ _ h; cases h
        | cons x xs ih =>
          rcases x with ⟨_, d⟩
          intro n v h; cases n with
          | zero => exact Nat.zero_lt_succ _
          | succ n' =>
            cases d <;> simp only [vLCtxLookupBVar] at h
            · cases hl : vLCtxLookupBVar xs n' with
              | none => rw [hl] at h; cases h
              | some _ => exact Nat.succ_lt_succ (ih n' _ hl)
            · cases hl : vLCtxLookupBVar xs n' with
              | none => rw [hl] at h; cases h
              | some _ => exact Nat.succ_lt_succ (ih n' _ hl)
      exact go Δ.entries i _ hlu
    exact Nat.succ_le_of_lt hlt
  | fvar _ | sort _ | const _ | lit => exact Nat.zero_le _
  | app _ _ ihf iha => exact Nat.max_le.mpr ⟨ihf, iha⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb =>
    simp only [VLCtx.pushLam, List.length_cons] at ihb
    exact Nat.max_le.mpr ⟨iht, by omega⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    simp only [VLCtx.pushLet, List.length_cons] at ihb
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht, ihv⟩, by omega⟩
  | mdata _ ihe | proj _ _ _ ihe => simpa [LkExpr.structLooseBVarRange] using ihe

/-- Lifting `TrExprS envInd lkenv4 lps .empty c0.type (vd.ctorTypeExpr vIt vC)` to `lpsRec` and
`vd.shiftRec (vd.ctorTypeExpr vIt vC)`. -/
theorem v2Obs_bm_ctorType_shiftRec {env : Spec.VEnv} {lkenv4 : LkEnv}
    {lps lpsRec : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {isKB hasLEB : Bool} {c0 : LkConstructor} {vC : VInductCtor}
    (hcl : (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB |>.addIndTypes env).Closed)
    (hElim : (hasLEB = false ∧ lpsRec = lps) ∨
      (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ lpsRec = uNm :: lps))
    (htr : TrExprS (v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      resLvl hasLEB isKB |>.addIndTypes env) lkenv4 lps .empty c0.type
      ((v2Obs_singleVd lps.length params ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        resLvl hasLEB isKB).ctorTypeExpr ⟨lkNameToVName lkIt.name, indices, vCtors⟩ vC)) :
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
    TrExprS (vd.addIndTypes env) lkenv4 lpsRec .empty c0.type
      (vd.shiftRec (vd.ctorTypeExpr vIt vC)) := by
  dsimp only
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  rcases hElim with ⟨hF, rfl⟩ | ⟨hT, uNm, hnin, rfl⟩
  · have hSh : vd.shiftRec (vd.ctorTypeExpr vIt vC) = vd.ctorTypeExpr vIt vC := by
      simp [VInductDecl.shiftRec, vd, v2Obs_singleVd, hF]
    rw [hSh]; exact htr
  · have hSh : vd.shiftRec (vd.ctorTypeExpr vIt vC) =
        (vd.ctorTypeExpr vIt vC).instL ((VLevel.params lps.length).map (VLevel.shift 1)) := by
      simp [VInductDecl.shiftRec, VInductDecl.indLvlsInRec, vd, v2Obs_singleVd, hT]
    rw [hSh]
    have h0 := v2Obs_trExprS_cons_fresh hcl hnin (Δ := .empty)
      (fun _ hg => nomatch hg) (fun _ hp => nomatch hp) htr
    exact h0

/-- Commutation of `VExpr.liftN` at `0` and `F`: `((e.liftN j F).liftN R 0) = (e.liftN R 0).liftN j
(F + R)`. -/
theorem v2Obs_bm_liftN_comm (e : VExpr) (j R F : Nat) :
    (e.liftN j F).liftN R 0 = (e.liftN R 0).liftN j (F + R) := by
  have go : ∀ (e : VExpr) (c : Nat),
      (e.liftN j (F + c)).liftN R c = (e.liftN R c).liftN j (F + R + c) := by
    intro e; induction e with
    | bvar i =>
      intro c; simp only [VExpr.liftN]
      by_cases h1 : F + c ≤ i
      · rw [ite_eq_left h1, VExpr.liftN, ite_eq_left (by omega : c ≤ i + j),
          ite_eq_left (by omega : c ≤ i), VExpr.liftN, ite_eq_left (by omega : F + R + c ≤ i + R)]
        congr 1; omega
      · rw [ite_eq_right h1, VExpr.liftN]
        by_cases h2 : c ≤ i
        · rw [ite_eq_left h2, VExpr.liftN, ite_eq_right (by omega : ¬ (F + R + c ≤ i + R))]
        · rw [ite_eq_right h2, VExpr.liftN, ite_eq_right (by omega : ¬ (F + R + c ≤ i))]
    | sort _ | const _ _ => intro _; rfl
    | app _ _ ihf iha => intro c; simp only [VExpr.liftN, ihf c, iha c]
    | lam _ _ iht ihb =>
      intro c; simp only [VExpr.liftN, iht c]
      have h1 := ihb (c + 1); simpa [Nat.add_assoc] using h1
    | forallE _ _ iht ihb =>
      intro c; simp only [VExpr.liftN, iht c]
      have h1 := ihb (c + 1); simpa [Nat.add_assoc] using h1
  simpa using go e 0

/-- Pushing `VExpr.instL` across `VExpr.foralls`. -/
theorem v2Obs_bm_foralls_shiftRec (vd : VInductDecl) (xs : List VExpr) (body : VExpr) :
    vd.shiftRec (VExpr.foralls xs body) = VExpr.foralls (xs.map vd.shiftRec) (vd.shiftRec body) :=
      by
  by_cases h : vd.largeElim = true
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      have h1 : VExpr.foralls (x :: xs) body = .forallE x (VExpr.foralls xs body) := rfl
      have h2 : VExpr.foralls ((x :: xs).map vd.shiftRec) (vd.shiftRec body) =
          .forallE (vd.shiftRec x) (VExpr.foralls (xs.map vd.shiftRec) (vd.shiftRec body)) := rfl
      rw [h1, h2]; simp only [VInductDecl.shiftRec, h, ↓reduceIte, VExpr.instL]
      exact congrArg (VExpr.forallE _) (by simpa [VInductDecl.shiftRec, h] using ih)
  · have hm : xs.map vd.shiftRec = xs := by
      induction xs with | nil => rfl | cons x xs ih => simp [VInductDecl.shiftRec, h, ih]
    simp [VInductDecl.shiftRec, h, hm]

/-- Pushing `VExpr.instL` across `VExpr.apps`. -/
theorem v2Obs_bm_apps_shiftRec (vd : VInductDecl) (fn : VExpr) (args : List VExpr) :
    vd.shiftRec (VExpr.apps fn args) = VExpr.apps (vd.shiftRec fn) (args.map vd.shiftRec) := by
  by_cases h : vd.largeElim = true
  · induction args generalizing fn with
    | nil => rfl
    | cons a rest ih =>
      simp only [VExpr.apps, List.foldl_cons, List.map_cons]
      have h1 := ih (.app fn a)
      simpa only [VExpr.apps, VInductDecl.shiftRec, h, ↓reduceIte, VExpr.instL] using h1
  · have hm : args.map vd.shiftRec = args := by
      induction args with | nil => rfl | cons a as ih => simp [VInductDecl.shiftRec, h, ih]
    simp [VInductDecl.shiftRec, h, hm]

/-- `VExpr.bvars` is invariant under `vd.shiftRec`. -/
theorem v2Obs_bm_bvars_shiftRec (vd : VInductDecl) (n off : Nat) :
    (VExpr.bvars n off).map vd.shiftRec = VExpr.bvars n off := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    simp only [VExpr.bvars, List.map_cons, ih]
    unfold VInductDecl.shiftRec; split <;> rfl

/-- Inverting `TrExprS` on `v2Obs_lkMkAppN (.const nm ls) argEs` against
`VExpr.apps (.const vNm vLs) argVs`: argument lists have equal length and match pointwise! -/
theorem v2Obs_bm_trExprS_apps_inv {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {nm : LkName} {ls : List LkLevel} {vNm : VName} {vLs : List VLevel} :
    ∀ {argEs : List LkExpr} {argVs : List VExpr},
      TrExprS env lkenv lps Δ (v2Obs_lkMkAppN (.const nm ls) argEs)
        (VExpr.apps (.const vNm vLs) argVs) →
      argEs.length = argVs.length ∧
      ∀ k (h1 : k < argEs.length) (h2 : k < argVs.length),
        TrExprS env lkenv lps Δ (argEs[k]'h1) (argVs[k]'h2) := by
  have hAppSnocL : ∀ (f : LkExpr) (xs : List LkExpr) (x : LkExpr),
      v2Obs_lkMkAppN f (xs ++ [x]) = .app (v2Obs_lkMkAppN f xs) x := by
    intro f xs x; induction xs generalizing f with
    | nil => rfl
    | cons a as ih => exact ih (.app f a)
  have hAppSnocV : ∀ (f : VExpr) (xs : List VExpr) (x : VExpr),
      VExpr.apps f (xs ++ [x]) = .app (VExpr.apps f xs) x := by
    intro f xs x; rw [VExpr.apps_append]; rfl
  have go : ∀ (rEs : List LkExpr) (rVs : List VExpr),
      TrExprS env lkenv lps Δ (v2Obs_lkMkAppN (.const nm ls) rEs.reverse)
        (VExpr.apps (.const vNm vLs) rVs.reverse) →
      rEs.reverse.length = rVs.reverse.length ∧
      ∀ k (h1 : k < rEs.reverse.length) (h2 : k < rVs.reverse.length),
        TrExprS env lkenv lps Δ (rEs.reverse[k]'h1) (rVs.reverse[k]'h2) := by
    intro rEs; induction rEs with
    | nil =>
      intro rVs h; cases rVs with
      | nil => exact ⟨rfl, fun _ h1 => nomatch h1⟩
      | cons v vs =>
        rw [List.reverse_cons, hAppSnocV] at h; simp only [List.reverse_nil, v2Obs_lkMkAppN] at h
        cases h
    | cons e es ih =>
      intro rVs h; cases rVs with
      | nil =>
        rw [List.reverse_cons, hAppSnocL] at h
        simp only [List.reverse_nil, VExpr.apps, List.foldl_nil] at h
        cases h
      | cons v vs =>
        rw [List.reverse_cons, List.reverse_cons, hAppSnocL, hAppSnocV] at h
        cases h with
        | app hf ha =>
          obtain ⟨hlen, hpt⟩ := ih vs hf
          refine ⟨by simp [hlen], fun k h1 h2 => ?_⟩
          by_cases hk : k < es.reverse.length
          · have hkv : k < vs.reverse.length := by rw [← hlen]; exact hk
            simp only [List.reverse_cons]
            rw [List.getElem_append_left hk, List.getElem_append_left hkv]
            exact hpt k hk hkv
          · have hke : k = es.reverse.length := by
              rw [List.length_reverse] at hk ⊢
              simp only [List.reverse_cons, List.length_append, List.length_singleton,
                List.length_reverse] at h1; omega
            subst hke
            simp only [List.reverse_cons]
            rw [List.getElem_append_right (Nat.le_refl _),
              List.getElem_append_right (by rw [← hlen]; exact Nat.le_refl _)]
            simpa [hlen] using ha
  intro argEs argVs h
  simpa using go argEs.reverse argVs.reverse (by simpa using h)

/-- Exact syntactic characterization of `vd.parseRecField fi f = some (recArgs, j, recIdxs)` for
single-type `vd := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB`! -/
theorem v2Obs_bm_parseRecField_spec {U : Nat} {params : List VExpr} {vIt : VInductType}
    {resLvl : VLevel} {hasLEB isKB : Bool} {fi : Nat} {f : VExpr}
    {recArgs recIdxs : List VExpr} {targetJ : Nat}
    (h : (v2Obs_singleVd U params vIt resLvl hasLEB isKB).parseRecField fi f =
      some (recArgs, targetJ, recIdxs)) :
    let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
    targetJ = 0 ∧ recIdxs.length = vIt.indices.length ∧
    f = VExpr.foralls recArgs (VExpr.apps (.const vIt.name vd.indLvls)
      (VExpr.bvars params.length (fi + recArgs.length) ++ recIdxs)) := by
  dsimp only
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  have hAcc : ∀ (t : VExpr) (ys : List VExpr),
      VExpr.apps t.getAppFn (t.getAppArgsAcc ys) = VExpr.apps t ys := by
    intro t; induction t with
    | app fn arg ihf _ =>
      intro ys; simp only [VExpr.getAppFn, VExpr.getAppArgsAcc, ihf (arg :: ys)]; rfl
    | bvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ => intro _; rfl
  have hVal : ∀ (t : VExpr) (d : Nat),
      vd.parseValidIndApp d t = some (targetJ, recIdxs) →
      targetJ = 0 ∧ recIdxs.length = vIt.indices.length ∧
      t = VExpr.apps (.const vIt.name vd.indLvls) (VExpr.bvars params.length d ++ recIdxs) := by
    intro t d hv; unfold VInductDecl.parseValidIndApp at hv
    cases hfn : t.getAppFn with
    | const nm ls =>
      rw [hfn] at hv
      by_cases hls : ls == vd.indLvls
      · simp only [hls, ↓reduceIte] at hv
        have hfind : vd.findIndIdx nm = if vIt.name == nm then some 0 else none := by
          simp [VInductDecl.findIndIdx, VInductDecl.findIndIdx.go, vd, v2Obs_singleVd]
        rw [hfind] at hv
        by_cases hnm : vIt.name == nm
        · simp only [hnm, ↓reduceIte] at hv
          have hty0 : vd.types[0]? = some vIt := rfl
          rw [hty0] at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          split at hv
          · rename_i hc; cases hv
            have hNmEq : vIt.name = nm := eq_of_beq hnm
            have hLsEq : ls = vd.indLvls := eq_of_beq hls
            refine ⟨rfl, by simp [hc.1.1], ?_⟩
            have hRe0 : VExpr.apps t.getAppFn t.getAppArgs = t := hAcc t []
            rw [hfn, ← hNmEq, hLsEq] at hRe0
            have hSp : t.getAppArgs =
                VExpr.bvars vd.numParams d ++ t.getAppArgs.drop vd.numParams := by
              rw [← hc.1.2, List.take_append_drop]
            change t = (VExpr.const vIt.name vd.indLvls).apps
              (VExpr.bvars vd.numParams d ++ t.getAppArgs.drop vd.numParams)
            rw [← hSp]; exact hRe0.symm
          · cases hv
        · simp [hnm] at hv
      · simp [hls] at hv
    | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ => rw [hfn] at hv; cases hv
  have go : ∀ (acc : List VExpr) (e : VExpr),
      vd.parseRecFieldAux fi acc e = some (recArgs, targetJ, recIdxs) →
      ∃ suf : List VExpr, recArgs = acc ++ suf ∧ targetJ = 0 ∧
        recIdxs.length = vIt.indices.length ∧
        e = VExpr.foralls suf (VExpr.apps (.const vIt.name vd.indLvls)
          (VExpr.bvars params.length (fi + recArgs.length) ++ recIdxs)) := by
    intro acc e; induction e generalizing acc with
    | forallE d b _ ihb =>
      intro hp; unfold VInductDecl.parseRecFieldAux at hp
      by_cases hd : vd.hasIndOcc d = true
      · simp [hd] at hp
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨suf, hEq, htj, hlen, hb⟩ := ihb (acc ++ [d]) hp
        exact ⟨d :: suf, by simpa [List.append_assoc] using hEq, htj, hlen,
          by simp [VExpr.foralls, hb]⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ =>
      intro hp; unfold VInductDecl.parseRecFieldAux at hp
      cases hv : vd.parseValidIndApp (fi + acc.length) _ with
      | none => rw [hv] at hp; cases hp
      | some p =>
        rw [hv] at hp; rcases p with ⟨tj, rI⟩; cases hp
        obtain ⟨htj, hlen, heq⟩ := hVal _ _ hv
        exact ⟨[], by simp, htj, hlen, heq⟩
  obtain ⟨suf, hEq, htj, hlen, hf⟩ := go [] f h
  simp only [List.nil_append] at hEq; subst hEq
  exact ⟨htj, hlen, hf⟩

end

#assert_std3 v2Obs_canon_has_buildMinor_sound
#assert_std3 v2Obs_validAppOut_walk
#assert_std3 v2Obs_bm_trExprS_bvarRange
#assert_std3 v2Obs_bm_ctorType_shiftRec
#assert_std3 v2Obs_bm_liftN_comm
#assert_std3 v2Obs_bm_foralls_shiftRec
#assert_std3 v2Obs_bm_apps_shiftRec
#assert_std3 v2Obs_bm_bvars_shiftRec
#assert_std3 v2Obs_bm_trExprS_apps_inv
#assert_std3 v2Obs_bm_parseRecField_spec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinorHelpers
