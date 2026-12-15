/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
public import LeanQbe.T.Examples.LeanKernel.Env.CertSegs
public import LeanQbe.T.Examples.LeanKernel.Env.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Det
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.Examples.LeanKernel.Accel.WpTrigger
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.State
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Live `lk_tc_accel_dispatch` FrameCalc WP & Mode-V Hook Bridge (`TypeChecker/LiveAccelWp`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
end-to-end verification closing `M6` (`TCB-SEAM-2`):
1. **Real FrameCalc V2.10 `Func.wpRoInd` WP Proof on Compiled LIVE `lk_tc_accel_dispatch.body`**
   (`TypeChecker/State.lean:1392-1445`): covers every branch (fast-path `hooks == 0`, disabled /
   re-entrant hooks, non-`App`/non-ground rejection, `malloc(96)` OOM -> `LK_ERR_OOM`,
   `LkWhnfCtx` initialization, `LK_WHNF_FLAG_DELTA`-gated `lk_cpp0_try_reduce_accel_gated`,
   `wctx->fuel` copy-back, balanced `c0_mheap_free`, `wctx->last_err != 0` fail-closed `lk_dec` +
   `lk_tc_set_err`, and Mode-V hit return).
2. **Closed `336`-Function `ModuleOkRoInd` (`lkTcStateLiveCertMod_moduleOkRoInd`)**: extends
   `lkTcStateFullCertMod` (`333` fns) with `[lk_cpp0_try_reduce_accel,
   lk_cpp0_try_reduce_accel_gated, lk_tc_accel_dispatch]` certifying LIVE `lk_tc_accel_dispatch`
   under any Harvard `(ro, Ψ)`.
3. **End-to-End Mode-V Composition (`lk_tc_accel_dispatch_sound_with_jitWpBackend`)**: composes
   live `lk_tc_accel_dispatch_wpRoInd` + `lk_cpp0_try_reduce_accel_gated` + `JitWpBackend`
   (`returns_eq_evalFuelFree`) + `DispatchWpCert.lk_hook_prepare_wp_ro_sound` (`RoExprClosedStd3` +
   `roVerifyEnvPinnedPure` incl. `LK_PIN_KIND_QUOT` + binder-depth/Level DFS) + explicit factored
   empty-`lctx` `lk_tc_check` proof-type contract.
4. **Master Certificate `LkLiveAccelWpCert` & `LkWhnfAccelTopSpec` Bridge + `#assert_std3`**:
   bundles `lkTcStateLiveCertMod_moduleOkRoInd`, `lk_tc_accel_dispatch_wpRoInd`,
   `lk_tc_accel_dispatch_sound_with_jitWpBackend`, and `LkWhnfAccelTopSpec`. Concrete
   finite-`Mem 64` `hooks ≠ 0#64` non-vacuity witnesses live in `TypeChecker/LiveAccelWitness.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.LiveAccelWp leaked arch imports: {arch.toList}"

/-! ## 1. `LkWhnfCtx` 96-Byte Layout & Compiled LIVE `lk_tc_accel_dispatch` WP Proof -/

public section

/-- Exact 96-byte spatial layout of `LkWhnfCtx` (`Env/WhnfLit.lean:164-173`). -/
@[expose] def lkWhnfCtxMem (p env wcE wcC wcL dcE dcC dcL fuel : BitVec 64)
    (lastErr useCache piOk cachedPi : BitVec 32)
    (cachedEnv cachedVer : BitVec 64) : Mem 64 → Prop :=
  cell64 p env ⋆
  cell64 (p + 8#64) wcE ⋆
  cell64 (p + 16#64) wcC ⋆
  cell64 (p + 24#64) wcL ⋆
  cell64 (p + 32#64) dcE ⋆
  cell64 (p + 40#64) dcC ⋆
  cell64 (p + 48#64) dcL ⋆
  cell64 (p + 56#64) fuel ⋆
  cell (t := i32) (p + 64#64) lastErr ⋆
  cell (t := i32) (p + 68#64) useCache ⋆
  cell (t := i32) (p + 72#64) piOk ⋆
  cell (t := i32) (p + 76#64) cachedPi ⋆
  cell64 (p + 80#64) cachedEnv ⋆
  cell64 (p + 88#64) cachedVer

/-- Exact `LkWhnfCtx.last_err` -> `LkKernelErr` mapping used by `lk_tc_accel_dispatch`. -/
@[expose] def lkWhnfErrToTcErr (werr : BitVec 32) : BitVec 32 :=
  if werr = 1#32 then 15#32
  else if werr = 3#32 then 16#32
  else 17#32

/-- Exact CPS `wpRoInd` spec for LIVE `lk_tc_accel_dispatch(tc, e)` (`State.lean:1392-1445`,
`XPost := False`, parametric over open-world callback environment `Ψ : CodeSpecEnv`). -/
@[expose] def lkTcAccelDispatchSpec (Ψ : CodeSpecEnv) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    ∃ (hooks : BitVec 64) (Rh0 : Mem 64 → Prop),
      (cell64 (tc + 104#64) hooks ⋆ Rh0) m ∧
      if hooks = 0#64 then
        Q (0#64, ()) m
      else
        ∃ (cb cbCtx : BitVec 64) (inHook wpMode : BitVec 32)
          (hits misses rej : BitVec 64) (Rh : Mem 64 → Prop),
          (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ Rh) m ∧
          if cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32 then
            Q (0#64, ()) m
          else if e = 0#64 ∨ isTaggedScalar e = true then
            ∀ m',
              (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆ Rh) m' →
              Q (0#64, ()) m'
          else
            ∃ (eHdr : LeanObjHdr) (Re : Mem 64 → Prop),
              (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m ∧
              if eHdr.tag ≠ 5#8 then
                ∀ m',
                  (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆ Rh) m' →
                  Q (0#64, ()) m'
              else
                ∃ (eData : BitVec 64),
                  lkExprObjDataAt e eHdr eData m ∧
                  if lkDataIsGround eData = false then
                    ∀ m',
                      (lkAccelHooksMem hooks cb cbCtx inHook wpMode
                        hits misses (rej + 1#64) ⋆ Rh) m' →
                      Q (0#64, ()) m'
                  else
                    ∃ (st rt : BitVec 64) (Rst : Mem 64 → Prop),
                      (cell64 tc st ⋆ cell64 st rt ⋆ Rst) m ∧
                      c0MheapMallocSpec (rt, 96#64, ()) m
                        (fun (raw, ()) m1 =>
                          if raw = 0#64 then
                            lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) m1
                              (fun () m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)
                          else
                            let afterInit (m2 : Mem 64) : Prop :=
                              lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                                (fun (r, ()) m3 =>
                                  ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                                    (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                                    (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                                    (cell64 (tc + 64#64) fuelOld ⋆
                                      lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr
                                        uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                                    ∀ m4,
                                      (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                                      c0MheapFreeSpec (rt, raw, ()) m4
                                        (fun () m5 =>
                                          if werr ≠ 0#32 then
                                            let ec := lkWhnfErrToTcErr werr
                                            if r ≠ 0#64 then
                                              lkDecCoreSpec (rt, r, ()) m5
                                                (fun _ m6 =>
                                                  lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                                    (fun () m7 => Q (0#64, ()) m7)
                                                    (fun _ _ _ _ => False))
                                                (fun _ _ _ _ => False)
                                            else
                                              lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                                (fun () m6 => Q (0#64, ()) m6)
                                                (fun _ _ _ _ => False)
                                          else
                                            Q (r, ()) m5)
                                        (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False)
                            ∃ (envP fuel0 : BitVec 64) (R1 : Mem 64 → Prop),
                              if envP = 0#64 then
                                (cell64 tc st ⋆ cell64 (st + 16#64) 0#64 ⋆
                                  cell64 (tc + 64#64) fuel0 ⋆ region raw 96 ⋆ R1) m1 ∧
                                ∀ m2,
                                  (cell64 tc st ⋆ cell64 (st + 16#64) 0#64 ⋆
                                    cell64 (tc + 64#64) fuel0 ⋆
                                    lkWhnfCtxMem raw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                                      fuel0 0#32 0#32 1#32 1#32 0#64 0#64 ⋆ R1) m2 →
                                  afterInit m2
                              else
                                ∃ (envVer : BitVec 64),
                                  (cell64 tc st ⋆ cell64 (st + 16#64) envP ⋆
                                    cell64 (tc + 64#64) fuel0 ⋆
                                    cell64 (envP + 40#64) envVer ⋆ region raw 96 ⋆ R1) m1 ∧
                                  ∀ m2,
                                    (cell64 tc st ⋆ cell64 (st + 16#64) envP ⋆
                                      cell64 (tc + 64#64) fuel0 ⋆
                                      cell64 (envP + 40#64) envVer ⋆
                                      lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64
                                        fuel0 0#32 0#32 1#32 1#32 envP envVer ⋆ R1) m2 →
                                    afterInit m2)
                        (fun _ _ _ _ => False)

theorem lkTcAccelDispatchSpec_xfree (Ψ : CodeSpecEnv) :
    (lkTcAccelDispatchSpec Ψ).XFree := by xfree

end

private theorem wpRoInd_call_of_spec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Γ f as bs (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem c0MheapMallocSpec_mono {mh sz : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : c0MheapMallocSpec (mh, sz, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapMallocSpec (mh, sz, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, R, hm, hq⟩
  exact ⟨regs, live, R, hm, fun p m' hp => himp _ _ (hq p m' hp)⟩

private theorem c0MheapFreeSpec_mono {mh p : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : c0MheapFreeSpec (mh, p, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapFreeSpec (mh, p, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, R, hbr⟩
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢
    exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlive, hm, hk⟩
    exact ⟨cap, hlive, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

private theorem lkIncSpec_mono {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkDecCoreSpec_mono {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, Hh', ms, hH, hlr, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, hH, hlr, hwd, hcap,
        fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hlr, hwd,
        fun Hh' m' hp hm' => himp _ _ (hk Hh' m' hp hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hskip] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hskip] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkTcSetErrSpec_mono {tc : BitVec 64} {code : BitVec 32} {e1 e2 nm : BitVec 64}
    {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkTcSetErrSpec (tc, code, e1, e2, nm, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkTcSetErrSpec (tc, code, e1, e2, nm, ()) m Q2 X2 := by
  rcases h with ⟨ce, cp, c1, c2, cn, R, hm, hk⟩
  refine ⟨ce, cp, c1, c2, cn, R, hm, ?_⟩
  by_cases hc : ce ≠ 0#32
  · rw [ite_eq_left hc] at hk ⊢; exact himp _ _ hk
  · rw [ite_eq_right hc] at hk ⊢
    intro m1 hm1; have h1 := hk m1 hm1
    by_cases h_e1 : e1 ≠ 0#64
    · rw [ite_eq_left h_e1] at h1 ⊢
      refine lkIncSpec_mono h1 fun () m2 ⟨o1, R2, hm2, hk2⟩ => ⟨o1, R2, hm2, fun m3 hm3 => ?_⟩
      have h3 := hk2 m3 hm3
      by_cases h_e2 : e2 ≠ 0#64
      · rw [ite_eq_left h_e2] at h3 ⊢
        refine lkIncSpec_mono h3 fun () m4 ⟨o2, R4, hm4, hk4⟩ => ⟨o2, R4, hm4, fun m5 hm5 => ?_⟩
        have h5 := hk4 m5 hm5
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h5 ⊢
          exact lkIncSpec_mono h5 fun () m6 ⟨oN, R6, hm6, hk6⟩ =>
            ⟨oN, R6, hm6, fun m7 hm7 => himp _ _ (hk6 m7 hm7)⟩
        · rw [ite_eq_right h_nm] at h5 ⊢; exact himp _ _ h5
      · rw [ite_eq_right h_e2] at h3 ⊢
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h3 ⊢
          exact lkIncSpec_mono h3 fun () m4 ⟨oN, R4, hm4, hk4⟩ =>
            ⟨oN, R4, hm4, fun m5 hm5 => himp _ _ (hk4 m5 hm5)⟩
        · rw [ite_eq_right h_nm] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right h_e1] at h1 ⊢
      by_cases h_e2 : e2 ≠ 0#64
      · rw [ite_eq_left h_e2] at h1 ⊢
        refine lkIncSpec_mono h1 fun () m2 ⟨o2, R2, hm2, hk2⟩ => ⟨o2, R2, hm2, fun m3 hm3 => ?_⟩
        have h3 := hk2 m3 hm3
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h3 ⊢
          exact lkIncSpec_mono h3 fun () m4 ⟨oN, R4, hm4, hk4⟩ =>
            ⟨oN, R4, hm4, fun m5 hm5 => himp _ _ (hk4 m5 hm5)⟩
        · rw [ite_eq_right h_nm] at h3 ⊢; exact himp _ _ h3
      · rw [ite_eq_right h_e2] at h1 ⊢
        by_cases h_nm : nm ≠ 0#64
        · rw [ite_eq_left h_nm] at h1 ⊢
          exact lkIncSpec_mono h1 fun () m2 ⟨oN, R2, hm2, hk2⟩ =>
            ⟨oN, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩
        · rw [ite_eq_right h_nm] at h1 ⊢; exact himp _ _ h1

private theorem region_split_right {p : BitVec 64} {n1 n2 n : Nat}
    (hsum : n1 + n2 = n) (hle : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ (region (p + BitVec.ofNat 64 n1) n2 ⋆ R)) m := by
  have hsp : region p n = (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2) :=
    (region_merge_eq (a := p) (n1 := n1) (n2 := n2) (n := n) hsum hle).symm
  rw [hsp] at hm
  fperm hm

private theorem cell64_to_region {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) :
    region a 8 m :=
  cell_to_region (b := 8) hm

private theorem cell32_to_region {a : BitVec 64} {v : BitVec 32} {m : Mem 64}
    (hm : cell (t := i32) a v m) : region a 4 m :=
  cell_to_region (b := 4) hm

private theorem region_step64 {p p' : BitVec 64} (n2 : Nat) {n : Nat}
    (hsum : 8 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 8#64 = p')
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    ∃ w : BitVec 64, (region p' n2 ⋆ (cell64 p w ⋆ R)) m := by
  obtain ⟨w, hw⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (region_split_right hsum hle hm))
  change (cell64 p w ⋆ (region (p + 8#64) n2 ⋆ R)) m at hw
  rw [hp] at hw; exact ⟨w, by fperm hw⟩

private theorem region_step32 {p p' : BitVec 64} (n2 : Nat) {n : Nat}
    (hsum : 4 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 4#64 = p')
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    ∃ w : BitVec 32, (region p' n2 ⋆ (cell (t := i32) p w ⋆ R)) m := by
  obtain ⟨w, hw⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (region_split_right hsum hle hm))
  change (cell (t := i32) p w ⋆ (region (p + 4#64) n2 ⋆ R)) m at hw
  rw [hp] at hw; exact ⟨w, by fperm hw⟩

private theorem region96_to_lkWhnfCtxMem {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ R) m) :
    ∃ (w0 w8 w16 w24 w32 w40 w48 w56 : BitVec 64)
      (w64 w68 w72 w76 : BitVec 32) (w80 w88 : BitVec 64),
      (lkWhnfCtxMem p w0 w8 w16 w24 w32 w40 w48 w56 w64 w68 w72 w76 w80 w88 ⋆ R) m := by
  obtain ⟨w0, h1⟩ := region_step64 88 (by decide) (by decide) rfl hm
  obtain ⟨w8, h2⟩ := region_step64 80 (by decide) (by decide)
    (by bv_omega : p + 8#64 + 8#64 = p + 16#64) h1
  obtain ⟨w16, h3⟩ := region_step64 72 (by decide) (by decide)
    (by bv_omega : p + 16#64 + 8#64 = p + 24#64) h2
  obtain ⟨w24, h4⟩ := region_step64 64 (by decide) (by decide)
    (by bv_omega : p + 24#64 + 8#64 = p + 32#64) h3
  obtain ⟨w32, h5⟩ := region_step64 56 (by decide) (by decide)
    (by bv_omega : p + 32#64 + 8#64 = p + 40#64) h4
  obtain ⟨w40, h6⟩ := region_step64 48 (by decide) (by decide)
    (by bv_omega : p + 40#64 + 8#64 = p + 48#64) h5
  obtain ⟨w48, h7⟩ := region_step64 40 (by decide) (by decide)
    (by bv_omega : p + 48#64 + 8#64 = p + 56#64) h6
  obtain ⟨w56, h8⟩ := region_step64 32 (by decide) (by decide)
    (by bv_omega : p + 56#64 + 8#64 = p + 64#64) h7
  obtain ⟨w64, h9⟩ := region_step32 28 (by decide) (by decide)
    (by bv_omega : p + 64#64 + 4#64 = p + 68#64) h8
  obtain ⟨w68, h10⟩ := region_step32 24 (by decide) (by decide)
    (by bv_omega : p + 68#64 + 4#64 = p + 72#64) h9
  obtain ⟨w72, h11⟩ := region_step32 20 (by decide) (by decide)
    (by bv_omega : p + 72#64 + 4#64 = p + 76#64) h10
  obtain ⟨w76, h12⟩ := region_step32 16 (by decide) (by decide)
    (by bv_omega : p + 76#64 + 4#64 = p + 80#64) h11
  obtain ⟨w80, h13⟩ := region_step64 8 (by decide) (by decide)
    (by bv_omega : p + 80#64 + 8#64 = p + 88#64) h12
  obtain ⟨w88, h14⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h13)
  change (cell64 (p + 88#64) w88 ⋆ _) m at h14
  exact ⟨w0, w8, w16, w24, w32, w40, w48, w56, w64, w68, w72, w76, w80, w88,
    by unfold lkWhnfCtxMem; fperm h14⟩

private theorem merge_cell64_region {p p' : BitVec 64} {n2 n : Nat}
    (hsum : 8 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 8#64 = p')
    {w : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w ⋆ region p' n2 ⋆ R) m) : (region p n ⋆ R) m := by
  have h1 : (region p 8 ⋆ (region p' n2 ⋆ R)) m :=
    sep_mono (fun _ hx => cell64_to_region hx) (by fperm hm)
  have hsp : (region p 8 ⋆ region p' n2) = region p n := by
    rw [← hp]; exact region_merge_eq (a := p) (n1 := 8) (n2 := n2) (n := n) hsum hle
  have h2 : ((region p 8 ⋆ region p' n2) ⋆ R) m := by fperm h1
  rw [hsp] at h2; exact h2

private theorem merge_cell32_region {p p' : BitVec 64} {n2 n : Nat}
    (hsum : 4 + n2 = n) (hle : n ≤ 2 ^ 64) (hp : p + 4#64 = p')
    {w : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell (t := i32) p w ⋆ region p' n2 ⋆ R) m) : (region p n ⋆ R) m := by
  have h1 : (region p 4 ⋆ (region p' n2 ⋆ R)) m :=
    sep_mono (fun _ hx => cell32_to_region hx) (by fperm hm)
  have hsp : (region p 4 ⋆ region p' n2) = region p n := by
    rw [← hp]; exact region_merge_eq (a := p) (n1 := 4) (n2 := n2) (n := n) hsum hle
  have h2 : ((region p 4 ⋆ region p' n2) ⋆ R) m := by fperm h1
  rw [hsp] at h2; exact h2

private theorem lkWhnfCtxMem_to_region96 {p w0 w8 w16 w24 w32 w40 w48 w56 : BitVec 64}
    {w64 w68 w72 w76 : BitVec 32} {w80 w88 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkWhnfCtxMem p w0 w8 w16 w24 w32 w40 w48 w56 w64 w68 w72 w76 w80 w88 ⋆ R) m) :
    (region p 96 ⋆ R) m := by
  unfold lkWhnfCtxMem at hm
  have h1 : (region (p + 88#64) 8 ⋆
      (cell64 p w0 ⋆ cell64 (p + 8#64) w8 ⋆ cell64 (p + 16#64) w16 ⋆
       cell64 (p + 24#64) w24 ⋆ cell64 (p + 32#64) w32 ⋆ cell64 (p + 40#64) w40 ⋆
       cell64 (p + 48#64) w48 ⋆ cell64 (p + 56#64) w56 ⋆
       cell (t := i32) (p + 64#64) w64 ⋆ cell (t := i32) (p + 68#64) w68 ⋆
       cell (t := i32) (p + 72#64) w72 ⋆ cell (t := i32) (p + 76#64) w76 ⋆
       cell64 (p + 80#64) w80 ⋆ R)) m :=
    sep_mono (fun _ hx => cell64_to_region hx) (by fperm hm)
  have h2 := merge_cell64_region (n2 := 8) (n := 16) (by decide) (by decide)
    (by bv_omega : p + 80#64 + 8#64 = p + 88#64) (by fperm h1)
  have h3 := merge_cell32_region (n2 := 16) (n := 20) (by decide) (by decide)
    (by bv_omega : p + 76#64 + 4#64 = p + 80#64) (by fperm h2)
  have h4 := merge_cell32_region (n2 := 20) (n := 24) (by decide) (by decide)
    (by bv_omega : p + 72#64 + 4#64 = p + 76#64) (by fperm h3)
  have h5 := merge_cell32_region (n2 := 24) (n := 28) (by decide) (by decide)
    (by bv_omega : p + 68#64 + 4#64 = p + 72#64) (by fperm h4)
  have h6 := merge_cell32_region (n2 := 28) (n := 32) (by decide) (by decide)
    (by bv_omega : p + 64#64 + 4#64 = p + 68#64) (by fperm h5)
  have h7 := merge_cell64_region (n2 := 32) (n := 40) (by decide) (by decide)
    (by bv_omega : p + 56#64 + 8#64 = p + 64#64) (by fperm h6)
  have h8 := merge_cell64_region (n2 := 40) (n := 48) (by decide) (by decide)
    (by bv_omega : p + 48#64 + 8#64 = p + 56#64) (by fperm h7)
  have h9 := merge_cell64_region (n2 := 48) (n := 56) (by decide) (by decide)
    (by bv_omega : p + 40#64 + 8#64 = p + 48#64) (by fperm h8)
  have h10 := merge_cell64_region (n2 := 56) (n := 64) (by decide) (by decide)
    (by bv_omega : p + 32#64 + 8#64 = p + 40#64) (by fperm h9)
  have h11 := merge_cell64_region (n2 := 64) (n := 72) (by decide) (by decide)
    (by bv_omega : p + 24#64 + 8#64 = p + 32#64) (by fperm h10)
  have h12 := merge_cell64_region (n2 := 72) (n := 80) (by decide) (by decide)
    (by bv_omega : p + 16#64 + 8#64 = p + 24#64) (by fperm h11)
  have h13 := merge_cell64_region (n2 := 80) (n := 88) (by decide) (by decide)
    (by bv_omega : p + 8#64 + 8#64 = p + 16#64) (by fperm h12)
  exact merge_cell64_region (n2 := 88) (n := 96) (by decide) (by decide) rfl (by fperm h13)

private theorem lkWhnfCtxMem_to_region96_mid {a v : BitVec 64}
    {p w0 w8 w16 w24 w32 w40 w48 w56 : BitVec 64}
    {w64 w68 w72 w76 : BitVec 32} {w80 w88 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm :
      (cell64 a v ⋆
        lkWhnfCtxMem p w0 w8 w16 w24 w32 w40 w48 w56 w64 w68 w72 w76 w80 w88 ⋆ R) m) :
    (cell64 a v ⋆ region p 96 ⋆ R) m := by
  have h1 := lkWhnfCtxMem_to_region96 (by fperm hm :
    (lkWhnfCtxMem p w0 w8 w16 w24 w32 w40 w48 w56 w64 w68 w72 w76 w80 w88 ⋆ (cell64 a v ⋆ R)) m)
  fperm h1

private theorem bv32_eq_5_iff {t : BitVec 8} :
    (t.setWidth 32 = 5#32) ↔ t = 5#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have hlt : t.toNat < 256 := t.isLt
    have h32 : (5#32 : BitVec 32).toNat = 5 := rfl
    have h8 : (5#8 : BitVec 8).toNat = 5 := rfl
    rw [BitVec.toNat_setWidth, h32, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · rintro rfl; rfl

private abbrev lkTcAccelErrTailExpr (tc : BitVec 64) (werr : BitVec 32) :
    Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun Js => Blocks.cons (fun _ => .ret (rs := [i64]) (Arg.imm 0, ()))
    Blocks.nil) fun Js =>
  .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
          args := (Arg.var werr, Arg.imm 1, ()) } fun p =>
  .jnz (Arg.var p.1)
    (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
      (Arg.var tc, Arg.imm 15, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()) fun _ => .jump Js.1 ())
    (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .jump Js.1 ()) Blocks.nil) fun Js2 =>
      .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 .bool (by decide),
              args := (Arg.var werr, Arg.imm 3, ()) } fun p2 =>
      .jnz (Arg.var p2.1)
        (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
          (Arg.var tc, Arg.imm 16, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()) fun _ => .jump Js2.1 ())
        (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
          (Arg.var tc, Arg.imm 17, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()) fun _ => .jump Js2.1 ()))

private theorem lk_tc_accel_err_tail_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    {tc : BitVec 64} {werr : BitVec 32} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hse : lkTcSetErrSpec (tc, lkWhnfErrToTcErr werr, 0#64, 0#64, 0#64, ()) m
      (fun () m' => Q (0#64, ()) m') (fun _ _ _ _ => False)) :
    wpRoInd ro Γ Ψ Q X (lkTcAccelErrTailExpr tc werr) m := by
  dsimp only [lkTcAccelErrTailExpr]
  by_cases hw1 : werr = 1#32
  · subst hw1
    simp only [lkWhnfErrToTcErr, ↓reduceIte] at hse
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wpRoInd_call_of_spec; apply hSetErr; dsimp only [vals, Arg.val]
        exact lkTcSetErrSpec_mono hse fun () m' h' => by sym => fsteps
  · by_cases hw3 : werr = 3#32
    · subst hw3
      simp only [lkWhnfErrToTcErr, show (3#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte] at hse
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wpRoInd_call_of_spec; apply hSetErr; dsimp only [vals, Arg.val]
          exact lkTcSetErrSpec_mono hse fun () m' h' => by sym => fsteps
    · simp only [lkWhnfErrToTcErr, ite_eq_right hw1, ite_eq_right hw3] at hse
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wpRoInd_call_of_spec; apply hSetErr; dsimp only [vals, Arg.val]
          exact lkTcSetErrSpec_mono hse fun () m' h' => by sym => fsteps

private abbrev lkTcAccelPostTryExpr (tc rt raw hooks e : BitVec 64) :
    Expr Val Cont [i64] :=
  .call "lk_cpp0_try_reduce_accel_gated" (as := [i64, i64, i64, i64, i32]) (bs := [i64])
    (Arg.var rt, Arg.var raw, Arg.var hooks, Arg.var e, Arg.imm 1, ()) fun pR =>
  .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var raw, Arg.imm 56, ()) }
    fun p1 =>
  .load i64 (Arg.var p1.1) fun ld =>
  .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tc, Arg.imm 64, ()) }
    fun p2 =>
  .store (t := i64) (Arg.var ld) (Arg.var p2.1)
    (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var raw, Arg.imm 64, ()) }
      fun p3 =>
    .load i32 (Arg.var p3.1) fun ldW =>
    .call "c0_mheap_free" (as := [i64, i64]) (bs := []) (Arg.var rt, Arg.var raw, ()) fun _ =>
    .let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 .bool (by decide),
            args := (Arg.var ldW, Arg.imm 0, ()) } fun p4 =>
    .jnz (Arg.var p4.1)
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => lkTcAccelErrTailExpr tc ldW)
          Blocks.nil) fun Js =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 .bool (by decide),
                args := (Arg.var pR.1, Arg.imm 0, ()) } fun p5 =>
        .jnz (Arg.var p5.1)
          (.call "lk_dec" (as := [i64, i64]) (bs := [i32]) (Arg.var rt, Arg.var pR.1, ())
            fun _ => .jump Js.1 ())
          (.jump Js.1 ()))
      (.ret (rs := [i64]) (Arg.var pR.1, ())))

private theorem lk_tc_accel_post_try_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    {tc rt raw hooks e : BitVec 64} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hTrySpec :
      lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
        (fun (r, ()) m3 =>
          ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
            (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
            (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
            (cell64 (tc + 64#64) fuelOld ⋆
              lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr
                uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
            ∀ m4,
              (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
              c0MheapFreeSpec (rt, raw, ()) m4
                (fun () m5 =>
                  if werr ≠ 0#32 then
                    let ec := lkWhnfErrToTcErr werr
                    if r ≠ 0#64 then
                      lkDecCoreSpec (rt, r, ()) m5
                        (fun _ m6 =>
                          lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                            (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
                        (fun _ _ _ _ => False)
                    else
                      lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                        (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
                  else
                    Q (r, ()) m5)
                (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) :
    wpRoInd ro Γ Ψ Q X (lkTcAccelPostTryExpr tc rt raw hooks e) m2 := by
  dsimp only [lkTcAccelPostTryExpr]
  refine ⟨_, fun _ _ _ _ => False,
    hTryGated (rt, raw, hooks, e, 1#32, ()) m2 _ (fun _ _ _ _ => False) hTrySpec,
    ?_, fun _ _ _ _ hf => False.elim hf⟩
  rintro ⟨r, ⟨⟩⟩ m3
    ⟨fuelOld, fuelNew, werr, e', wcE, wcC, wcL, dcE, dcC, dcL,
     cenv', cver', uc', pi', cpi', R3, hm3, hfree⟩
  unfold lkWhnfCtxMem at hm3
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wpRoInd_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
      refine c0MheapFreeSpec_mono
        (hfree _ (lkWhnfCtxMem_to_region96_mid (by unfold lkWhnfCtxMem; framecalc)))
        fun () m5 h5 => ?_
      clear hm3 hfree hFree hTryGated
      by_cases hwerr0 : werr = 0#32
      · subst hwerr0
        simp only [not_true_eq_false, ↓reduceIte] at h5
        sym => fsteps
      · rw [ite_eq_left hwerr0] at h5
        sym =>
          fstep
          fstep
          ftactic =>
            intro Je hJe
            have hErr : ∀ m6,
                lkTcSetErrSpec (tc, lkWhnfErrToTcErr werr, 0#64, 0#64, 0#64, ()) m6
                  (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False) →
                Je.1 () m6 := fun m6 hse =>
              hJe.1 () m6 (lk_tc_accel_err_tail_wp ro Γ Ψ hSetErr hse)
            clear hJe hSetErr
            by_cases hr0 : r = 0#64
            · subst hr0
              simp only [not_true_eq_false, ↓reduceIte] at h5
              sym => fsteps; tactic => exact hErr m5 h5
            · rw [ite_eq_left hr0] at h5
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wpRoInd_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  exact lkDecCoreSpec_mono h5 fun _ m6 h6 => hErr m6 h6

public section

/-- **Real FrameCalc V2.10 `Func.wpRoInd` WP Proof on Compiled LIVE `lk_tc_accel_dispatch.body`**
(`TypeChecker/State.lean:1392-1445`, `XPost := False`, `<= std3`): covers EVERY branch! -/
theorem lk_tc_accel_dispatch_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ)) :
    ∀ xs m Q X, lkTcAccelDispatchSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_tc_accel_dispatch.body xs m Q X := by
  dsimp [lk_tc_accel_dispatch]
  rintro ⟨tc, e, ⟨⟩⟩ m Q X ⟨hooks, Rh0, hm0, hspec⟩
  unfold Func.wpRoInd lk_tc_accel_dispatch_body
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0] at hspec; subst hh0; sym => fsteps
  · rw [ite_eq_right hh0] at hspec
    rcases hspec with ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, Rh, hmH, hbr⟩
    unfold lkAccelHooksMem at hmH
    by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hdis] at hbr
      rcases hdis with rfl | rfl | hin
      · sym => fsteps
      · by_cases hcb : cb = 0#64
        · subst hcb; sym => fsteps
        · sym => fsteps
      · by_cases hcb : cb = 0#64
        · subst hcb; sym => fsteps
        · by_cases hwp : wpMode = 0#32
          · subst hwp; sym => fsteps
          · sym => fsteps
    · rw [ite_eq_right hdis] at hbr
      have hcbNe : cb ≠ 0#64 := fun h => hdis (Or.inl h)
      have hwpNe : wpMode ≠ 0#32 := fun h => hdis (Or.inr (Or.inl h))
      have hin0 : inHook = 0#32 := Classical.byContradiction fun h => hdis (Or.inr (Or.inr h))
      subst hin0; clear hdis
      by_cases hbad : e = 0#64 ∨ isTaggedScalar e = true
      · rw [ite_eq_left hbad] at hbr
        rcases hbad with rfl | hsc
        · sym => fsteps; ftactic => unfold lkAccelHooksMem; framecalc
        · by_cases he0 : e = 0#64
          · subst he0; sym => fsteps; ftactic => unfold lkAccelHooksMem; framecalc
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wpRoInd_call_of_spec; apply hScal
                dsimp only [vals, Arg.val, lkIsScalarSpec]
                rw [ite_eq_left hsc]
                sym => fsteps; ftactic => unfold lkAccelHooksMem; framecalc
      · rw [ite_eq_right hbad] at hbr
        have he0 : e ≠ 0#64 := fun h => hbad (Or.inl h)
        have hscF : isTaggedScalar e = false :=
          Bool.eq_false_iff.mpr fun h => hbad (Or.inr h)
        rcases hbr with ⟨eHdr, Re, hmHdr, htagBr⟩
        clear hbad
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wpRoInd_call_of_spec; apply hScal
            dsimp only [vals, Arg.val, lkIsScalarSpec]
            rw [ite_eq_right (by simp [hscF])]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wpRoInd_call_of_spec; apply hTag
                dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by simp [hscF])]
                refine ⟨eHdr, Re, hmHdr, ?_⟩
                by_cases htag5 : eHdr.tag ≠ 5#8
                · rw [ite_eq_left htag5] at htagBr
                  have h32 : eHdr.tag.setWidth 32 ≠ 5#32 :=
                    fun h => htag5 (bv32_eq_5_iff.mp h)
                  sym => fsteps; ftactic => unfold lkAccelHooksMem; framecalc
                · rw [ite_eq_right htag5] at htagBr
                  have ht5 : eHdr.tag = 5#8 := Classical.byContradiction fun h => htag5 h
                  have h32 : eHdr.tag.setWidth 32 = 5#32 := bv32_eq_5_iff.mpr ht5
                  rcases htagBr with ⟨eData, ⟨Fd, hmData⟩, hgndBr⟩
                  clear htag5
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wpRoInd_call_of_spec; apply hGnd
                      dsimp only [vals, Arg.val, lkExprIsGroundSpec, lkExprDataSpec]
                      refine ⟨eHdr, eData, Fd, hmData, ?_⟩
                      by_cases hng : lkDataIsGround eData = false
                      · rw [ite_eq_left hng] at hgndBr
                        simp only [hng, Bool.false_eq_true, ↓reduceIte]
                        sym => fsteps; ftactic => unfold lkAccelHooksMem; framecalc
                      · have hg : lkDataIsGround eData = true := bool_eq_true_of_ne_false hng
                        rw [ite_eq_right hng] at hgndBr
                        simp only [hg, ↓reduceIte]
                        rcases hgndBr with ⟨st, rt, Rst, hmSt, hmalloc⟩
                        clear hScal hTag hGnd hm0 Rh0 hmH Rh hmHdr Re Fd hmData
                          ht5 h32 hng hg hcbNe hwpNe he0 hscF
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wpRoInd_call_of_spec; apply hMalloc
                            dsimp only [vals, Arg.val]
                            refine c0MheapMallocSpec_mono hmalloc fun (raw, ()) m1 h1 => ?_
                            dsimp only at h1
                            by_cases hraw0 : raw = 0#64
                            · rw [ite_eq_left hraw0] at h1; subst hraw0
                              clear hMalloc hFree hDec hTryGated hmSt Rst
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wpRoInd_call_of_spec; apply hSetErr
                                  dsimp only [vals, Arg.val]
                                  exact lkTcSetErrSpec_mono h1 fun () m2 hQ2 => by
                                    sym => fsteps
                            · rw [ite_eq_right hraw0] at h1
                              rcases h1 with ⟨envP, fuel0, R1, hEnvBr⟩
                              clear hMalloc hmSt Rst
                              let afterPost : Post [i64] := fun (r, ()) m3 =>
                                ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                                  (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                                  (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                                  (cell64 (tc + 64#64) fuelOld ⋆
                                    lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr
                                      uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                                  ∀ m4,
                                    (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                                    c0MheapFreeSpec (rt, raw, ()) m4
                                      (fun () m5 =>
                                        if werr ≠ 0#32 then
                                          let ec := lkWhnfErrToTcErr werr
                                          if r ≠ 0#64 then
                                            lkDecCoreSpec (rt, r, ()) m5
                                              (fun _ m6 =>
                                                lkTcSetErrSpec
                                                  (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                                  (fun () m7 => Q (0#64, ()) m7)
                                                  (fun _ _ _ _ => False))
                                              (fun _ _ _ _ => False)
                                          else
                                            lkTcSetErrSpec
                                              (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                              (fun () m6 => Q (0#64, ()) m6)
                                              (fun _ _ _ _ => False)
                                        else
                                          Q (r, ()) m5)
                                      (fun _ _ _ _ => False)
                              have hUnify :
                                  ∃ (envVer : BitVec 64) (R1' : Mem 64 → Prop),
                                    (cell64 tc st ⋆ cell64 (st + 16#64) envP ⋆
                                      cell64 (tc + 64#64) fuel0 ⋆ region raw 96 ⋆ R1') m1 ∧
                                    (envP ≠ 0#64 → ∃ R1e : Mem 64 → Prop,
                                      R1' = (cell64 (envP + 40#64) envVer ⋆ R1e)) ∧
                                    (∀ m2,
                                      (cell64 tc st ⋆ cell64 (st + 16#64) envP ⋆
                                        cell64 (tc + 64#64) fuel0 ⋆
                                        lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64
                                          fuel0 0#32 0#32 1#32 1#32 envP
                                          (if envP = 0#64 then 0#64 else envVer) ⋆ R1') m2 →
                                      lkCpp0TryReduceAccelGatedSpec Ψ
                                        (rt, raw, hooks, e, 1#32, ()) m2 afterPost
                                        (fun _ _ _ _ => False)) := by
                                by_cases henv0 : envP = 0#64
                                · rw [ite_eq_left henv0] at hEnvBr; subst henv0
                                  rcases hEnvBr with ⟨hm1, hcont⟩
                                  exact ⟨0#64, R1, hm1, fun h => absurd rfl h,
                                    fun m2 hm2 => hcont m2 (by simpa using hm2)⟩
                                · rw [ite_eq_right henv0] at hEnvBr
                                  rcases hEnvBr with ⟨envVer, hm1, hcont⟩
                                  refine ⟨envVer, cell64 (envP + 40#64) envVer ⋆ R1,
                                    by fperm hm1, fun _ => ⟨R1, rfl⟩, fun m2 hm2 => ?_⟩
                                  rw [ite_eq_right henv0] at hm2
                                  exact hcont m2 (by fperm hm2)
                              rcases hUnify with ⟨envVer, R1', hm1, hR1e, hcont⟩
                              clear hEnvBr
                              obtain ⟨w0, w8, w16, w24, w32, w40, w48, w56, w64, w68, w72,
                                  w76, w80, w88, hm1c⟩ :=
                                region96_to_lkWhnfCtxMem (by fperm hm1 :
                                  (region raw 96 ⋆ (cell64 tc st ⋆ cell64 (st + 16#64) envP ⋆
                                    cell64 (tc + 64#64) fuel0 ⋆ R1')) m1)
                              unfold lkWhnfCtxMem at hm1c
                              clear hm1
                              by_cases henv0 : envP = 0#64
                              · subst henv0
                                simp only [↓reduceIte] at hcont
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact lk_tc_accel_post_try_wp ro Γ Ψ hFree hSetErr hDec
                                      hTryGated (hcont _ (by unfold lkWhnfCtxMem; framecalc))
                              · obtain ⟨R1e, rfl⟩ := hR1e henv0
                                simp only [ite_eq_right henv0] at hcont
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact lk_tc_accel_post_try_wp ro Γ Ψ hFree hSetErr hDec
                                      hTryGated (hcont _ (by unfold lkWhnfCtxMem; framecalc))

/-! ## 2. Closed `336`-Function `ModuleOkRoInd` Extending `lkTcStateFullCertMod` With LIVE
`lk_tc_accel_dispatch` -/

/-- The `3` live Mode-V acceleration functions appended to `lkTcStateFullCertMod` (`333` fns)
in callees-first topological order. -/
@[expose] def lkTcStateLiveExtra_fns : List Fn :=
  [ lk_cpp0_try_reduce_accel, lk_cpp0_try_reduce_accel_gated, lk_tc_accel_dispatch ]

/-- Specification table for `lkTcStateLiveExtra_fns`, parametric over `Ψ : CodeSpecEnv`. -/
@[expose] def lkTcStateLiveExtraSpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  [ ⟨"lk_cpp0_try_reduce_accel", [i64, i64, i64, i64], [i64],
      lkCpp0TryReduceAccelSpec Ψ, false⟩
  , ⟨"lk_cpp0_try_reduce_accel_gated", [i64, i64, i64, i64, i32], [i64],
      lkCpp0TryReduceAccelGatedSpec Ψ, false⟩
  , ⟨"lk_tc_accel_dispatch", [i64, i64], [i64],
      lkTcAccelDispatchSpec Ψ, false⟩ ]

/-- Closed `336`-function acyclic module (`333` `lkTcStateFullCertMod` + `3` live Mode-V
`callInd` functions, certifying LIVE `"lk_tc_accel_dispatch"` — NOT `lk_tc_accel_dispatch_noop`!
`0` externs, `0` exits, `0` rodata). -/
@[expose] def lkTcStateLiveCertMod : LeanQbe.T.Module :=
  { fns := lkTcStateFullCertMod.fns ++ lkTcStateLiveExtra_fns
    externs := []
    exits := [] }

/-- Combined specification table (`336` entries) for `lkTcStateLiveCertMod`. -/
@[expose] def lkTcStateLiveCertSpecs (Ψ : CodeSpecEnv) : List SpecEntry :=
  lkTcStateFullCertSpecs ++ lkTcStateLiveExtraSpecs Ψ

/-- Canonical specification environment for `lkTcStateLiveCertMod`. -/
abbrev lkTcStateLiveCertEnv (Ψ : CodeSpecEnv) : Env :=
  Env.ofTable (lkTcStateLiveCertSpecs Ψ)

theorem lkTcStateLiveCertMod_checkAcyclicTrie :
    lkTcStateLiveCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkTcStateLiveCertSpecs_sigs (Ψ : CodeSpecEnv) :
    (lkTcStateLiveCertSpecs Ψ).map SpecEntry.sig = lkTcStateLiveCertMod.fns.map Fn.sig := by
  simp only [lkTcStateLiveCertSpecs, lkTcStateLiveCertMod, List.map_append]
  rw [lkTcStateFullCertSpecs_sigs]
  rfl

theorem lkTcStateLiveCertSpecs_nodup (Ψ : CodeSpecEnv) :
    ((lkTcStateLiveCertSpecs Ψ).map SpecEntry.name).Nodup := by
  have hnames :
      (lkTcStateLiveCertSpecs Ψ).map SpecEntry.name = lkTcStateLiveCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) (lkTcStateLiveCertSpecs_sigs Ψ)
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkTcStateLiveCertMod_checkAcyclicTrie hnames

theorem lkTcStateLiveCertEnv_sat (Ψ : CodeSpecEnv) :
    (lkTcStateLiveCertEnv Ψ).Sat (lkTcStateLiveCertSpecs Ψ) :=
  Env.Sat.ofTable_self (lkTcStateLiveCertSpecs_nodup Ψ)

theorem lkTcStateLiveCertMod_fn_count : lkTcStateLiveCertMod.fns.length = 336 := by
  have hbase := lkTcStateFullCertMod_fn_count
  have hex : lkTcStateLiveExtra_fns.length = 3 := rfl
  simp only [lkTcStateLiveCertMod, List.length_append, hbase, hex]

theorem lk_tc_accel_dispatch_in_liveMod : lk_tc_accel_dispatch ∈ lkTcStateLiveCertMod.fns := by
  simp [lkTcStateLiveCertMod, lkTcStateLiveExtra_fns]

end

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with | nil => exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem ofTable_append_left {tbl1 tbl2 : List SpecEntry}
    (hnd : ((tbl1 ++ tbl2).map SpecEntry.name).Nodup)
    {f : Sym} (hmem : f ∈ tbl1.map SpecEntry.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable (tbl1 ++ tbl2) f as bs xs m Q X) :
    Env.ofTable tbl1 f as bs xs m Q X := by
  induction tbl1 with
  | nil => simp at hmem
  | cons e es ih =>
    simp only [List.cons_append, Env.ofTable] at h ⊢
    rcases h with hl | ⟨hne, hr⟩
    · exact Or.inl hl
    · rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [List.map_append, List.mem_append] at hnd
        have hnot : e.name ∉ (es ++ tbl2).map SpecEntry.name := by
          simpa [List.map_append] using hnd.1
        have hfalse : ∀ {l : List SpecEntry}, e.name ∉ l.map SpecEntry.name →
            ¬ Env.ofTable l e.name as bs xs m Q X := by
          intro l; induction l with
          | nil => intro _ hf; exact hf
          | cons e' l' ihl =>
            intro hnl ho
            simp only [List.map_cons, List.mem_cons, not_or] at hnl
            rcases ho with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, ho'⟩
            · exact hnl.1 heq.symm
            · exact ihl hnl.2 ho'
        exact False.elim (hfalse hnot hr)
      · exact Or.inr ⟨hne, ih hnd.2 hmem' hr⟩

private theorem ofTable_append_right {tbl1 tbl2 : List SpecEntry}
    {f : Sym} (hnot : f ∉ tbl1.map SpecEntry.name)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable (tbl1 ++ tbl2) f as bs xs m Q X) :
    Env.ofTable tbl2 f as bs xs m Q X := by
  induction tbl1 with
  | nil => exact h
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, Env.ofTable] at h
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hr⟩
    · exact absurd heq.symm hnot.1
    · exact ih hnot.2 hr

private theorem tableImpl_false_map (Γ : Env) :
    ∀ fs : List Fn, TableImpl Γ fs
      (fs.map fun f => ⟨f.name, f.as, f.rs, fun _ _ _ _ => False, false⟩)
  | [] => trivial
  | _ :: gs => ⟨⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ h => False.elim h⟩, tableImpl_false_map Γ gs⟩

public section

theorem lkTcStateLiveCertMod_allFns_wf : AllFns Fn.Wf lkTcStateLiveCertMod.fns :=
  allFns_append lkTcStateFullCertMod_allFns_wf
    ⟨lk_cpp0_try_reduce_accel_wf, lk_cpp0_try_reduce_accel_gated_wf,
     lk_tc_accel_dispatch_wf, trivial⟩

end

private theorem lkTcStateLiveCertMod_roOk :
    ∀ fn ∈ lkTcStateLiveCertMod.fns, fn.roOk [] := by
  intro fn hmem
  apply Fn.roOk_of_checkRoOk
  have h1 : c0MultiHeapMod.fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h2 : lkEnvRuntime_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h3 : lkEnvDeclFull_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h4 : lkEnvUpstreamCert_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h5 : lkEnvTableFull_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h6 : lkEnvWhnfCert_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h7 : lkTcCoreBridge_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h8 : lkLocalCtxCore_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h9 : lkTcExtraHelpers_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h10 : lkTcStateClosed_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have h11 : lkTcStateLiveExtra_fns.all (Fn.checkRoOk []) = true := by t_kernel_rfl
  have hall : lkTcStateLiveCertMod.fns.all (Fn.checkRoOk []) = true := by
    simp only [lkTcStateLiveCertMod, lkTcStateFullCertMod, lkEnvCertMod, List.all_append,
      Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  exact List.all_eq_true.mp hall fn hmem

private theorem lkTcStateLiveCertMod_struct_ok :
    lkTcStateLiveCertMod.namesNodup ∧
    ∀ pre fn post, lkTcStateLiveCertMod.fns = pre ++ fn :: post →
      fn.Wf ∧
      fn.callsOk (pre.map Fn.sig ++ lkTcStateLiveCertMod.externs.map Extern.sig)
        lkTcStateLiveCertMod.exits := by
  let dummyTbl : List SpecEntry :=
    lkTcStateLiveCertMod.fns.map fun f => ⟨f.name, f.as, f.rs, fun _ _ _ _ => False, false⟩
  have hnames : dummyTbl.map SpecEntry.name = lkTcStateLiveCertMod.fns.map Fn.name := by
    simp only [dummyTbl, List.map_map, Function.comp_def]
  have hMod : ModuleOk (Env.ofTable dummyTbl) lkTcStateLiveCertMod :=
    ModuleOk.ofCanonicalTrie lkTcStateLiveCertMod_checkAcyclicTrie lkTcStateLiveCertMod_allFns_wf
      hnames (fun Γ _ => tableImpl_false_map Γ lkTcStateLiveCertMod.fns)
  exact ⟨hMod.nodup, fun pre fn post hsplit =>
    let h := hMod.fnsOk pre fn post hsplit; ⟨h.1, h.2.1⟩⟩

public theorem lkTcStateLiveCertEnv_has_mheap (Ψ : CodeSpecEnv) :
    (lkTcStateLiveCertEnv Ψ).Sat multiHeapSpecs := by
  obtain ⟨hFull, _⟩ := sat_append_split (lkTcStateLiveCertEnv_sat Ψ)
  obtain ⟨h0, _⟩ := sat_append_split hFull
  obtain ⟨h1, _⟩ := sat_append_split h0
  obtain ⟨h2, _⟩ := sat_append_split h1
  obtain ⟨hEnv, _⟩ := sat_append_split h2
  obtain ⟨hE0, _⟩ := sat_append_split hEnv
  obtain ⟨hE1, _⟩ := sat_append_split hE0
  obtain ⟨hE2, _⟩ := sat_append_split hE1
  obtain ⟨hE3, _⟩ := sat_append_split hE2
  exact (sat_append_split hE3).1

public theorem lkTcStateLiveCertEnv_has_mheap_init (Ψ : CodeSpecEnv) :
    (lkTcStateLiveCertEnv Ψ).Has "c0_mheap_init" c0MheapInitSpec :=
  has_c0_mheap_init (sat_append_split (lkTcStateLiveCertEnv_has_mheap Ψ)).2

public theorem lkTcStateLiveCertEnv_has_mheap_add_region (Ψ : CodeSpecEnv) :
    (lkTcStateLiveCertEnv Ψ).Has "c0_mheap_add_region" c0MheapAddRegionSpec :=
  has_c0_mheap_add_region (sat_append_split (lkTcStateLiveCertEnv_has_mheap Ψ)).2

private theorem liveEnv_has_rt (Ψ : CodeSpecEnv) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs) :
    (lkTcStateLiveCertEnv Ψ).Has nm S := by
  obtain ⟨hFull, _⟩ := sat_append_split (lkTcStateLiveCertEnv_sat Ψ)
  obtain ⟨h0, _⟩ := sat_append_split hFull
  obtain ⟨h1, _⟩ := sat_append_split h0
  obtain ⟨h2, _⟩ := sat_append_split h1
  obtain ⟨hEnv, _⟩ := sat_append_split h2
  obtain ⟨hE0, _⟩ := sat_append_split hEnv
  obtain ⟨hE1, _⟩ := sat_append_split hE0
  obtain ⟨hE2, _⟩ := sat_append_split hE1
  obtain ⟨hE3, _⟩ := sat_append_split hE2
  exact has_of_sat_mem (sat_append_split hE3).2 nm S hmem

private theorem liveEnv_has_whnf (Ψ : CodeSpecEnv) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkEnvWhnfCertSpecs) :
    (lkTcStateLiveCertEnv Ψ).Has nm S := by
  obtain ⟨hFull, _⟩ := sat_append_split (lkTcStateLiveCertEnv_sat Ψ)
  obtain ⟨h0, _⟩ := sat_append_split hFull
  obtain ⟨h1, _⟩ := sat_append_split h0
  obtain ⟨h2, _⟩ := sat_append_split h1
  obtain ⟨hEnv, _⟩ := sat_append_split h2
  exact has_of_sat_mem (sat_append_split hEnv).2 nm S hmem

private theorem liveEnv_has_state (Ψ : CodeSpecEnv) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateClosedSpecs) :
    (lkTcStateLiveCertEnv Ψ).Has nm S := by
  obtain ⟨hFull, _⟩ := sat_append_split (lkTcStateLiveCertEnv_sat Ψ)
  exact has_of_sat_mem (sat_append_split hFull).2 nm S hmem

private theorem liveEnv_has_extra (Ψ : CodeSpecEnv) {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ lkTcStateLiveExtraSpecs Ψ) :
    (lkTcStateLiveCertEnv Ψ).Has nm S :=
  has_of_sat_mem (sat_append_split (lkTcStateLiveCertEnv_sat Ψ)).2 nm S hmem

public section

/-- Direct `wpRoInd` soundness of every function in `lkTcStateLiveCertMod` (`336` fns) under
any Harvard `(ro, Ψ)`. -/
theorem lkTcStateLiveCertMod_wpRoInd_ok (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ f ∈ lkTcStateLiveCertMod.fns,
      f.Wf ∧
      ∀ xs m Q X, lkTcStateLiveCertEnv Ψ f.name f.as f.rs xs m Q X →
        Func.wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ f.body xs m Q X := by
  have hMh := lkTcStateLiveCertEnv_has_mheap Ψ
  have hMalloc : (lkTcStateLiveCertEnv Ψ).Has "c0_mheap_malloc" c0MheapMallocSpec :=
    has_c0_mheap_malloc (sat_append_split hMh).2
  have hFree : (lkTcStateLiveCertEnv Ψ).Has "c0_mheap_free" c0MheapFreeSpec :=
    has_c0_mheap_free (sat_append_split hMh).2
  have hScal : (lkTcStateLiveCertEnv Ψ).Has "lk_is_scalar" lkIsScalarSpec :=
    liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTag : (lkTcStateLiveCertEnv Ψ).Has "lk_obj_tag" lkObjTagSpec :=
    liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDec : (lkTcStateLiveCertEnv Ψ).Has "lk_dec" lkDecCoreSpec :=
    liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : (lkTcStateLiveCertEnv Ψ).Has "lk_ctor_get" lkCtorGetSpec :=
    liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGnd : (lkTcStateLiveCertEnv Ψ).Has "lk_expr_is_ground" lkExprIsGroundSpec :=
    liveEnv_has_whnf Ψ (by
      dsimp only [lkEnvWhnfCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetErr : (lkTcStateLiveCertEnv Ψ).Has "lk_tc_set_err" lkTcSetErrSpec :=
    liveEnv_has_state Ψ (by
      dsimp only [lkTcStateClosedSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hTry : (lkTcStateLiveCertEnv Ψ).Has "lk_cpp0_try_reduce_accel"
      (lkCpp0TryReduceAccelSpec Ψ) :=
    liveEnv_has_extra Ψ List.mem_cons_self
  have hTryGated : (lkTcStateLiveCertEnv Ψ).Has "lk_cpp0_try_reduce_accel_gated"
      (lkCpp0TryReduceAccelGatedSpec Ψ) :=
    liveEnv_has_extra Ψ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hFullImpl : TableImpl (lkTcStateLiveCertEnv Ψ) lkTcStateFullCertMod.fns
      lkTcStateFullCertSpecs :=
    lkTcStateFullCert (lkTcStateLiveCertEnv Ψ) (Env.Sat.nil _)
      (sat_append_split (lkTcStateLiveCertEnv_sat Ψ)).1
  have hTryWp := lk_cpp0_try_reduce_accel_wp ro (lkTcStateLiveCertEnv Ψ) Ψ
    hScal hTag hGnd hGet hDec
  have hTryGatedWp := lk_cpp0_try_reduce_accel_gated_wp ro (lkTcStateLiveCertEnv Ψ) Ψ hTry
  have hDispWp := lk_tc_accel_dispatch_wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ
    hScal hTag hGnd hMalloc hFree hSetErr hDec hTryGated
  have hNdBase := Module.fns_namesNodup_of_checkAcyclicTrie lkTcStateFullCertMod_checkAcyclicTrie
  have hNdAll := lkTcStateLiveCertSpecs_nodup Ψ
  have hBaseNames :
      lkTcStateFullCertSpecs.map SpecEntry.name = lkTcStateFullCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkTcStateFullCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  have hNotInBase : ∀ nm ∈ (lkTcStateLiveExtraSpecs Ψ).map SpecEntry.name,
      nm ∉ lkTcStateFullCertSpecs.map SpecEntry.name := by
    have hnd : (lkTcStateFullCertSpecs.map SpecEntry.name ++
        (lkTcStateLiveExtraSpecs Ψ).map SpecEntry.name).Nodup := by
      simpa [lkTcStateLiveCertSpecs, List.map_append] using hNdAll
    intro nm hmemE hmemB
    exact (List.nodup_append.mp hnd).2.2 _ hmemB _ hmemE rfl
  intro f hf
  refine ⟨lkTcStateLiveCertMod_allFns_wf.mem f hf, fun xs m Q X hs => ?_⟩
  simp only [lkTcStateLiveCertMod, List.mem_append] at hf
  rcases hf with hB | hE
  · have hmemNm : f.name ∈ lkTcStateFullCertSpecs.map SpecEntry.name := by
      rw [hBaseNames]; exact List.mem_map_of_mem hB
    have hs1 : lkTcStateFullCertEnv f.name f.as f.rs xs m Q X :=
      ofTable_append_left hNdAll hmemNm hs
    exact func_wp_to_wpRoInd (Env.ofTable_sound hNdBase hFullImpl f hB xs m Q X hs1)
  · simp only [lkTcStateLiveExtra_fns, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    · have hsE := ofTable_append_right (hNotInBase _ List.mem_cons_self) hs
      simp only [lkTcStateLiveExtraSpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨_, hsp⟩ | ⟨hne, _⟩
      · exact hTryWp xs m Q X hsp
      · dsimp only [lk_cpp0_try_reduce_accel] at hne
        exact False.elim (hne ⟨trivial, rfl, rfl⟩)
    · have hsE := ofTable_append_right
        (hNotInBase _ (List.mem_cons_of_mem _ List.mem_cons_self)) hs
      simp only [lkTcStateLiveExtraSpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd heq (by decide)
      · rcases hrest with ⟨_, hsp⟩ | ⟨hne, _⟩
        · exact hTryGatedWp xs m Q X hsp
        · dsimp only [lk_cpp0_try_reduce_accel_gated] at hne
          exact False.elim (hne ⟨trivial, rfl, rfl⟩)
    · have hsE := ofTable_append_right
        (hNotInBase _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hs
      simp only [lkTcStateLiveExtraSpecs, Env.ofTable, SpecEntry.cast, SpecEntry.eff] at hsE
      rcases hsE with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd heq (by decide)
      · rcases hrest with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, hrest2⟩
        · exact absurd heq (by decide)
        · rcases hrest2 with ⟨_, hsp⟩ | ⟨hne, _⟩
          · exact hDispWp xs m Q X hsp
          · dsimp only [lk_tc_accel_dispatch] at hne
            exact False.elim (hne ⟨trivial, rfl, rfl⟩)

/-- **Closed `336`-function `ModuleOkRoInd` certifying LIVE `lk_tc_accel_dispatch`** (extending
`lkTcStateFullCertMod`'s `333` fns with `[lk_cpp0_try_reduce_accel, lk_cpp0_try_reduce_accel_gated,
lk_tc_accel_dispatch]`, `<= std3`, `0` `sorry`, `XPost := False`, `0` externs, `0` exits)! -/
theorem lkTcStateLiveCertMod_moduleOkRoInd (Ψ : RoState → CodeSpecEnv) :
    ModuleOkRoInd (fun ro => lkTcStateLiveCertEnv (Ψ ro)) Ψ lkTcStateLiveCertMod := by
  refine ⟨?_, (fun _ hd => nomatch hd), fun ro _ _ pre fn post hsplit => ?_⟩
  · simpa [Module.allNamesNodup, Module.namesNodup, Module.allNames, Module.roNames,
      lkTcStateLiveCertMod] using lkTcStateLiveCertMod_struct_ok.1
  · have hst := lkTcStateLiveCertMod_struct_ok.2 pre fn post hsplit
    have hmem : fn ∈ lkTcStateLiveCertMod.fns := hsplit ▸ by simp
    refine ⟨hst.1, hst.2, ?_, (lkTcStateLiveCertMod_wpRoInd_ok ro (Ψ ro) fn hmem).2⟩
    simpa [Module.roNames, lkTcStateLiveCertMod] using lkTcStateLiveCertMod_roOk fn hmem

/-- Closed public API corollary for LIVE `lk_tc_accel_dispatch` under `lkTcStateLiveCertEnv Ψ`. -/
theorem lk_tc_accel_dispatch_cert (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkTcAccelDispatchSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ lk_tc_accel_dispatch.body xs m Q X :=
  fun xs m Q X hs =>
    (lkTcStateLiveCertMod_wpRoInd_ok ro Ψ lk_tc_accel_dispatch
      lk_tc_accel_dispatch_in_liveMod).2 xs m Q X
      (liveEnv_has_extra Ψ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        xs m Q X hs)

/-! ## 3. Mode-V Composition: Live `lk_tc_accel_dispatch` × `JitWpBackend` × `ProofGate` ×
Factored Empty-`lctx` `lk_tc_check` Contract -/

/-- Factored bridge from verified read-only C0 `lk_hook_prepare_wp_ro` (`DispatchWpCert`,
71-fn `ModuleOk` certifying `RoExprClosedStd3` + `roVerifyEnvPinnedPure` incl. `LK_PIN_KIND_QUOT`
+ binder-depth/`Level.mvar` DFS) to the high-fidelity `Env.Spec` specification layer. -/
structure LkRoPrepareBridge (ns : LkAccelNames) (env : LkEnv)
    (pe : RoProofEnv) (pins : List RoPinSpec)
    (rslOpt evalOpt : Option RoNameVal) : Prop where
  env_pinned_of_ro : roVerifyEnvPinnedPure pe.base pins = true → LkEnvPinnedForLqb0 ns env
  closedStd3_of_ro : ∀ (ex : RoExprVal) (tr : RoWpTrigVal) (e h : LkExpr)
    (prog : Nat) (inBs : List UInt8) (scrLen fuel : Nat),
    roRecognizeWpTriggerPure ex rslOpt evalOpt = some tr →
    RoExprClosedStd3 pe tr.proofExpr →
    tr.kind = 0#32 →
    tr.progNat = prog →
    tr.inBufNat = encodeBytesU8 inBs →
    tr.scrLen = scrLen →
    tr.fuel = fuel →
    e = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h →
    LkExprClosedStd3 env h

/-- Explicitly factored host-shim empty-`lctx` `lk_tc_check(proof_expr)` contract:
isolates the exact remaining host-shim interface between read-only C0 `lk_hook_prepare_wp_ro`
and `LkKernelStd3Sound` (already discharged for `lkTrSpecGate`/`lkTrSpecGateB8` in
`EngineProofs` & `Spec/CallSafeAdequacy`). -/
structure LkEmptyLctxCheckContract (ns : LkAccelNames) (env : LkEnv)
    (emptyLctxCheck : LkExpr → LkExpr → Prop) : Prop where
  check_requires_closedStd3 : ∀ h ty, emptyLctxCheck h ty → LkExprClosedStd3 env h
  kernel_std3_sound : LkEnvPinnedForLqb0 ns env → LkKernelStd3Sound ns env emptyLctxCheck

/-- Postcondition of live `lk_tc_accel_dispatch` under Mode-V `JitWpBackend` composition:
1. Either `r = 0#64` (fast-path, reject, OOM, miss, or `last_err ≠ 0` fail-closed), OR `r ≠ 0#64`
   realizes a ground reduct `e'` agreeing **bit-for-bit with `evalFuelFree`** and satisfying
   exact `Env.Spec.LkWhnfRel env e e'` & `LkDefEqRel env e e'`,
2. `hooks->in_accel_hook = 0#32` is restored whenever `hooks ≠ 0#64 ∧ inHook = 0#32`,
3. Balanced `C0MultiHeap` teardown of `wctx` with `SameRegionsGeom`, preserving all pre-existing
   caller allocations in `live` into `liveF` and preserving any newly allocated callback heap
   footprint `Rnew` (e.g. `lk_cpp0_mk_res_ok_pair_expr` result nodes) into the postcondition. -/
@[expose] def LkModeVDispatchPost (ns : LkAccelNames) (env : LkEnv) (P : LkPersistMap)
    (regs : List RegionEntry) (live : AllocMap)
    (rt hooks cb cbCtx : BitVec 64) (inHook wpMode : BitVec 32) (e : LkExpr) : Post [i64] :=
  fun (r, ()) m' =>
    (r = 0#64 ∨
     ∃ (H_out : LkHeapMap) (prog : Nat) (mod0 : FlatMod0) (inBs : List UInt8)
       (scrLen fuel : Nat) (h : LkExpr) (hSafe : CallSafe prog (encodeBytesU8 inBs) scrLen),
       e = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h ∧
       decodeMod0 prog = some mod0 ∧
       let hPow := (callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hSafe
       let res := evalFuelFree prog (encodeBytesU8 inBs) scrLen hPow
       let e' := lkMkResOkPairExpr ns res.1 res.2
       e'.Realizes H_out P r ∧
       LkWhnfRel env e e' ∧
       LkDefEqRel env e e') ∧
    (hooks ≠ 0#64 → inHook = 0#32 →
      ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
        (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
    (∃ (regsF : List RegionEntry) (liveF : AllocMap) (Rnew Fm : Mem 64 → Prop),
      SameRegionsGeom regs regsF ∧
      (∀ p c, live p = some c → liveF p = some c) ∧
      (MultiHeapInv rt regsF liveF ⋆ Rnew ⋆ Fm) m')

/-- Active hooks + persistent `LkExpr` + optional `env->version` layout inside `Rbase`. -/
@[expose] def LkModeVHooksLayout (envP hooks ePtr cb cbCtx : BitVec 64)
    (inHook wpMode : BitVec 32) (hits misses rej : BitVec 64)
    (e : LkExpr) (eHdr : LeanObjHdr) (Rbase : Mem 64 → Prop) : Prop :=
  hooks = 0#64 ∨
  ∃ (Rhk : Mem 64 → Prop),
    Rbase = (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ Rhk) ∧
    (envP ≠ 0#64 → ∃ (envVer : BitVec 64) (Renv : Mem 64 → Prop),
      Rhk = (cell64 (envP + 40#64) envVer ⋆ Renv)) ∧
    (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      ∀ mR, Rhk mR →
        (∃ Re, (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) mR) ∧
        (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data mR) ∧
        (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
          ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
            e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
            (cell64 (ePtr + 16#64) argPtr ⋆ Ra) mR ∧
            lkExprObjDataAt argPtr aHdr a.data mR))

/-- Mode-V host-shim callback contract composing:
- Stage 1: verified read-only C0 `lk_hook_prepare_wp_ro` (`DispatchWpCert`: `roVerifyEnvPinnedPure`
  incl. `LK_PIN_KIND_QUOT` + `RoExprClosedStd3` binder-depth/`Level.mvar` DFS),
- Stage 2: factored empty-`lctx` `lk_tc_check` proof-type gate (`emptyLctxCheck`),
- Stage 3: Mode-V zero-SFI `JitWpBackend` compilation & execution (`B.compileMod`, `img.Returns`),
while preserving the live `LkTypeChecker`, `LkWhnfCtx`, `AccelHooks`, and `C0MultiHeap` framing. -/
@[expose] def LkModeVHostShimCb (Ψ : CodeSpecEnv) (ns : LkAccelNames)
    (pe : RoProofEnv) (pins : List RoPinSpec) (rslOpt evalOpt : Option RoNameVal)
    (emptyLctxCheck : LkExpr → LkExpr → Prop) (B : JitWpBackend)
    (H_in : LkHeapMap) (P : LkPersistMap) (live : AllocMap)
    (tc st rt envP fuel0 hooks ePtr cb cbCtx : BitVec 64)
    (wpMode : BitVec 32) (hits misses rej : BitVec 64)
    (diagErr diagPad : BitVec 32) (diagE1 diagE2 diagNm : BitVec 64) (e : LkExpr) : Prop :=
  cb ≠ 0#64 →
  ∀ (wctx : BitVec 64) (cap : Nat) (regs1 : List RegionEntry)
    (ver0 : BitVec 64) (Rhk : Mem 64 → Prop) (m1 : Mem 64) (Qcb : Post [i64]),
    lkExprIsGround e = true →
    wctx ≠ 0#64 → live wctx = none → 96 ≤ cap →
    (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
      cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      MultiHeapInv rt regs1 (live.insert wctx cap) ⋆
      lkWhnfCtxMem wctx envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32 1#32 1#32
        envP ver0 ⋆ region (wctx + 96#64) (cap - 96) ⋆ Rhk) m1 →
    (∀ rawR m2,
      (∃ (fuel1 : BitVec 64) (werr : BitVec 32) (regs2 : List RegionEntry)
        (live2 : AllocMap) (Rnew : Mem 64 → Prop),
        SameRegionsGeom regs1 regs2 ∧
        live2 wctx = some cap ∧
        (∀ p c, live p = some c → live2 p = some c) ∧
        (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
          cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (tc + 64#64) fuel0 ⋆
          lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
          cell64 (tc + 104#64) hooks ⋆
          MultiHeapInv rt regs2 live2 ⋆
          lkWhnfCtxMem wctx envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel1 werr 0#32 1#32 1#32
            envP ver0 ⋆ region (wctx + 96#64) (cap - 96) ⋆ Rhk ⋆ Rnew) m2 ∧
        (rawR = 0#64 ∨
         (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
          ∃ (prog : Nat) (mod0 : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
            (h : LkExpr) (ex : RoExprVal) (tr : RoWpTrigVal)
            (img : CodeImage) (obs : NativeObs) (H_out : LkHeapMap) (rHdr : LeanObjHdr),
            roVerifyEnvPinnedPure pe.base pins = true ∧
            roRecognizeWpTriggerPure ex rslOpt evalOpt = some tr ∧
            RoExprClosedStd3 pe tr.proofExpr ∧
            tr.kind = 0#32 ∧ tr.progNat = prog ∧ tr.inBufNat = encodeBytesU8 inBs ∧
            tr.scrLen = scrLen ∧ tr.fuel = fuel ∧
            e = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h ∧
            emptyLctxCheck h (lkMkCallSafeWithinType ns prog (encodeBytesU8 inBs) scrLen fuel) ∧
            decodeMod0 prog = some mod0 ∧
            B.compileMod mod0 = .ok img ∧
            img.Returns B.sem jitWpEntrySym
              (jitWpAbi inBs.length mod0.outLen scrLen mod0.maxDepth) #[inBs] obs ∧
            LkHeapMono H_in H_out ∧
            let res := decodeJitWpOk inBs.length mod0.outLen obs
            (lkMkResOkPairExpr ns res.1 res.2).Realizes H_out P rawR ∧
            lkExprObjDataAt rawR rHdr (lkMkResOkPairExpr ns res.1 res.2).data m2 ∧
            (werr ≠ 0#32 →
              ∀ (regs3 : List RegionEntry) (mD : Mem 64),
                SameRegionsGeom regs2 regs3 →
                (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
                  cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
                  cell64 (tc + 64#64) fuel1 ⋆
                  lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
                  cell64 (tc + 104#64) hooks ⋆
                  MultiHeapInv rt regs3 (live2.erase wctx) ⋆ Rhk ⋆ Rnew) mD →
                lkDecCoreSpec (rt, rawR, ()) mD
                  (fun _ mE =>
                    ∃ (regs4 : List RegionEntry) (live4 : AllocMap)
                      (Rnew4 Fdec : Mem 64 → Prop),
                      SameRegionsGeom regs3 regs4 ∧
                      (∀ p c, live p = some c → live4 p = some c) ∧
                      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
                        lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
                        MultiHeapInv rt regs4 live4 ⋆ Rnew4 ⋆ Fdec) mE)
                  (fun _ _ _ _ => False))))) →
      Qcb (rawR, ()) m2) →
    Ψ cb [i64, i64, i64, i64] [i64] (rt, wctx, ePtr, cbCtx, ()) m1 Qcb (fun _ _ _ _ => False)

end

public theorem sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

public theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) :
    SameRegionsGeom r1 r3 := by
  refine ⟨h23.1.trans h12.1, fun i hi1 hi3 => ?_⟩
  have hi2 : i < r2.length := h12.1.symm ▸ hi1
  have ha := h12.2 i hi1 hi2
  have hb := h23.2 i hi2 hi3
  exact ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩

public theorem allocMap_erase_insert_none {live : AllocMap} {p : BitVec 64} {cap : Nat}
    (hnone : live p = none) : (live.insert p cap).erase p = live := by
  funext q
  simp only [AllocMap.erase, AllocMap.insert]
  by_cases hqp : q = p
  · subst hqp; simp [hnone]
  · simp [hqp]

public theorem allocMap_mono_erase {live live2 : AllocMap} {wctx : BitVec 64}
    (hnone : live wctx = none)
    (hmono : ∀ p c, live p = some c → live2 p = some c) :
    ∀ p c, live p = some c → (live2.erase wctx) p = some c := by
  intro p c hp
  have hne : p ≠ wctx := fun heq => by rw [heq, hnone] at hp; cases hp
  simp [AllocMap.erase, hne, hmono p c hp]

private theorem sep_lift_ex_frame {P1 P2 Q1 : Mem 64 → Prop} {mFull : Mem 64}
    (hm : (P1 ⋆ P2) mFull) (h : ∀ m1, P1 m1 → ∃ F, (Q1 ⋆ F) m1) :
    ∃ F', (Q1 ⋆ F') mFull := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨F, hF⟩ := h m1 hm1
  exact ⟨F ⋆ P2, by have := sep_iff.mpr ⟨m1, m2, hu, hd, hF, hm2⟩; fperm this⟩

private theorem lk_tc_accel_modeV_setErr_zero {ns : LkAccelNames} {env : LkEnv}
    {P : LkPersistMap} {regs regsF : List RegionEntry} {live liveF : AllocMap}
    {tc rt hooks cb cbCtx : BitVec 64} {wpMode : BitVec 32} {e : LkExpr}
    {diagErr diagPad ec : BitVec 32} {diagE1 diagE2 diagNm h' mi' rj' : BitVec 64}
    {Rnew F0 : Mem 64 → Prop} {mS : Mem 64}
    (hgeom : SameRegionsGeom regs regsF)
    (hmono : ∀ p c, live p = some c → liveF p = some c)
    (hmS : (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆
      lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
      MultiHeapInv rt regsF liveF ⋆ Rnew ⋆ F0) mS) :
    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) mS
      (fun () mEnd =>
        LkModeVDispatchPost ns env P regs live rt hooks cb cbCtx 0#32 wpMode e (0#64, ()) mEnd)
      (fun _ _ _ _ => False) := by
  refine ⟨diagErr, diagPad, diagE1, diagE2, diagNm,
    lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆
      MultiHeapInv rt regsF liveF ⋆ Rnew ⋆ F0,
    by fperm hmS, ?_⟩
  by_cases hde : diagErr ≠ 0#32
  · rw [ite_eq_left hde]
    exact ⟨Or.inl rfl,
      fun _ _ => ⟨h', mi', rj',
        lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
          MultiHeapInv rt regsF liveF ⋆ Rnew ⋆ F0, by fperm hmS⟩,
      ⟨regsF, liveF, Rnew, lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆
        lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆ F0,
        hgeom, hmono, by fperm hmS⟩⟩
  · rw [ite_eq_right hde]
    intro m1 hm1
    simp only [show ¬ ((0#64 : BitVec 64) ≠ 0#64) by decide, ↓reduceIte]
    exact ⟨Or.inl rfl,
      fun _ _ => ⟨h', mi', rj',
        lkKernelDiagMem (tc + 72#64) ec diagPad diagE1 diagE2 diagNm ⋆
          MultiHeapInv rt regsF liveF ⋆ Rnew ⋆ F0, by fperm hm1⟩,
      ⟨regsF, liveF, Rnew, lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆
        lkKernelDiagMem (tc + 72#64) ec diagPad diagE1 diagE2 diagNm ⋆ F0,
        hgeom, hmono, by fperm hm1⟩⟩

private theorem lk_tc_accel_modeV_post_alloc (Ψ : CodeSpecEnv)
    {ns : LkAccelNames} {env : LkEnv}
    {pe : RoProofEnv} {pins : List RoPinSpec} {rslOpt evalOpt : Option RoNameVal}
    {emptyLctxCheck : LkExpr → LkExpr → Prop}
    (hPrepBridge : LkRoPrepareBridge ns env pe pins rslOpt evalOpt)
    (hEmptyCheck : LkEmptyLctxCheckContract ns env emptyLctxCheck)
    (B : JitWpBackend)
    {H_in : LkHeapMap} {P : LkPersistMap}
    {regs regs1 : List RegionEntry} {live : AllocMap}
    {tc st rt envP fuel0 hooks ePtr cb cbCtx raw ver0 : BitVec 64}
    {wpMode : BitVec 32} {hits misses rej : BitVec 64}
    {diagErr diagPad : BitVec 32} {diagE1 diagE2 diagNm : BitVec 64}
    {cap : Nat} {e : LkExpr} {eHdr : LeanObjHdr} {Rhk : Mem 64 → Prop} {m2 : Mem 64}
    (hh0 : hooks ≠ 0#64) (hcbNe : cb ≠ 0#64) (hwpNe : wpMode ≠ 0#32)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (ht5 : eHdr.tag = 5#8) (hdg : lkDataIsGround e.data = true)
    (hbv : e.BVarRangeBounded) (heg : lkExprIsGround e = true)
    (hgeom1 : SameRegionsGeom regs regs1)
    (hrawNe : raw ≠ 0#64) (h96le : 96 ≤ cap) (hfitCap : raw.toNat + cap < 2 ^ 64)
    (hliveNone : live raw = none)
    (hAct : ∀ mR, Rhk mR →
      (∃ Re, (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) mR) ∧
      (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data mR) ∧
      (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
        ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
          e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
          (cell64 (ePtr + 16#64) argPtr ⋆ Ra) mR ∧
          lkExprObjDataAt argPtr aHdr a.data mR))
    (hmodeVCb : LkModeVHostShimCb Ψ ns pe pins rslOpt evalOpt emptyLctxCheck B H_in P live
      tc st rt envP fuel0 hooks ePtr cb cbCtx wpMode hits misses rej
      diagErr diagPad diagE1 diagE2 diagNm e)
    (hm2 : (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆
      MultiHeapInv rt regs1 (live.insert raw cap) ⋆
      lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32 1#32 1#32
        envP ver0 ⋆ region (raw + 96#64) (cap - 96) ⋆ Rhk) m2) :
    let postQ := LkModeVDispatchPost ns env P regs live rt hooks cb cbCtx 0#32 wpMode e
    lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, ePtr, 1#32, ()) m2
      (fun (r, ()) m3 =>
        ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
          (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
          (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
          (cell64 (tc + 64#64) fuelOld ⋆
            lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr
              uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
          ∀ m4,
            (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
            c0MheapFreeSpec (rt, raw, ()) m4
              (fun () m5 =>
                if werr ≠ 0#32 then
                  let ec := lkWhnfErrToTcErr werr
                  if r ≠ 0#64 then
                    lkDecCoreSpec (rt, r, ()) m5
                      (fun _ m6 =>
                        lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                          (fun () m7 => postQ (0#64, ()) m7) (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False)
                  else
                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                      (fun () m6 => postQ (0#64, ()) m6) (fun _ _ _ _ => False)
                else
                  postQ (r, ()) m5)
              (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen]
  rw [ite_eq_right (by decide)]
  dsimp only [lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right hh0]
  have hregSplit : region raw cap = (region raw 96 ⋆ region (raw + 96#64) (cap - 96)) :=
    (region_merge_eq (a := raw) (n1 := 96) (n2 := cap - 96) (n := cap)
      (by omega) (by omega)).symm
  let Rcall : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
    cell64 (tc + 64#64) fuel0 ⋆
    lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
    cell64 (tc + 104#64) hooks ⋆
    MultiHeapInv rt regs1 (live.insert raw cap) ⋆
    lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32 1#32 1#32
      envP ver0 ⋆ region (raw + 96#64) (cap - 96) ⋆ Rhk
  refine ⟨cb, cbCtx, 0#32, wpMode, hits, misses, rej, Rcall,
    by dsimp only [Rcall]; fperm hm2, ?_⟩
  rw [ite_eq_right (by simp [hcbNe, hwpNe]), ite_eq_right (by simp [heNe, heNs])]
  let Prest2 : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
    cell64 (tc + 64#64) fuel0 ⋆
    lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
    cell64 (tc + 104#64) hooks ⋆
    lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆
    MultiHeapInv rt regs1 (live.insert raw cap) ⋆
    lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32 1#32 1#32
      envP ver0 ⋆ region (raw + 96#64) (cap - 96)
  obtain ⟨mR, mRest2, hu2, hd2, hR2, hRest2⟩ := sep_iff.mp
    (show (Rhk ⋆ Prest2) m2 by dsimp only [Prest2]; fperm hm2)
  obtain ⟨⟨Re', hRe'⟩, hDataR, hArgR⟩ := hAct mR hR2
  obtain ⟨Fd', hFd'⟩ := hDataR ht5
  obtain ⟨f, a, argPtr, aHdr, Ra', heApp, haNe, haNs, hRa', ⟨Fa', hFa'⟩⟩ := hArgR ht5 hdg
  have hag : lkExprIsGround a = true := by
    rw [heApp] at heg; exact ((lkExprIsGround_app_iff f a).mp heg).2
  have habv : a.BVarRangeBounded := by rw [heApp] at hbv; exact hbv.2
  have hadg : lkDataIsGround a.data = true := (lkExpr_data_isGround_iff a habv).mpr hag
  have hHdr2 : (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ (Re' ⋆ Prest2)) m2 := by
    have := sep_iff.mpr ⟨mR, mRest2, hu2, hd2, hRe', hRest2⟩; fperm this
  have hData2 : lkExprObjDataAt ePtr eHdr e.data m2 :=
    ⟨Fd' ⋆ Prest2, by have := sep_iff.mpr ⟨mR, mRest2, hu2, hd2, hFd', hRest2⟩; fperm this⟩
  have hArg2 : (cell64 (ePtr + 16#64) argPtr ⋆ (Ra' ⋆ Prest2)) m2 := by
    have := sep_iff.mpr ⟨mR, mRest2, hu2, hd2, hRa', hRest2⟩; fperm this
  have hArgD2 : lkExprObjDataAt argPtr aHdr a.data m2 :=
    ⟨Fa' ⋆ Prest2, by have := sep_iff.mpr ⟨mR, mRest2, hu2, hd2, hFa', hRest2⟩; fperm this⟩
  refine ⟨eHdr, _, hHdr2, ?_⟩
  rw [ite_eq_right (by simp [ht5])]
  refine ⟨e.data, hData2, ?_⟩
  rw [ite_eq_right (by simp [hdg])]
  refine ⟨argPtr, _, hArg2, ?_⟩
  rw [ite_eq_right (by simp [haNe, haNs])]
  refine ⟨aHdr, a.data, hArgD2, ?_⟩
  rw [ite_eq_right (by simp [hadg])]
  intro m2a hm2a
  refine hmodeVCb hcbNe raw cap regs1 ver0 Rhk m2a _ heg hrawNe hliveNone h96le
    (by dsimp only [Rcall] at hm2a; fperm hm2a) ?_
  let Rcore : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
    lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
    cell64 (tc + 104#64) hooks ⋆ Rhk
  intro rawR m2b ⟨fuel1, werr, regs2, live2, Rnew, hgeom2, hlive2W, hlive2Mono, hm2b, hres⟩
  have hgeom12 : SameRegionsGeom regs regs2 := sameRegionsGeom_trans hgeom1 hgeom2
  have hmonoErase : ∀ p c, live p = some c → (live2.erase raw) p = some c :=
    allocMap_mono_erase hliveNone hlive2Mono
  refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej,
    cell64 (tc + 64#64) fuel0 ⋆ Rcore ⋆ MultiHeapInv rt regs2 live2 ⋆
    lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel1 werr 0#32 1#32 1#32
      envP ver0 ⋆ region (raw + 96#64) (cap - 96) ⋆ Rnew, by dsimp only [Rcore]; fperm hm2b, ?_⟩
  rcases hres with rfl |
      ⟨hrNe, hrNs, prog, mod0, inBs, scrLen, fuel, h, ex, tr, img, obs, H_out, rHdr,
       hPinRo, hRecRo, hClRo, hK0, hPr, hIn, hSc, hFu, heEq, hChk,
       hdec, hcomp, hret, _, hrealR, hobjR, hdecErr⟩
  · simp only [↓reduceIte]
    rw [ite_eq_right hrawNe]
    refine ⟨werr, _, by unfold lkWhnfCtxMem at hm2b; framecalc using hm2b, ?_⟩
    by_cases hw0 : werr = 0#32
    · rw [ite_eq_left hw0]; subst hw0
      intro m3 hm3
      refine ⟨fuel0, fuel1, 0#32, envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, envP, ver0, 0#32, 1#32,
        1#32, lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits (misses + 1#64) rej ⋆ Rcore ⋆
          MultiHeapInv rt regs2 live2 ⋆ region (raw + 96#64) (cap - 96) ⋆ Rnew,
        by fperm hm3, fun m4 hm4 => ?_⟩
      refine ⟨regs2, live2, cell64 (tc + 64#64) fuel1 ⋆
        lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits (misses + 1#64) rej ⋆ Rcore ⋆ Rnew, ?_⟩
      rw [ite_eq_right hrawNe]
      refine ⟨cap, hlive2W, by rw [hregSplit]; fperm hm4,
        fun regs3 m5 hgeom3 hm5 => ?_⟩
      dsimp only
      rw [ite_eq_right (by intro h; exact h rfl)]
      exact ⟨Or.inl rfl,
        fun _ _ => ⟨hits, misses + 1#64, rej,
          MultiHeapInv rt regs3 (live2.erase raw) ⋆ cell64 (tc + 64#64) fuel1 ⋆ Rcore ⋆ Rnew,
          by fperm hm5⟩,
        ⟨regs3, live2.erase raw, Rnew, cell64 (tc + 64#64) fuel1 ⋆
          lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits (misses + 1#64) rej ⋆ Rcore,
          sameRegionsGeom_trans hgeom12 hgeom3, hmonoErase, by fperm hm5⟩⟩
    · rw [ite_eq_right hw0]
      intro m3 hm3
      refine ⟨fuel0, fuel1, werr, envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, envP, ver0, 0#32, 1#32,
        1#32, lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rcore ⋆
          MultiHeapInv rt regs2 live2 ⋆ region (raw + 96#64) (cap - 96) ⋆ Rnew,
        by fperm hm3, fun m4 hm4 => ?_⟩
      refine ⟨regs2, live2, cell64 (tc + 64#64) fuel1 ⋆
        lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rcore ⋆ Rnew, ?_⟩
      rw [ite_eq_right hrawNe]
      refine ⟨cap, hlive2W, by rw [hregSplit]; fperm hm4,
        fun regs3 m5 hgeom3 hm5 => ?_⟩
      dsimp only
      rw [ite_eq_left hw0, ite_eq_right (by intro h; exact h rfl)]
      exact lk_tc_accel_modeV_setErr_zero (Rnew := Rnew)
        (F0 := cell64 (tc + 64#64) fuel1 ⋆ cell64 tc st ⋆ cell64 st rt ⋆
          cell64 (st + 16#64) envP ⋆ cell64 (tc + 104#64) hooks ⋆ Rhk)
        (sameRegionsGeom_trans hgeom12 hgeom3) hmonoErase
        (by dsimp only [Rcore] at hm5; fperm hm5)
  · rw [ite_eq_right hrNe, ite_eq_right (by simp [hrNs])]
    let res := decodeJitWpOk inBs.length mod0.outLen obs
    refine ⟨rHdr, (lkMkResOkPairExpr ns res.1 res.2).data, hobjR, ?_⟩
    rw [ite_eq_right (by simp [lkMkResOkPairExpr_data_isGround])]
    have hPin : LkEnvPinnedForLqb0 ns env := hPrepBridge.env_pinned_of_ro hPinRo
    have hStd3 : LkKernelStd3Sound ns env emptyLctxCheck := hEmptyCheck.kernel_std3_sound hPin
    have _hCl : LkExprClosedStd3 env h :=
      hPrepBridge.closedStd3_of_ro ex tr e h prog inBs scrLen fuel
        hRecRo hClRo hK0 hPr hIn hSc hFu heEq
    have hSafe : CallSafe prog (encodeBytesU8 inBs) scrLen :=
      callSafeWithin_to_callSafe (hStd3.sound_within prog (encodeBytesU8 inBs) scrLen fuel h hChk)
    have hPow := (callSafe_iff_exists_pow2_ok prog (encodeBytesU8 inBs) scrLen).mp hSafe
    have hEqFF : res = evalFuelFree prog (encodeBytesU8 inBs) scrLen hPow :=
      B.returns_eq_evalFuelFree hdec hcomp hSafe hret
    have ⟨hwhnf, hdef, _, _⟩ :=
      lkWp_jitBackend_returns_whnfRel hPin hStd3 B hdec hcomp hChk hret
    intro m3 hm3
    refine ⟨fuel0, fuel1, werr, envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, envP, ver0, 0#32, 1#32,
      1#32, lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆ Rcore ⋆
        MultiHeapInv rt regs2 live2 ⋆ region (raw + 96#64) (cap - 96) ⋆ Rnew,
      by fperm hm3, fun m4 hm4 => ?_⟩
    refine ⟨regs2, live2, cell64 (tc + 64#64) fuel1 ⋆
      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆ Rcore ⋆ Rnew, ?_⟩
    rw [ite_eq_right hrawNe]
    refine ⟨cap, hlive2W, by rw [hregSplit]; fperm hm4,
      fun regs3 m5 hgeom3 hm5 => ?_⟩
    dsimp only
    by_cases hw0 : werr = 0#32
    · subst hw0
      rw [ite_eq_right (by intro h; exact h rfl)]
      refine ⟨Or.inr ⟨H_out, prog, mod0, inBs, scrLen, fuel, h, hSafe, heEq, hdec, ?_, ?_, ?_⟩,
        fun _ _ => ⟨hits + 1#64, misses, rej,
          MultiHeapInv rt regs3 (live2.erase raw) ⋆ cell64 (tc + 64#64) fuel1 ⋆ Rcore ⋆ Rnew,
          by fperm hm5⟩,
        ⟨regs3, live2.erase raw, Rnew, cell64 (tc + 64#64) fuel1 ⋆
          lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆ Rcore,
          sameRegionsGeom_trans hgeom12 hgeom3, hmonoErase, by fperm hm5⟩⟩
      · rw [← hEqFF]; exact hrealR
      · rw [← hEqFF, heEq]; exact hwhnf
      · rw [← hEqFF, heEq]; exact hdef
    · rw [ite_eq_left hw0, ite_eq_left hrNe]
      have hgeomF : SameRegionsGeom regs regs3 := sameRegionsGeom_trans hgeom12 hgeom3
      refine lkDecCoreSpec_mono
        (hdecErr hw0 regs3 m5 hgeom3 (by dsimp only [Rcore] at hm5; fperm hm5))
        fun _ m6 ⟨regs4, live4, Rnew4, Fdec, hgeom4, hmono4, hm6⟩ =>
          lk_tc_accel_modeV_setErr_zero (sameRegionsGeom_trans hgeomF hgeom4) hmono4 hm6

public section

/-- **End-to-End Arch-Parametric Mode-V Theorem on Compiled LIVE `lk_tc_accel_dispatch.body`**
(`<= std3`, `XPost := False`, arbitrary `lctx : LkLocalCtx` including contradictory
`lctx = [(x, False)]`): composes `lk_tc_accel_dispatch_wpRoInd`, `lk_cpp0_try_reduce_accel_gated`,
`DispatchWpCert.lk_hook_prepare_wp_ro_sound` (`LkRoPrepareBridge`), factored empty-`lctx`
`lk_tc_check` (`LkEmptyLctxCheckContract`), and ANY zero-SFI `B : JitWpBackend`
(`B.returns_eq_evalFuelFree`)! -/
theorem lk_tc_accel_dispatch_sound_with_jitWpBackend (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    {ns : LkAccelNames} {env : LkEnv} (_lctx : LkLocalCtx)
    {pe : RoProofEnv} {pins : List RoPinSpec} {rslOpt evalOpt : Option RoNameVal}
    {emptyLctxCheck : LkExpr → LkExpr → Prop}
    (hPrepBridge : LkRoPrepareBridge ns env pe pins rslOpt evalOpt)
    (hEmptyCheck : LkEmptyLctxCheckContract ns env emptyLctxCheck)
    (B : JitWpBackend)
    {H_in : LkHeapMap} {P : LkPersistMap}
    {regs : List RegionEntry} {live : AllocMap}
    {tc st rt envP fuel0 hooks ePtr cb cbCtx : BitVec 64}
    {inHook wpMode : BitVec 32} {hits misses rej : BitVec 64}
    {diagErr diagPad : BitVec 32} {diagE1 diagE2 diagNm : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rbase : Mem 64 → Prop} {m : Mem 64}
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hbv : e.BVarRangeBounded)
    (hmTc :
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
       cell64 (tc + 104#64) hooks ⋆
       MultiHeapInv rt regs live ⋆ Rbase) m)
    (hhooks :
      LkModeVHooksLayout envP hooks ePtr cb cbCtx inHook wpMode hits misses rej e eHdr Rbase)
    (hmodeVCb : LkModeVHostShimCb Ψ ns pe pins rslOpt evalOpt emptyLctxCheck B H_in P live
      tc st rt envP fuel0 hooks ePtr cb cbCtx wpMode hits misses rej
      diagErr diagPad diagE1 diagE2 diagNm e) :
    Func.wpRoInd ro Γ Ψ lk_tc_accel_dispatch.body (tc, ePtr, ()) m
      (LkModeVDispatchPost ns env P regs live rt hooks cb cbCtx inHook wpMode e)
      (fun _ _ _ _ => False) := by
  apply lk_tc_accel_dispatch_wpRoInd ro Γ Ψ hScal hTag hGnd hMalloc hFree hSetErr hDec hTryGated
  refine ⟨hooks, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
    cell64 (tc + 64#64) fuel0 ⋆
    lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
    MultiHeapInv rt regs live ⋆ Rbase, by fperm hmTc, ?_⟩
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0]
    exact ⟨Or.inl rfl, fun h => absurd hh0 h,
      ⟨regs, live, emp, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
        cell64 (tc + 104#64) hooks ⋆ Rbase, sameRegionsGeom_refl regs, fun _ _ h => h,
        by rw [sep_emp]; fperm hmTc⟩⟩
  · rw [ite_eq_right hh0]
    rcases hhooks with rfl | ⟨Rhk, hRbaseEq, hEnvVer, hActive⟩
    · exact absurd rfl hh0
    · subst hRbaseEq
      let RtcCore : Mem 64 → Prop :=
        cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
        cell64 (tc + 104#64) hooks ⋆ MultiHeapInv rt regs live ⋆ Rhk
      refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, RtcCore,
        by dsimp only [RtcCore]; fperm hmTc, ?_⟩
      by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
      · rw [ite_eq_left hdis]
        exact ⟨Or.inl rfl,
          fun _ hin0 => ⟨hits, misses, rej, RtcCore,
            by subst hin0; dsimp only [RtcCore]; fperm hmTc⟩,
          ⟨regs, live, emp, cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
            cell64 (tc + 64#64) fuel0 ⋆
            lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
            cell64 (tc + 104#64) hooks ⋆
            lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ Rhk,
            sameRegionsGeom_refl regs, fun _ _ h => h, by rw [sep_emp]; fperm hmTc⟩⟩
      · rw [ite_eq_right hdis]
        have hcbNe : cb ≠ 0#64 := fun h => hdis (Or.inl h)
        have hwpNe : wpMode ≠ 0#32 := fun h => hdis (Or.inr (Or.inl h))
        have hin0 : inHook = 0#32 := Classical.byContradiction fun h => hdis (Or.inr (Or.inr h))
        subst hin0
        have hAct := hActive hcbNe hwpNe rfl
        have hmRhkSep : (Rhk ⋆ (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
            cell64 (tc + 64#64) fuel0 ⋆
            lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
            cell64 (tc + 104#64) hooks ⋆ MultiHeapInv rt regs live ⋆
            lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej)) m := by fperm hmTc
        obtain ⟨Re, hmHdr⟩ := sep_lift_ex_frame hmRhkSep (fun mR hR => (hAct mR hR).1)
        rw [ite_eq_right (by simp [heNe, heNs])]
        refine ⟨eHdr, Re, hmHdr, ?_⟩
        by_cases htag : eHdr.tag ≠ 5#8
        · rw [ite_eq_left htag]
          intro m' hm'
          exact ⟨Or.inl rfl, fun _ _ => ⟨hits, misses, rej + 1#64, RtcCore, hm'⟩,
            ⟨regs, live, emp, lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses (rej + 1#64) ⋆
              cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
              cell64 (tc + 64#64) fuel0 ⋆
              lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
              cell64 (tc + 104#64) hooks ⋆ Rhk, sameRegionsGeom_refl regs, fun _ _ h => h,
              by dsimp only [RtcCore] at hm'; rw [sep_emp]; fperm hm'⟩⟩
        · rw [ite_eq_right htag]
          have ht5 : eHdr.tag = 5#8 := Classical.byContradiction fun h => htag h
          have hmData : lkExprObjDataAt ePtr eHdr e.data m := by
            obtain ⟨Fd, hFd⟩ := sep_lift_ex_frame hmRhkSep (fun mR hR => (hAct mR hR).2.1 ht5)
            exact ⟨Fd, by fperm hFd⟩
          refine ⟨e.data, hmData, ?_⟩
          by_cases hng : lkDataIsGround e.data = false
          · rw [ite_eq_left hng]
            intro m' hm'
            exact ⟨Or.inl rfl, fun _ _ => ⟨hits, misses, rej + 1#64, RtcCore, hm'⟩,
              ⟨regs, live, emp,
                lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses (rej + 1#64) ⋆
                cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
                cell64 (tc + 64#64) fuel0 ⋆
                lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
                cell64 (tc + 104#64) hooks ⋆ Rhk, sameRegionsGeom_refl regs, fun _ _ h => h,
                by dsimp only [RtcCore] at hm'; rw [sep_emp]; fperm hm'⟩⟩
          · rw [ite_eq_right hng]
            have hdg : lkDataIsGround e.data = true := bool_eq_true_of_ne_false hng
            have heg : lkExprIsGround e = true := (lkExpr_data_isGround_iff e hbv).mp hdg
            refine ⟨st, rt, cell64 (st + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
              lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
              cell64 (tc + 104#64) hooks ⋆ MultiHeapInv rt regs live ⋆
              lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rhk,
              by fperm hmTc, ?_⟩
            refine ⟨regs, live,
              cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
              cell64 (tc + 64#64) fuel0 ⋆
              lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
              cell64 (tc + 104#64) hooks ⋆
              lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rhk,
              by fperm hmTc, ?_⟩
            intro raw m1 hmal
            dsimp only
            rcases hmal with ⟨rfl, _, hm1⟩ |
                ⟨regs1, cap, hgeom1, hrawNe, _, h96le, _, _, _, hfitCap, hliveNone, hm1⟩
            · simp only [↓reduceIte]
              exact lk_tc_accel_modeV_setErr_zero (Rnew := emp)
                (F0 := cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
                  cell64 (tc + 64#64) fuel0 ⋆ cell64 (tc + 104#64) hooks ⋆ Rhk)
                (sameRegionsGeom_refl regs) (fun _ _ h => h)
                (by rw [sep_emp]; fperm hm1)
            · rw [ite_eq_right hrawNe]
              have h96 : 96 ≤ cap := by
                have h96eq : (96#64 : BitVec 64).toNat = 96 := rfl; omega
              have hregSplit : region raw cap =
                  (region raw 96 ⋆ region (raw + 96#64) (cap - 96)) :=
                (region_merge_eq (a := raw) (n1 := 96) (n2 := cap - 96) (n := cap)
                  (by omega) (by omega)).symm
              rw [hregSplit] at hm1
              by_cases henv0 : envP = 0#64
              · subst henv0
                refine ⟨0#64, fuel0,
                  cell64 st rt ⋆ lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
                  cell64 (tc + 104#64) hooks ⋆
                  lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆
                  MultiHeapInv rt regs1 (live.insert raw cap) ⋆
                  region (raw + 96#64) (cap - 96) ⋆ Rhk, ?_⟩
                simp only [↓reduceIte]
                exact ⟨by fperm hm1, fun m2 hm2 =>
                  lk_tc_accel_modeV_post_alloc Ψ hPrepBridge hEmptyCheck B hh0 hcbNe hwpNe
                    heNe heNs ht5 hdg hbv heg hgeom1 hrawNe h96 hfitCap hliveNone
                    hAct hmodeVCb (by fperm hm2)⟩
              · obtain ⟨envVer, Renv, hRhkEq⟩ := hEnvVer henv0
                refine ⟨envP, fuel0,
                  cell64 st rt ⋆ lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
                  cell64 (tc + 104#64) hooks ⋆
                  lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆
                  MultiHeapInv rt regs1 (live.insert raw cap) ⋆
                  region (raw + 96#64) (cap - 96) ⋆ Renv, ?_⟩
                rw [ite_eq_right henv0]
                refine ⟨envVer, by rw [hRhkEq] at hm1; fperm hm1, fun m2 hm2 =>
                  lk_tc_accel_modeV_post_alloc Ψ hPrepBridge hEmptyCheck B hh0 hcbNe hwpNe
                    heNe heNs ht5 hdg hbv heg hgeom1 hrawNe h96 hfitCap hliveNone
                    hAct hmodeVCb (by rw [hRhkEq]; fperm hm2)⟩

/-- Closed-environment corollary of `lk_tc_accel_dispatch_sound_with_jitWpBackend` inside the
certified `336`-function `lkTcStateLiveCertEnv Ψ` (ZERO callee `Γ.Has` hypotheses!). -/
theorem lk_tc_accel_dispatch_sound_closed (ro : RoState) (Ψ : CodeSpecEnv)
    {ns : LkAccelNames} {env : LkEnv} (lctx : LkLocalCtx)
    {pe : RoProofEnv} {pins : List RoPinSpec} {rslOpt evalOpt : Option RoNameVal}
    {emptyLctxCheck : LkExpr → LkExpr → Prop}
    (hPrepBridge : LkRoPrepareBridge ns env pe pins rslOpt evalOpt)
    (hEmptyCheck : LkEmptyLctxCheckContract ns env emptyLctxCheck)
    (B : JitWpBackend)
    {H_in : LkHeapMap} {P : LkPersistMap}
    {regs : List RegionEntry} {live : AllocMap}
    {tc st rt envP fuel0 hooks ePtr cb cbCtx : BitVec 64}
    {inHook wpMode : BitVec 32} {hits misses rej : BitVec 64}
    {diagErr diagPad : BitVec 32} {diagE1 diagE2 diagNm : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rbase : Mem 64 → Prop} {m : Mem 64}
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hbv : e.BVarRangeBounded)
    (hmTc :
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
       cell64 (tc + 104#64) hooks ⋆
       MultiHeapInv rt regs live ⋆ Rbase) m)
    (hhooks :
      LkModeVHooksLayout envP hooks ePtr cb cbCtx inHook wpMode hits misses rej e eHdr Rbase)
    (hmodeVCb : LkModeVHostShimCb Ψ ns pe pins rslOpt evalOpt emptyLctxCheck B H_in P live
      tc st rt envP fuel0 hooks ePtr cb cbCtx wpMode hits misses rej
      diagErr diagPad diagE1 diagE2 diagNm e) :
    Func.wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ lk_tc_accel_dispatch.body (tc, ePtr, ()) m
      (LkModeVDispatchPost ns env P regs live rt hooks cb cbCtx inHook wpMode e)
      (fun _ _ _ _ => False) := by
  have hMh := lkTcStateLiveCertEnv_has_mheap Ψ
  exact lk_tc_accel_dispatch_sound_with_jitWpBackend ro (lkTcStateLiveCertEnv Ψ) Ψ
    (liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (liveEnv_has_whnf Ψ (by
      dsimp only [lkEnvWhnfCertSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_c0_mheap_malloc (sat_append_split hMh).2)
    (has_c0_mheap_free (sat_append_split hMh).2)
    (liveEnv_has_state Ψ (by
      dsimp only [lkTcStateClosedSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (liveEnv_has_rt Ψ (by
      dsimp only [lkEnvRuntimeSpecs]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (liveEnv_has_extra Ψ (List.mem_cons_of_mem _ List.mem_cons_self))
    lctx hPrepBridge hEmptyCheck B heNe heNs hbv hmTc hhooks hmodeVCb

/-! ## 4. `LkWhnfAccelTopSpec` Bridge, Master Certificate `LkLiveAccelWpCert`, & `#assert_std3` -/

/-- **Live `lk_tc_accel_dispatch` × `JitWpBackend` → `LkWhnfAccelTopSpec` Bridge (`<= std3`,
arch-free):** for ANY zero-SFI, zero-fuel `B : JitWpBackend` (Arm64 or x86-64!) and ANY
empty-`lctx` `lk_tc_check` gate satisfying `LkEmptyLctxCheckContract`, the verified Mode-V
kernel model `lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp` satisfies
`LkWhnfAccelTopSpec` universally over ALL `(env, lctx, delta)` (including contradictory
`lctx = [(x, False)]` and δ-free `whnf_core`), matching `lk_tc_accel_dispatch_sound_closed`
bit-for-bit on `evalFuelFree`! -/
theorem lk_tc_accel_dispatch_topSpec_of_jitWpBackend (ns : LkAccelNames)
    (emptyLctxCheck : LkEnv → LkExpr → LkExpr → Prop)
    (hCheck : ∀ env, LkEmptyLctxCheckContract ns env (emptyLctxCheck env))
    (B : JitWpBackend) :
    LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp) :=
  lkVerifiedAccelKernel_satisfies_topSpec ns emptyLctxCheck
    (fun env hpin => (hCheck env).kernel_std3_sound hpin) B.toSoundInterp

/-- Master architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`)
certificate bundling compiled LIVE `lk_tc_accel_dispatch` WP verification
(`lk_tc_accel_dispatch_wpRoInd`), closed `336`-function `ModuleOkRoInd`
(`lkTcStateLiveCertMod_moduleOkRoInd`), Mode-V `JitWpBackend` composition
(`lk_tc_accel_dispatch_sound_with_jitWpBackend`), and `LkWhnfAccelTopSpec`. -/
structure LkLiveAccelWpCert : Prop where
  acyclic_check : lkTcStateLiveCertMod.checkAcyclicTrie = true
  fn_count : lkTcStateLiveCertMod.fns.length = 336
  dispatch_in_mod : lk_tc_accel_dispatch ∈ lkTcStateLiveCertMod.fns
  all_fns_wf : AllFns Fn.Wf lkTcStateLiveCertMod.fns
  module_ok_ro_ind :
    ∀ Ψ, ModuleOkRoInd (fun ro => lkTcStateLiveCertEnv (Ψ ro)) Ψ lkTcStateLiveCertMod
  dispatch_wp_ro_ind :
    ∀ ro Γ Ψ,
      Γ.Has "lk_is_scalar" lkIsScalarSpec →
      Γ.Has "lk_obj_tag" lkObjTagSpec →
      Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec →
      Γ.Has "c0_mheap_malloc" c0MheapMallocSpec →
      Γ.Has "c0_mheap_free" c0MheapFreeSpec →
      Γ.Has "lk_tc_set_err" lkTcSetErrSpec →
      Γ.Has "lk_dec" lkDecCoreSpec →
      Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ) →
      ∀ xs m Q X, lkTcAccelDispatchSpec Ψ xs m Q X →
        Func.wpRoInd ro Γ Ψ lk_tc_accel_dispatch.body xs m Q X
  dispatch_cert :
    ∀ ro Ψ xs m Q X, lkTcAccelDispatchSpec Ψ xs m Q X →
      Func.wpRoInd ro (lkTcStateLiveCertEnv Ψ) Ψ lk_tc_accel_dispatch.body xs m Q X
  dispatch_sound_jit :
    ∀ ro Γ Ψ,
      Γ.Has "lk_is_scalar" lkIsScalarSpec →
      Γ.Has "lk_obj_tag" lkObjTagSpec →
      Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec →
      Γ.Has "c0_mheap_malloc" c0MheapMallocSpec →
      Γ.Has "c0_mheap_free" c0MheapFreeSpec →
      Γ.Has "lk_tc_set_err" lkTcSetErrSpec →
      Γ.Has "lk_dec" lkDecCoreSpec →
      Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ) →
      ∀ {ns env} (_lctx : LkLocalCtx) {pe pins rslOpt evalOpt emptyLctxCheck},
        LkRoPrepareBridge ns env pe pins rslOpt evalOpt →
        LkEmptyLctxCheckContract ns env emptyLctxCheck →
        ∀ (B : JitWpBackend) {H_in P regs live tc st rt envP fuel0 hooks ePtr cb cbCtx
          inHook wpMode hits misses rej diagErr diagPad diagE1 diagE2 diagNm e eHdr Rbase m},
          ePtr ≠ 0#64 → isTaggedScalar ePtr = false → e.BVarRangeBounded →
          (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envP ⋆
           cell64 (tc + 64#64) fuel0 ⋆
           lkKernelDiagMem (tc + 72#64) diagErr diagPad diagE1 diagE2 diagNm ⋆
           cell64 (tc + 104#64) hooks ⋆
           MultiHeapInv rt regs live ⋆ Rbase) m →
          LkModeVHooksLayout envP hooks ePtr cb cbCtx inHook wpMode hits misses rej e eHdr Rbase →
          LkModeVHostShimCb Ψ ns pe pins rslOpt evalOpt emptyLctxCheck B H_in P live
            tc st rt envP fuel0 hooks ePtr cb cbCtx wpMode hits misses rej
            diagErr diagPad diagE1 diagE2 diagNm e →
          Func.wpRoInd ro Γ Ψ lk_tc_accel_dispatch.body (tc, ePtr, ()) m
            (LkModeVDispatchPost ns env P regs live rt hooks cb cbCtx inHook wpMode e)
            (fun _ _ _ _ => False)
  top_spec_jit :
    ∀ ns emptyLctxCheck,
      (∀ env, LkEmptyLctxCheckContract ns env (emptyLctxCheck env)) →
      ∀ B : JitWpBackend,
        LkWhnfAccelTopSpec (lkVerifiedAccelKernel ns emptyLctxCheck B.toSoundInterp)

theorem lkLiveAccelWpCert : LkLiveAccelWpCert where
  acyclic_check := lkTcStateLiveCertMod_checkAcyclicTrie
  fn_count := lkTcStateLiveCertMod_fn_count
  dispatch_in_mod := lk_tc_accel_dispatch_in_liveMod
  all_fns_wf := lkTcStateLiveCertMod_allFns_wf
  module_ok_ro_ind := lkTcStateLiveCertMod_moduleOkRoInd
  dispatch_wp_ro_ind := lk_tc_accel_dispatch_wpRoInd
  dispatch_cert := lk_tc_accel_dispatch_cert
  dispatch_sound_jit := @lk_tc_accel_dispatch_sound_with_jitWpBackend
  top_spec_jit := lk_tc_accel_dispatch_topSpec_of_jitWpBackend

end

private theorem lkLiveAccelWp_std3_bundle : True := by
  let _ := @lkTcAccelDispatchSpec_xfree
  let _ := @lk_tc_accel_dispatch_wpRoInd
  let _ := @lkTcStateLiveCertMod_checkAcyclicTrie
  let _ := @lkTcStateLiveCertMod_fn_count
  let _ := @lkTcStateLiveCertMod_allFns_wf
  let _ := @lkTcStateLiveCertMod_wpRoInd_ok
  let _ := @lkTcStateLiveCertMod_moduleOkRoInd
  let _ := @lk_tc_accel_dispatch_cert
  let _ := @lk_tc_accel_dispatch_sound_with_jitWpBackend
  let _ := @lk_tc_accel_dispatch_sound_closed
  let _ := @lk_tc_accel_dispatch_topSpec_of_jitWpBackend
  let _ := @lkLiveAccelWpCert
  trivial

#assert_std3 lkLiveAccelWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
