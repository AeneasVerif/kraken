/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.LinkRec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# `DefEq.lean` Cyclic `c0++1` WP Proofs — Part 3 (`is_def_eq_core`), Cyclic `ModuleRecOk`, & Cert

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`) closure of all `20` remaining `TypeChecker/DefEq.lean` functions (`36/36`
total alongside `EngineWpCore` + `EngineWpCore2`):
1. `lean__tc_is_def_eq_core` + `lk_tc_is_def_eq_core`.
2. Composable `lkTcDefEqExtStepEnv` & `lkTcDefEqExtFns_step_wp` (matching `EngineWpCore2`).
3. Closed cyclic `20`-function `LinkRec.ModuleRecOk` (`lkTcDefEqExtRecMod`), `LkTcDefEqWpCert`,
   `3` concrete finite-`Mem 64` non-vacuity witnesses (`nv_*`), and `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.LinkRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "TypeChecker.EngineWpDefEq3 leaked forbidden imports: {bad.toList}"

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepD" hsub:ident hs:ident a:ident b:ident st:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$a, $b, $st, $err, ⟨⟩⟩ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

local macro "crexit" hs:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _, hkr⟩ := $hs; sym => fsteps; ftactic => apply hkr; framecalc))

public section

/-- Cleanup tail for `lean__tc_is_def_eq_core` after `lazy_delta_reduction` (`pair` + `dr` +
`ScopedRecDepth`). -/
@[expose] def leanTcDefEqCoreClean (Γc : Env) (rt tc tN sN : BitVec 64) (Q : Post tExpB)
    (res : Tup Val tExpB) (m : Mem 64) : Prop :=
  cDec1N Γc rt 2 (cDec Γc rt tN (cDec Γc rt sN (cDec1N Γc rt 2
    (scopedRecDepthExit tc (fun m' => Q res m'))))) m

/-- Post-structural-check fallback phase (`whnf_core(false, false)` + `app`/`eta`/`struct`/`str`/
`unit_like`) of `lean__tc_is_def_eq_core`. -/
@[expose] def leanTcDefEqCoreFallbacks (Γc : Env) (rt tc tN sN : BitVec 64) (Q : Post tExpB)
    (m : Mem 64) : Prop :=
  let cl := leanTcDefEqCoreClean Γc rt tc tN sN Q
  cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, tN, 0#32, 0#32, ()) (fun tNNRaw =>
    mAdoptTcRes Γc rt tc tNNRaw (fun ec => cl (false, false, ec, ())) (fun tNN =>
      cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, sN, 0#32, 0#32, ()) (fun sNNRaw =>
        mAdoptTcRes Γc rt tc sNNRaw (fun ec => cDec Γc rt tNN (cl (false, false, ec, ())))
          (fun sNN m1 =>
            if tNN ≠ tN ∨ sNN ≠ sN then
              cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tNN, sNN, ())
                (fun res => cDec Γc rt sNN (cDec Γc rt tNN (cl res))) m1
            else cDec Γc rt sNN (cDec Γc rt tNN (
              cCall Γc "lean__tc_is_def_eq_app" t4 tExpB (rt, tc, tN, sN, ())
                (fun (ok1, a, err1, ()) m2 =>
                  if ok1 = false then cl (false, false, err1, ()) m2
                  else if a = true then cl (true, true, 0#32, ()) m2
                  else cCall Γc "lean__tc_try_eta_expansion_core" t4 tExpB (rt, tc, tN, sN, ())
                    (fun (ok2, e1, err2, ()) m3 =>
                      if ok2 = false then cl (false, false, err2, ()) m3
                      else if e1 = true then cl (true, true, 0#32, ()) m3
                      else cCall Γc "lean__tc_try_eta_expansion_core" t4 tExpB (rt, tc, sN, tN, ())
                        (fun (ok3, e2, err3, ()) m4 =>
                          if ok3 = false then cl (false, false, err3, ()) m4
                          else if e2 = true then cl (true, true, 0#32, ()) m4
                          else cCall Γc "lean__tc_try_eta_struct_core" t4 tExpB (rt, tc, tN, sN, ())
                            (fun (ok4, es1, err4, ()) m5 =>
                              if ok4 = false then cl (false, false, err4, ()) m5
                              else if es1 = true then cl (true, true, 0#32, ()) m5
                              else cCall Γc "lean__tc_try_eta_struct_core" t4 tExpB
                                (rt, tc, sN, tN, ()) (fun (ok5, es2, err5, ()) m6 =>
                                  if ok5 = false then cl (false, false, err5, ()) m6
                                  else if es2 = true then cl (true, true, 0#32, ()) m6
                                  else cCall Γc "lean__tc_try_string_lit_expansion_core" t4 tExpU
                                    (rt, tc, tN, sN, ()) (fun (ok6, sl1, err6, ()) m7 =>
                                      if ok6 = false then cl (false, false, err6, ()) m7
                                      else if sl1 ≠ 2#32 then
                                        cl (true, decide (sl1 = 1#32), 0#32, ()) m7
                                      else cCall Γc "lean__tc_try_string_lit_expansion_core" t4
                                        tExpU (rt, tc, sN, tN, ()) (fun (ok7, sl2, err7, ()) m8 =>
                                          if ok7 = false then cl (false, false, err7, ()) m8
                                          else if sl2 ≠ 2#32 then
                                            cl (true, decide (sl2 = 1#32), 0#32, ()) m8
                                          else cCall Γc "lean__tc_is_def_eq_unit_like" t4 tExpB
                                            (rt, tc, tN, sN, ()) cl m8) m7) m6) m5) m4) m3) m2)))
              m1)))) m

/-- Post-`lazy_delta_reduction` phase (const/fvar/proj structural checks → fallbacks) of
`lean__tc_is_def_eq_core`. -/
@[expose] def leanTcDefEqCoreAfterDelta (Γc : Env) (rt tc tN sN : BitVec 64) (Q : Post tExpB)
    (m : Mem 64) : Prop :=
  let cl := leanTcDefEqCoreClean Γc rt tc tN sN Q
  let fb := leanTcDefEqCoreFallbacks Γc rt tc tN sN Q
  mTcStPool tc (fun _ pool =>
    let chkProj (m1 : Mem 64) : Prop :=
      cTag Γc tN (fun tt m2 =>
        if tt ≠ 11#32 then fb m2
        else cTag Γc sN (fun ts m3 =>
          if ts ≠ 11#32 then fb m3
          else cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
            mNameEq Γc pool tn sn (fun neq m4 =>
              if neq = false then fb m4
              else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
                cCall1 Γc "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m5 =>
                  if ib = 0#64 then fb m5
                  else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
                    cGet Γc tN 0#32 (fun sn2 => cGet Γc tN 1#32 (fun ti2 =>
                    cCall Γc "lean__tc_lazy_delta_proj_reduction" t6 tExpB
                      (rt, tc, te, se, sn2, ti2, ()) (fun (ok, pr, err, ()) m6 =>
                        if ok = false then cl (false, false, err, ()) m6
                        else if pr = true then cl (true, true, 0#32, ()) m6
                        else fb m6))))) m5))) m4))) m3) m2) m1
    let chkFvar (m1 : Mem 64) : Prop :=
      cTag Γc tN (fun tt m2 =>
        if tt ≠ 1#32 then chkProj m2
        else cTag Γc sN (fun ts m3 =>
          if ts ≠ 1#32 then chkProj m3
          else cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
            mNameEq Γc pool tn sn (fun neq m4 =>
              if neq = true then cl (true, true, 0#32, ()) m4 else chkProj m4))) m3) m2) m1
    cTag Γc tN (fun tt m1 =>
      if tt ≠ 4#32 then chkFvar m1
      else cTag Γc sN (fun ts m2 =>
        if ts ≠ 4#32 then chkFvar m2
        else cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
          mNameEq Γc pool tn sn (fun neq m3 =>
            if neq = false then chkFvar m3
            else cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
              mTcLevelListEquiv Γc tc tl sl (fun ec => cl (false, false, ec, ()))
                (fun leq m4 =>
                  if leq = true then cl (true, true, 0#32, ()) m4 else fb m4))) m3))) m2) m1)) m

/-- Post-bool-true-shortcut body (`proof_irrel` → `whnf_core` → `quick` → `lazy_delta_reduction`)
of `lean__tc_is_def_eq_core`. -/
@[expose] def leanTcDefEqCoreAfterBool (Γc : Env) (rt tc t s : BitVec 64) (Q : Post tExpB)
    (m : Mem 64) : Prop :=
  let exitRet (res : Tup Val tExpB) := scopedRecDepthExit tc (fun m' => Q res m')
  cCall Γc "lean__tc_is_def_eq_proof_irrel" t4 tExpU (rt, tc, t, s, ())
    (fun (ok, piR, err, ()) m1 =>
    if ok = false then exitRet (false, false, err, ()) m1
    else if piR ≠ 2#32 then exitRet (true, decide (piR = 1#32), 0#32, ()) m1
    else cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, t, 0#32, 1#32, ()) (fun tN0Raw =>
      mAdoptTcRes Γc rt tc tN0Raw (fun ec => exitRet (false, false, ec, ())) (fun tN0 =>
        cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, s, 0#32, 1#32, ()) (fun sN0Raw =>
          mAdoptTcRes Γc rt tc sN0Raw (fun ec => cDec Γc rt tN0 (exitRet (false, false, ec, ())))
            (fun sN0 m2 =>
              let doDelta (m3 : Mem 64) : Prop :=
                cCall Γc "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0, sN0, ())
                  (fun (tN, sN, dSt, dErr, ()) m4 =>
                    cDec1N Γc rt 4 (fun m5 =>
                      if dErr ≠ 0#32 then
                        leanTcDefEqCoreClean Γc rt tc tN sN Q (false, false, dErr, ()) m5
                      else if dSt ≠ 2#32 then
                        leanTcDefEqCoreClean Γc rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ())
                          m5
                      else leanTcDefEqCoreAfterDelta Γc rt tc tN sN Q m5) m4) m3
              if tN0 ≠ t ∨ sN0 ≠ s then
                cCall Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, tN0, sN0, ())
                  (fun (okQ, qr, errQ, ()) m3 =>
                    if okQ = false then
                      cDec Γc rt tN0 (cDec Γc rt sN0 (cDec1N Γc rt 2
                        (exitRet (false, false, errQ, ())))) m3
                    else if qr ≠ 2#32 then
                      cDec Γc rt tN0 (cDec Γc rt sN0 (cDec1N Γc rt 2
                        (exitRet (true, decide (qr = 1#32), 0#32, ())))) m3
                    else doDelta m3) m2
              else doDelta m2)))) m1) m

@[expose] def leanTcIsDefEqCoreSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t, s, ()) m Q _ =>
    let exitRet (res : Tup Val tExpB) := scopedRecDepthExit tc (fun m' => Q res m')
    scopedRecDepthEnter Γc tc
      (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, false, ec, ()) m')) (
      cCall0 Γc "lk_tc_sync_env" t1 (tc, ()) (
      cCall Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, t, s, ()) (fun (ok, r, err, ()) m1 =>
        if ok = false then exitRet (false, false, err, ()) m1
        else if r ≠ 2#32 then exitRet (true, decide (r = 1#32), 0#32, ()) m1
        else
          let chkBool (m2 : Mem 64) : Prop :=
            cCall1 Γc "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m3 =>
              if bs = 0#32 then leanTcDefEqCoreAfterBool Γc rt tc t s Q m3
              else cCall1 Γc "lk_tc_whnf" t2 i64 (tc, t, ()) (fun wtRaw =>
                mAdoptTcRes Γc rt tc wtRaw (fun ec => exitRet (false, false, ec, ())) (fun wt =>
                  cCall1 Γc "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m4 =>
                    if bwt ≠ 0#32 then cDec Γc rt wt (exitRet (true, true, 0#32, ())) m4
                    else cDec Γc rt wt (leanTcDefEqCoreAfterBool Γc rt tc t s Q) m4))) m3) m2
          cCall1 Γc "lk_expr_has_fvar" t1 i32 (t, ()) (fun hfv m2 =>
            if hfv ≠ 0#32 then
              mRd32 (tc + 36#64) (fun er m3 =>
                if er ≠ 0#32 then chkBool m3
                else leanTcDefEqCoreAfterBool Γc rt tc t s Q m3) m2
            else chkBool m2) m1))) m

@[expose] def lkTcIsDefEqCoreSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpB Γc "lean__tc_is_def_eq_core" t4 tc (fun rt => (rt, tc, t, s, ()))

private theorem wp_u32Flag_grp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Bool} {body : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (body ((if b then 1#32 else 0#32), ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons body .nil) fun Js =>
      .jnz (.imm b) (.jump Js.fst (.imm 1#32, ())) (.jump Js.fst (.imm 0#32, ()))) m := by
  refine wp_join_group (fun (v, ()) m' => (if b then 1#32 else 0#32) = v ∧ m = m') ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact h
  · intro _ hJ; cases b
    · exact ⟨(fun hc => nomatch hc), fun _ => hJ (0#32, ()) m ⟨rfl, rfl⟩⟩
    · exact ⟨fun _ => hJ (1#32, ()) m ⟨rfl, rfl⟩, fun hc => nomatch hc⟩

private theorem wp_tryOk_grp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {body : Tup Val tExpE → Expr Val Cont rs} {err : Expr Val Cont rs}
    (h : wp Γ Q X (body (false, 0#64, 0#32, ())) m) :
    wp Γ Q X (.jnz (.var true)
      (.group (sig := [tExpE]) (fun _ => .cons body .nil) fun Js =>
        .jnz (.var true) (.jump Js.fst (.imm false, .imm 0#64, .imm 0#32, ()))
          (.jump Js.fst (.var true, .var v, .imm 0#32, ()))) err) m := by
  refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
  refine wp_join_group (fun p m' => (false, 0#64, 0#32, ()) = p ∧ m = m') ?_ ?_
  · rintro _ _ _ ⟨rfl, rfl⟩; exact h
  · intro _ hJ; exact ⟨fun _ => hJ _ m ⟨rfl, rfl⟩, fun hc => nomatch hc⟩

private theorem dec6_crexit {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rt tc tN sN : BitVec 64}
    {Q : Post tExpB} {X : XPost} {res : Tup Val tExpB} {m : Mem 64}
    {h1 h2 h3 h4 h5 h6 : InlineHint} {r1 r2 : Arg Val .bool} {r3 : Arg Val i32}
    (hres : res = (r1.val, r2.val, r3.val, ()))
    (h : leanTcDefEqCoreClean Γc rt tc tN sN Q res m) :
    wp Γ Q X
      (.call "lk_dec" (hint := h1) (as := t2) (bs := [i32]) (.var rt, .var 1#64, ()) fun _ =>
       .call "lk_dec" (hint := h2) (as := t2) (bs := [i32]) (.var rt, .var 1#64, ()) fun _ =>
       .call "lk_dec" (hint := h3) (as := t2) (bs := [i32]) (.var rt, .var tN, ()) fun _ =>
       .call "lk_dec" (hint := h4) (as := t2) (bs := [i32]) (.var rt, .var sN, ()) fun _ =>
       .call "lk_dec" (hint := h5) (as := t2) (bs := [i32]) (.var rt, .imm 1#64, ()) fun _ =>
       .call "lk_dec" (hint := h6) (as := t2) (bs := [i32]) (.var rt, .imm 1#64, ()) fun _ =>
       .group (sig := [[]]) (fun _ => .cons (fun () => .ret (r1, r2, r3, ())) .nil) fun (Jr, ()) =>
         .let_ ⟨.cmp .ne i32, (.var 1#32, .imm 0#32, ())⟩ fun (c, ()) =>
         .jnz (.var c)
           (.let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (a1, ()) =>
            .load i64 (.var a1) fun rd =>
            .let_ ⟨.sub i64, (.var rd, .imm 1#64, ())⟩ fun (rd1, ()) =>
            .let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (a2, ()) =>
            .store (t := i64) (.var rd1) (.var a2) (.jump Jr ()))
           (.jump Jr ())) m := by
  subst hres; dsimp only [leanTcDefEqCoreClean, cDec1N] at h
  cdec hsub h; cdec hsub h; cdec hsub h; cdec hsub h; cdec hsub h; cdec hsub h
  crexit h

theorem lean__tc_is_def_eq_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_core.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_core]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_core_body; dsimp only [leanTcIsDefEqCoreSpec] at h
  refine wp_scopedRecDepth_grp hsub h (fun ec m' hf => by sym => fsteps) fun m0 h0 => ?_
  sym => fsteps; ftactic =>
    cstep0 hsub h0; cstepE hsub h0 ok r err; cases ok
    · simp only [↓reduceIte] at h0; sym => fsteps; ftactic => crexit h0
    simp only [Bool.true_eq_false, ↓reduceIte] at h0; by_cases hr2 : r ≠ 2#32
    · rw [ite_eq_left hr2] at h0; sym => fsteps; ftactic => crexit h0
    rw [ite_eq_right hr2] at h0; cnot hr2; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun () m1 => leanTcDefEqCoreAfterBool Γc rt tc t s Q m1) ?_ ?_
      · rintro _ ⟨⟩ m1 hb; dsimp only [Blocks.get, leanTcDefEqCoreAfterBool] at hb ⊢
        cstepE hsub hb okP piR errP; cases okP
        · simp only [↓reduceIte] at hb; sym => fsteps; ftactic => crexit hb
        simp only [Bool.true_eq_false, ↓reduceIte] at hb; by_cases hp2 : piR ≠ 2#32
        · rw [ite_eq_left hp2] at hb; sym => fsteps; ftactic => crexit hb
        rw [ite_eq_right hp2] at hb; cnot hp2; sym => fsteps_nogrp; ftactic =>
          apply wp_u32Flag_grp; apply wp_u32Flag_grp
          cstep1 hsub hb tN0Raw
          refine wp_adoptTcRes_grp hsub hb
            (fun ec m' he => by sym => fsteps; ftactic => crexit he) fun m' h1 => ?_
          apply wp_tryOk_grp; apply wp_u32Flag_grp; apply wp_u32Flag_grp
          cstep1 hsub h1 sN0Raw
          refine wp_adoptTcRes_grp hsub h1
            (fun ec m' he => by sym => fsteps; ftactic => cdec hsub he; crexit he)
            fun m' h2 => ?_
          apply wp_tryOk_grp
          let Pdelta (m3 : Mem 64) : Prop :=
            cCall Γc "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0Raw, sN0Raw, ())
              (fun (tN, sN, dSt, dErr, ()) m4 =>
                cDec1N Γc rt 4 (fun m5 =>
                  if dErr ≠ 0#32 then
                    leanTcDefEqCoreClean Γc rt tc tN sN Q (false, false, dErr, ()) m5
                  else if dSt ≠ 2#32 then
                    leanTcDefEqCoreClean Γc rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ())
                      m5
                  else leanTcDefEqCoreAfterDelta Γc rt tc tN sN Q m5) m4) m3
          refine wp_join_group (fun () m3 => Pdelta m3) ?_ ?_
          · rintro _ ⟨⟩ m3 hd; dsimp only [Blocks.get, Pdelta] at hd ⊢
            cstepD hsub hd tN sN dSt dErr; dsimp only [cDec1N] at hd
            refine wp_join_group (fun (u1, u2, dS, dE, t1, s1, ()) m4 =>
              1#64 = u1 ∧ 1#64 = u2 ∧ dSt = dS ∧ dErr = dE ∧ tN = t1 ∧ sN = s1 ∧
              cDec Γc rt 1#64 (cDec Γc rt 1#64 (fun m5 =>
                if dErr ≠ 0#32 then
                  leanTcDefEqCoreClean Γc rt tc tN sN Q (false, false, dErr, ()) m5
                else if dSt ≠ 2#32 then
                  leanTcDefEqCoreClean Γc rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m5
                else leanTcDefEqCoreAfterDelta Γc rt tc tN sN Q m5)) m4) ?_ ?_
            · rintro _ ⟨_, _, _, _, _, _, ⟨⟩⟩ m4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, hd1⟩
              clear hd
              refine wp_join_group (fun (t1, s1, u1, u2, ()) m5 =>
                tN = t1 ∧ sN = s1 ∧ 1#64 = u1 ∧ 1#64 = u2 ∧
                (if dErr ≠ 0#32 then
                  leanTcDefEqCoreClean Γc rt tc tN sN Q (false, false, dErr, ()) m5
                 else if dSt ≠ 2#32 then
                  leanTcDefEqCoreClean Γc rt tc tN sN Q (true, decide (dSt = 1#32), 0#32, ()) m5
                 else leanTcDefEqCoreAfterDelta Γc rt tc tN sN Q m5)) ?_ ?_
              · rintro _ ⟨_, _, _, _, ⟨⟩⟩ m5 ⟨rfl, rfl, rfl, rfl, hd⟩
                clear hd1
                dsimp only [Blocks.get]
                by_cases hde : dErr ≠ 0#32
                · rw [ite_eq_left hde] at hd; sym => fsteps; ftactic =>
                    exact dec6_crexit hsub rfl hd
                rw [ite_eq_right hde] at hd; cnot hde; by_cases hds : dSt ≠ 2#32
                · rw [ite_eq_left hds] at hd; sym => fsteps; ftactic =>
                    exact dec6_crexit hsub rfl hd
                rw [ite_eq_right hds] at hd; cnot hds
                dsimp only [leanTcDefEqCoreAfterDelta] at hd
                rcases hd with ⟨st, R1, hm1, pool, R2, hm2, hd⟩; sym => fsteps_nogrp; ftactic =>
                  clear hm1 hm2
                  refine wp_join_group (fun () m4 =>
                    leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m4) ?_ ?_
                  · rintro _ ⟨⟩ m4 hf; dsimp only [Blocks.get, leanTcDefEqCoreFallbacks] at hf ⊢
                    apply wp_u32Flag_grp; apply wp_u32Flag_grp
                    cstep1 hsub hf tNNRaw
                    refine wp_adoptTcRes_grp hsub hf
                      (fun ec m' he => by
                        sym => fsteps; ftactic => exact dec6_crexit hsub rfl he)
                      fun m' h5 => ?_
                    apply wp_tryOk_grp; apply wp_u32Flag_grp; apply wp_u32Flag_grp
                    cstep1 hsub h5 sNNRaw
                    refine wp_adoptTcRes_grp hsub h5
                      (fun ec m' he => by
                        sym => fsteps; ftactic =>
                          cdec hsub he; exact dec6_crexit hsub rfl he)
                      fun m' h6 => ?_
                    apply wp_tryOk_grp
                    refine wp_join_group (fun () m7 =>
                      cCall Γc "lean__tc_is_def_eq_core" t4 tExpB
                        (rt, tc, tNNRaw, sNNRaw, ())
                        (fun res => cDec Γc rt sNNRaw (cDec Γc rt tNNRaw
                          (leanTcDefEqCoreClean Γc rt tc tN sN Q res))) m7)
                      (fun _ _ _ hr => by
                        dsimp only [Blocks.get] at hr ⊢
                        cstepE hsub hr okR eqR errR; cdec hsub hr; cdec hsub hr
                        exact dec6_crexit hsub rfl hr) ?_
                    intro Jrec hJrec; by_cases htn : tNNRaw = tN
                    · by_cases hsn : sNNRaw = sN
                      · rw [ite_eq_right (by simp [htn, hsn])] at h6
                        subst htn; subst hsn; sym => fsteps; ftactic =>
                          cdec hsub h6; cdec hsub h6
                          cstepE hsub h6 ok1 a err1; cases ok1
                          · simp only [↓reduceIte] at h6; sym => fsteps; ftactic =>
                              exact dec6_crexit hsub rfl h6
                          simp only [Bool.true_eq_false, ↓reduceIte] at h6; cases a
                          · simp only [Bool.false_eq_true, ↓reduceIte] at h6
                            sym => fsteps; ftactic =>
                              cstepE hsub h6 ok2 e1 err2; cases ok2
                              · simp only [↓reduceIte] at h6; sym => fsteps; ftactic =>
                                  exact dec6_crexit hsub rfl h6
                              simp only [Bool.true_eq_false, ↓reduceIte] at h6; cases e1
                              · simp only [Bool.false_eq_true, ↓reduceIte] at h6
                                sym => fsteps; ftactic =>
                                  cstepE hsub h6 ok3 e2 err3; cases ok3
                                  · simp only [↓reduceIte] at h6; sym => fsteps; ftactic =>
                                      exact dec6_crexit hsub rfl h6
                                  simp only [Bool.true_eq_false, ↓reduceIte] at h6; cases e2
                                  · simp only [Bool.false_eq_true, ↓reduceIte] at h6
                                    sym => fsteps; ftactic =>
                                      cstepE hsub h6 ok4 es1 err4; cases ok4
                                      · simp only [↓reduceIte] at h6
                                        sym => fsteps; ftactic =>
                                          exact dec6_crexit hsub rfl h6
                                      simp only [Bool.true_eq_false, ↓reduceIte] at h6
                                      cases es1
                                      · simp only [Bool.false_eq_true, ↓reduceIte] at h6
                                        sym => fsteps; ftactic =>
                                          cstepE hsub h6 ok5 es2 err5; cases ok5
                                          · simp only [↓reduceIte] at h6
                                            sym => fsteps; ftactic =>
                                              exact dec6_crexit hsub rfl h6
                                          simp only [Bool.true_eq_false, ↓reduceIte] at h6
                                          cases es2
                                          · simp only [Bool.false_eq_true, ↓reduceIte] at h6
                                            sym => fsteps; ftactic =>
                                              cstepE hsub h6 ok6 sl1 err6; cases ok6
                                              · simp only [↓reduceIte] at h6
                                                sym => fsteps; ftactic =>
                                                  exact dec6_crexit hsub rfl h6
                                              simp only [Bool.true_eq_false,
                                                ↓reduceIte] at h6
                                              by_cases hsl1 : sl1 ≠ 2#32
                                              · rw [ite_eq_left hsl1] at h6
                                                sym => fsteps; ftactic =>
                                                  exact dec6_crexit hsub rfl h6
                                              rw [ite_eq_right hsl1] at h6; cnot hsl1
                                              sym => fsteps; ftactic =>
                                                cstepE hsub h6 ok7 sl2 err7; cases ok7
                                                · simp only [↓reduceIte] at h6
                                                  sym => fsteps; ftactic =>
                                                    exact dec6_crexit hsub rfl h6
                                                simp only [Bool.true_eq_false,
                                                  ↓reduceIte] at h6
                                                by_cases hsl2 : sl2 ≠ 2#32
                                                · rw [ite_eq_left hsl2] at h6
                                                  sym => fsteps; ftactic =>
                                                    exact dec6_crexit hsub rfl h6
                                                rw [ite_eq_right hsl2] at h6; cnot hsl2
                                                sym => fsteps; ftactic =>
                                                  cstepE hsub h6 ok8 ul err8
                                                  exact dec6_crexit hsub rfl h6
                                          · simp only [↓reduceIte] at h6
                                            sym => fsteps; ftactic =>
                                              exact dec6_crexit hsub rfl h6
                                      · simp only [↓reduceIte] at h6
                                        sym => fsteps; ftactic =>
                                          exact dec6_crexit hsub rfl h6
                                  · simp only [↓reduceIte] at h6
                                    sym => fsteps; ftactic =>
                                      exact dec6_crexit hsub rfl h6
                              · simp only [↓reduceIte] at h6
                                sym => fsteps; ftactic => exact dec6_crexit hsub rfl h6
                          · simp only [↓reduceIte] at h6
                            sym => fsteps; ftactic => exact dec6_crexit hsub rfl h6
                      · rw [ite_eq_left (Or.inr hsn)] at h6; subst htn
                        sym => fsteps; ftactic => exact h6
                    · rw [ite_eq_left (Or.inl htn)] at h6
                      sym => fsteps; ftactic => exact h6
                  intro Jfb hJfb
                  let Pproj (m4 : Mem 64) : Prop :=
                    cTag Γc tN (fun tt m5 =>
                      if tt ≠ 11#32 then leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m5
                      else cTag Γc sN (fun ts m6 =>
                        if ts ≠ 11#32 then leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m6
                        else cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
                          mNameEq Γc pool tn sn (fun neq m7 =>
                            if neq = false then leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m7
                            else cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
                              cCall1 Γc "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m8 =>
                                if ib = 0#64 then leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m8
                                else cGet Γc tN 2#32 (fun te => cGet Γc sN 2#32 (fun se =>
                                  cGet Γc tN 0#32 (fun sn2 => cGet Γc tN 1#32 (fun ti2 =>
                                  cCall Γc "lean__tc_lazy_delta_proj_reduction" t6 tExpB
                                    (rt, tc, te, se, sn2, ti2, ()) (fun (ok, pr, err, ()) m9 =>
                                      if ok = false then
                                        leanTcDefEqCoreClean Γc rt tc tN sN Q
                                          (false, false, err, ()) m9
                                      else if pr = true then
                                        leanTcDefEqCoreClean Γc rt tc tN sN Q
                                          (true, true, 0#32, ()) m9
                                      else leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m9)))))
                                  m8))) m7))) m6) m5) m4
                  refine wp_join_group (fun () m4 =>
                    cTag Γc tN (fun tt m5 =>
                      if tt ≠ 1#32 then Pproj m5
                      else cTag Γc sN (fun ts m6 =>
                        if ts ≠ 1#32 then Pproj m6
                        else cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
                          mNameEq Γc pool tn sn (fun neq m7 =>
                            if neq = true then
                              leanTcDefEqCoreClean Γc rt tc tN sN Q (true, true, 0#32, ()) m7
                            else Pproj m7))) m6) m5) m4) ?_ ?_
                  · rintro _ ⟨⟩ m4 hfv; dsimp only [Blocks.get] at hfv ⊢
                    refine wp_join_group (fun () m5 => Pproj m5) ?_ ?_
                    · rintro _ ⟨⟩ m5 hpr; dsimp only [Blocks.get, Pproj] at hpr ⊢
                      refine wp_join_group (fun () m6 =>
                        leanTcDefEqCoreFallbacks Γc rt tc tN sN Q m6)
                        (fun _ _ _ hf => hJfb () _ hf) ?_
                      intro Jfb2 hJfb2; cstep1 hsub hpr tt; by_cases htt : tt ≠ 11#32
                      · rw [ite_eq_left htt] at hpr; sym => fsteps; ftactic => exact hpr
                      rw [ite_eq_right htt] at hpr; cnot htt; sym => fsteps; ftactic =>
                        cstep1 hsub hpr ts; by_cases hts : ts ≠ 11#32
                        · rw [ite_eq_left hts] at hpr; sym => fsteps; ftactic => exact hpr
                        rw [ite_eq_right hts] at hpr; cnot hts; sym => fsteps; ftactic =>
                          cstep1 hsub hpr tn; cstep1 hsub hpr sn
                          refine wp_nameEq_grp hsub hpr fun neq m7 h7 => ?_
                          cases neq
                          · simp only [↓reduceIte] at h7; sym => fsteps; ftactic => exact h7
                          simp only [Bool.true_eq_false, ↓reduceIte] at h7
                          sym => fsteps; ftactic =>
                            cstep1 hsub h7 ti; cstep1 hsub h7 si; cstep1 hsub h7 ib
                            by_cases hib : ib = 0#64
                            · rw [ite_eq_left hib] at h7; subst hib; sym => fsteps; ftactic =>
                                exact h7
                            rw [ite_eq_right hib] at h7; sym => fsteps; ftactic =>
                              cstep1 hsub h7 te; cstep1 hsub h7 se; cstep1 hsub h7 sn2
                              cstep1 hsub h7 ti2; cstepE hsub h7 okP pr errP; cases okP
                              · simp only [↓reduceIte] at h7; sym => fsteps; ftactic =>
                                  exact dec6_crexit hsub rfl h7
                              simp only [Bool.true_eq_false, ↓reduceIte] at h7; cases pr
                              · simp only [Bool.false_eq_true, ↓reduceIte] at h7
                                sym => fsteps; ftactic => exact h7
                              · simp only [↓reduceIte] at h7; sym => fsteps; ftactic =>
                                  exact dec6_crexit hsub rfl h7
                    · intro Jp hJp; cstep1 hsub hfv tt; by_cases htt : tt ≠ 1#32
                      · rw [ite_eq_left htt] at hfv; sym => fsteps
                      rw [ite_eq_right htt] at hfv; cnot htt; sym => fsteps; ftactic =>
                        cstep1 hsub hfv ts; by_cases hts : ts ≠ 1#32
                        · rw [ite_eq_left hts] at hfv; sym => fsteps
                        rw [ite_eq_right hts] at hfv; cnot hts; sym => fsteps; ftactic =>
                          cstep1 hsub hfv tn; cstep1 hsub hfv sn
                          refine wp_nameEq_grp hsub hfv fun neq m7 h7 => ?_
                          cases neq
                          · simp only [Bool.false_eq_true, ↓reduceIte] at h7; sym => fsteps
                          · simp only [↓reduceIte] at h7; sym => fsteps; ftactic =>
                              exact dec6_crexit hsub rfl h7
                  · intro Jfv hJfv; cstep1 hsub hd tt; by_cases htt : tt ≠ 4#32
                    · rw [ite_eq_left htt] at hd; sym => fsteps; ftactic => exact hd
                    rw [ite_eq_right htt] at hd; cnot htt; sym => fsteps; ftactic =>
                      cstep1 hsub hd ts; by_cases hts : ts ≠ 4#32
                      · rw [ite_eq_left hts] at hd; sym => fsteps; ftactic => exact hd
                      rw [ite_eq_right hts] at hd; cnot hts; sym => fsteps; ftactic =>
                        cstep1 hsub hd tn; cstep1 hsub hd sn
                        refine wp_nameEq_grp hsub hd fun neq m3 h3 => ?_
                        cases neq
                        · simp only [↓reduceIte] at h3; sym => fsteps; ftactic => exact h3
                        simp only [Bool.true_eq_false, ↓reduceIte] at h3
                        sym => fsteps; ftactic =>
                          cstep1 hsub h3 tl; cstep1 hsub h3 sl
                          refine wp_tcLevelListEquiv_grp hsub h3
                            (fun ec m' he => by
                              sym => fsteps; ftactic => exact dec6_crexit hsub rfl he)
                            fun leq m4 h4 => ?_
                          cases leq
                          · simp only [Bool.false_eq_true, ↓reduceIte] at h4
                            sym => fsteps; ftactic => exact h4
                          · simp only [↓reduceIte] at h4; sym => fsteps; ftactic =>
                              exact dec6_crexit hsub rfl h4
              · intro J13 hJ13; refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
                cdec hsub hd1; cdec hsub hd1
                exact hJ13 (tN, sN, 1#64, 1#64, ()) _ ⟨rfl, rfl, rfl, rfl, hd1⟩
            · intro J12 hJ12; cdec hsub hd; cdec hsub hd
              exact hJ12 (1#64, 1#64, dSt, dErr, tN, sN, ()) _
                ⟨rfl, rfl, rfl, rfl, rfl, rfl, hd⟩
          · intro Jd hJd
            refine wp_join_group (fun () m3 =>
              cCall Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, tN0Raw, sN0Raw, ())
                (fun (okQ, qr, errQ, ()) m4 =>
                  if okQ = false then
                    cDec Γc rt tN0Raw (cDec Γc rt sN0Raw (cDec1N Γc rt 2
                      (scopedRecDepthExit tc (fun m' => Q (false, false, errQ, ()) m')))) m4
                  else if qr ≠ 2#32 then
                    cDec Γc rt tN0Raw (cDec Γc rt sN0Raw (cDec1N Γc rt 2
                      (scopedRecDepthExit tc (fun m' =>
                        Q (true, decide (qr = 1#32), 0#32, ()) m')))) m4
                  else Pdelta m4) m3) ?_ ?_
            · rintro _ ⟨⟩ m3 hq; dsimp only [Blocks.get] at hq ⊢
              cstepE hsub hq okQ qr errQ; cases okQ
              · simp only [↓reduceIte] at hq; dsimp only [cDec1N] at hq
                sym => fsteps; ftactic =>
                  cdec hsub hq; cdec hsub hq; cdec hsub hq; cdec hsub hq; crexit hq
              simp only [Bool.true_eq_false, ↓reduceIte] at hq; by_cases hqr : qr ≠ 2#32
              · rw [ite_eq_left hqr] at hq; dsimp only [cDec1N] at hq
                sym => fsteps; ftactic =>
                  cdec hsub hq; cdec hsub hq; cdec hsub hq; cdec hsub hq; crexit hq
              rw [ite_eq_right hqr] at hq; cnot hqr; sym => fsteps
            · intro Jq hJq; by_cases ht0 : tN0Raw = t
              · by_cases hs0 : sN0Raw = s
                · rw [ite_eq_right (by simp [ht0, hs0])] at h2; subst ht0; subst hs0
                  sym => fsteps; ftactic => exact h2
                · rw [ite_eq_left (Or.inr hs0)] at h2; subst ht0
                  sym => fsteps; ftactic => exact h2
              · rw [ite_eq_left (Or.inl ht0)] at h2; sym => fsteps; ftactic => exact h2
      · intro Jb hJb
        refine wp_join_group (fun () m2 =>
          cCall1 Γc "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m3 =>
            if bs = 0#32 then leanTcDefEqCoreAfterBool Γc rt tc t s Q m3
            else cCall1 Γc "lk_tc_whnf" t2 i64 (tc, t, ()) (fun wtRaw =>
              mAdoptTcRes Γc rt tc wtRaw
                (fun ec => scopedRecDepthExit tc (fun m' => Q (false, false, ec, ()) m'))
                (fun wt => cCall1 Γc "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m4 =>
                  if bwt ≠ 0#32 then
                    cDec Γc rt wt (scopedRecDepthExit tc (fun m' => Q (true, true, 0#32, ()) m')) m4
                  else cDec Γc rt wt (leanTcDefEqCoreAfterBool Γc rt tc t s Q) m4))) m3) m2) ?_ ?_
        · rintro _ ⟨⟩ m2 hbt; dsimp only [Blocks.get] at hbt ⊢
          cstep1 hsub hbt bs; by_cases hbs : bs = 0#32
          · rw [ite_eq_left hbs] at hbt; subst hbs; sym => fsteps; ftactic => exact hbt
          rw [ite_eq_right hbs] at hbt; sym => fsteps; ftactic =>
            cstep1 hsub hbt wtRaw
            refine wp_adoptTcRes_grp hsub hbt
              (fun ec m' he => by sym => fsteps; ftactic => crexit he) fun m' h1 => ?_
            sym => fsteps; ftactic =>
              cstep1 hsub h1 bwt; by_cases hbw : bwt ≠ 0#32
              · rw [ite_eq_left hbw] at h1; sym => fsteps; ftactic => cdec hsub h1; crexit h1
              · rw [ite_eq_right hbw] at h1; cnot hbw; sym => fsteps; ftactic =>
                  cdec hsub h1; exact hJb () _ h1
        · intro Jcb hJcb; cstep1 hsub h0 hfv; by_cases h1 : hfv ≠ 0#32
          · rw [ite_eq_left h1] at h0; rcases h0 with ⟨er, Rer, hmer, h0⟩
            by_cases her : er ≠ 0#32
            · rw [ite_eq_left her] at h0; sym => fsteps; ftactic => exact h0
            · rw [ite_eq_right her] at h0; cnot her; sym => fsteps; ftactic => exact h0
          · rw [ite_eq_right h1] at h0; cnot h1; sym => fsteps; ftactic => exact h0

theorem lk_tc_is_def_eq_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_core.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_core]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_core_body; dsimp only [lkTcIsDefEqCoreSpec, cWrapExpB] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases v <;> (sym => fsteps)

/-! ## 3. Composable `lkTcDefEqExtStepEnv`, Closed `20`-Fn Cyclic `ModuleRecOk`, & Certificate -/

/-- All `20` newly WP-certified `DefEq.lean` functions (`10` `c0++1` `namespace lean`
implementations + `10` pinned `extern "C"` C-ABI wrappers), completing `36/36 = 100%` of
`DefEq.lean` alongside the `16` functions in `EngineWpCore` + `EngineWpCore2`. -/
@[expose] def lkTcDefEqExtFns : List Fn :=
  [ lean__tc_is_def_eq_app, lean__tc_try_eta_expansion_core, lean__tc_is_def_eq_binding
  , lean__tc_eta_expand_iota_reduce_recursor, lean__tc_try_eta_struct_core
  , lean__tc_lazy_delta_reduction_step, lean__tc_lazy_delta_reduction
  , lean__tc_lazy_delta_proj_reduction, lean__tc_is_unit_like, lean__tc_is_def_eq_core
  , lk_tc_is_def_eq_app, lk_tc_try_eta_expansion_core, lk_tc_is_def_eq_binding
  , lk_tc_eta_expand_iota_reduce_recursor, lk_tc_try_eta_struct_core
  , lk_tc_lazy_delta_reduction_step, lk_tc_lazy_delta_reduction
  , lk_tc_lazy_delta_proj_reduction, lk_tc_is_unit_like, lk_tc_is_def_eq_core ]

/-- Exact `75` external callee declarations referenced by `lkTcDefEqExtFns`. -/
@[expose] def lkTcDefEqExtExterns : List Extern :=
  let e := Extern.mk
  [ e "lean__tc_is_def_eq" t4 tExpB, e "lean__tc_is_def_eq_args" t4 tExpB
  , e "lean__tc_is_def_eq_offset" t4 tExpU, e "lean__tc_is_def_eq_proof_irrel" t4 tExpU
  , e "lean__tc_is_def_eq_unit_like" t4 tExpB, e "lean__tc_quick_is_def_eq" t4 tExpU
  , e "lean__tc_try_string_lit_expansion_core" t4 tExpU
  , e "lean__tc_try_unfold_proj_app" t3 tExpOE
  , e "lk_box" t1 t1, e "lk_cinfo_hints" t1 t1, e "lk_cinfo_is_ctor" t1 [i32]
  , e "lk_cinfo_is_induct" t1 [i32], e "lk_cinfo_is_rec" t1 [i32]
  , e "lk_cinfo_lparams" t1 t1, e "lk_cinfo_name" t1 t1, e "lk_cinfo_type" t1 t1
  , e "lk_cinfo_val" t1 t1, e "lk_ctor_get" [i64, i32] t1, e "lk_ctor_val_induct" t1 t1
  , e "lk_ctor_val_nfields" t1 t1, e "lk_ctor_val_nparams" t1 t1, e "lk_dec" t2 [i32]
  , e "lk_env_find_rt" t4 t1, e "lk_expr_binder_info" t1 [i32], e "lk_expr_eqv" t4 [i32]
  , e "lk_expr_get_app_fn" t1 t1, e "lk_expr_get_app_num_args" t1 t1
  , e "lk_expr_has_fvar" t1 [i32], e "lk_expr_has_loose_bvars" t1 [i32]
  , e "lk_expr_instantiate1" t3 t1, e "lk_expr_instantiate_lparams" t5 t1
  , e "lk_expr_instantiate_rev" t4 t1, e "lk_expr_mk_app" t3 t1
  , e "lk_expr_mk_bvar" t2 t1, e "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1
  , e "lk_expr_mk_proj" t4 t1, e "lk_expr_pset_contains" t5 [i32]
  , e "lk_expr_pset_insert" t5 [i32], e "lk_inc" t1 [], e "lk_induct_val_ctors" t1 t1
  , e "lk_induct_val_has_eta" t1 [i32]
  , e "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
  , e "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
  , e "lk_lctx_validate_fvars" t3 [i32], e "lk_list_head" t1 t1
  , e "lk_name_eq" t3 [i32], e "lk_nat_beq" t3 t1, e "lk_nat_to_u64_sat" t1 t1
  , e "lk_obj_tag" t1 [i32], e "lk_rec_val_get_major_idx" t1 t1
  , e "lk_rec_val_get_major_induct" t1 t1, e "lk_rec_val_k" t1 [i32]
  , e "lk_rh_compare" t2 [i32], e "lk_rh_is_regular" t1 [i32]
  , e "lk_tc_inductive_reduce_rec" t2ii t1, e "lk_tc_infer" t2 t1
  , e "lk_tc_is_bool_true" t1 [i32], e "lk_tc_is_delta" t2 t1, e "lk_tc_is_prop" t2 [i32]
  , e "lk_tc_level_list_equiv" t3 [i32], e "lk_tc_mk_app_slice" t5 t1
  , e "lk_tc_mk_dont_care" t1 t1, e "lk_tc_obj_vec_free" t3 []
  , e "lk_tc_reduce_nat" t2 t1, e "lk_tc_reduce_proj_core" t4 t1
  , e "lk_tc_set_err" [i64, i32, i64, i64, i64] [], e "lk_tc_sync_env" t1 []
  , e "lk_tc_to_proj_idx" t1 t1, e "lk_tc_u64_vec_alloc" t3 t1
  , e "lk_tc_u64_vec_fill_fwd" t3 t1, e "lk_tc_u64_vec_free" t2 []
  , e "lk_tc_unfold_definition" t2 t1, e "lk_tc_vec_next_cap" t2 t1
  , e "lk_tc_whnf" t2 t1, e "lk_tc_whnf_core" t2ii t1 ]

/-- Closed cyclic `20`-function `DefEq` extension module for `LinkRec.ModuleRecOk`. -/
@[expose] def lkTcDefEqExtRecMod : LeanQbe.T.Module :=
  { fns := lkTcDefEqExtFns, externs := lkTcDefEqExtExterns, exits := [] }

theorem lkTcDefEqExtRecMod_checkCyclic : checkCyclic lkTcDefEqExtRecMod = true := by t_kernel_rfl

private theorem defEqWf_cons {f : Fn} {fs : List Fn} (hf : f.Wf) (hfs : ∀ g ∈ fs, g.Wf) :
    ∀ g ∈ f :: fs, g.Wf := List.forall_mem_cons.mpr ⟨hf, hfs⟩

theorem lkTcDefEqExtRecMod_fns_wf : ∀ fn ∈ lkTcDefEqExtRecMod.fns, fn.Wf := by
  let c := @defEqWf_cons
  exact c lean__tc_is_def_eq_app_wf <| c lean__tc_try_eta_expansion_core_wf <|
    c lean__tc_is_def_eq_binding_wf <| c lean__tc_eta_expand_iota_reduce_recursor_wf <|
    c lean__tc_try_eta_struct_core_wf <| c lean__tc_lazy_delta_reduction_step_wf <|
    c lean__tc_lazy_delta_reduction_wf <| c lean__tc_lazy_delta_proj_reduction_wf <|
    c lean__tc_is_unit_like_wf <| c lean__tc_is_def_eq_core_wf <|
    c lk_tc_is_def_eq_app_wf <| c lk_tc_try_eta_expansion_core_wf <|
    c lk_tc_is_def_eq_binding_wf <| c lk_tc_eta_expand_iota_reduce_recursor_wf <|
    c lk_tc_try_eta_struct_core_wf <| c lk_tc_lazy_delta_reduction_step_wf <|
    c lk_tc_lazy_delta_reduction_wf <| c lk_tc_lazy_delta_proj_reduction_wf <|
    c lk_tc_is_unit_like_wf <| c lk_tc_is_def_eq_core_wf fun _ h => by cases h

/-- One-step specification environment mapping all `20` `lkTcDefEqExtFns` to their CPS specs over
callee environment `Γc` (exact same signature/conventions as `EngineWpCore2.lkTcCoreStepEnv`!). -/
@[expose] def lkTcDefEqExtStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_is_def_eq_app", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsDefEqAppSpec Γc xs m Q X
  | "lean__tc_try_eta_expansion_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcTryEtaExpansionCoreSpec Γc xs m Q X
  | "lean__tc_is_def_eq_binding", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsDefEqBindingSpec Γc xs m Q X
  | "lean__tc_eta_expand_iota_reduce_recursor", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcEtaExpandIotaReduceRecSpec Γc xs m Q X
  | "lean__tc_try_eta_struct_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcTryEtaStructCoreSpec Γc xs m Q X
  | "lean__tc_lazy_delta_reduction_step", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 32, .bits 32] => leanTcLazyDeltaReductionStepSpec Γc xs m Q X
  | "lean__tc_lazy_delta_reduction", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 32, .bits 32] => leanTcLazyDeltaReductionSpec Γc xs m Q X
  | "lean__tc_lazy_delta_proj_reduction",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcLazyDeltaProjReductionSpec Γc xs m Q X
  | "lean__tc_is_unit_like", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsUnitLikeSpec Γc xs m Q X
  | "lean__tc_is_def_eq_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsDefEqCoreSpec Γc xs m Q X
  | "lk_tc_is_def_eq_app", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqAppSpec Γc xs m Q X
  | "lk_tc_try_eta_expansion_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcTryEtaExpansionCoreSpec Γc xs m Q X
  | "lk_tc_is_def_eq_binding", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqBindingSpec Γc xs m Q X
  | "lk_tc_eta_expand_iota_reduce_recursor", [.bits 64, .bits 64], [.bits 64] =>
      lkTcEtaExpandIotaReduceRecSpec Γc xs m Q X
  | "lk_tc_try_eta_struct_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcTryEtaStructCoreSpec Γc xs m Q X
  | "lk_tc_lazy_delta_reduction_step", [.bits 64, .bits 64], [.bits 32] =>
      lkTcLazyDeltaReductionStepSpec Γc xs m Q X
  | "lk_tc_lazy_delta_reduction", [.bits 64, .bits 64], [.bits 32] =>
      lkTcLazyDeltaReductionSpec Γc xs m Q X
  | "lk_tc_lazy_delta_proj_reduction",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcLazyDeltaProjReductionSpec Γc xs m Q X
  | "lk_tc_is_unit_like", [.bits 64, .bits 64], [.bits 32] =>
      lkTcIsUnitLikeSpec Γc xs m Q X
  | "lk_tc_is_def_eq_core", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      lkTcIsDefEqCoreSpec Γc xs m Q X
  | _, _, _ => False

/-- Composable one-step WP theorem for ALL `20` functions in `lkTcDefEqExtFns` over ANY callee
environment `Γ` refining `Γc`. -/
theorem lkTcDefEqExtFns_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcDefEqExtFns, ∀ xs m Q X,
      lkTcDefEqExtStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  have hcons : ∀ {f : Fn} {fs : List Fn},
      (∀ xs m Q X, lkTcDefEqExtStepEnv Γc f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) →
      (∀ g ∈ fs, ∀ xs m Q X, lkTcDefEqExtStepEnv Γc g.name g.as g.rs xs m Q X →
        Func.wp Γ g.body xs m Q X) →
      ∀ g ∈ f :: fs, ∀ xs m Q X, lkTcDefEqExtStepEnv Γc g.name g.as g.rs xs m Q X →
        Func.wp Γ g.body xs m Q X :=
    fun hf hfs _ hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs _)
  exact hcons (lean__tc_is_def_eq_app_wp Γ Γc hsub) <|
    hcons (lean__tc_try_eta_expansion_core_wp Γ Γc hsub) <|
    hcons (lean__tc_is_def_eq_binding_wp Γ Γc hsub) <|
    hcons (lean__tc_eta_expand_iota_reduce_recursor_wp Γ Γc hsub) <|
    hcons (lean__tc_try_eta_struct_core_wp Γ Γc hsub) <|
    hcons (lean__tc_lazy_delta_reduction_step_wp Γ Γc hsub) <|
    hcons (lean__tc_lazy_delta_reduction_wp Γ Γc hsub) <|
    hcons (lean__tc_lazy_delta_proj_reduction_wp Γ Γc hsub) <|
    hcons (lean__tc_is_unit_like_wp Γ Γc hsub) <|
    hcons (lean__tc_is_def_eq_core_wp Γ Γc hsub) <|
    hcons (lk_tc_is_def_eq_app_wp Γ Γc hsub) <|
    hcons (lk_tc_try_eta_expansion_core_wp Γ Γc hsub) <|
    hcons (lk_tc_is_def_eq_binding_wp Γ Γc hsub) <|
    hcons (lk_tc_eta_expand_iota_reduce_recursor_wp Γ Γc hsub) <|
    hcons (lk_tc_try_eta_struct_core_wp Γ Γc hsub) <|
    hcons (lk_tc_lazy_delta_reduction_step_wp Γ Γc hsub) <|
    hcons (lk_tc_lazy_delta_reduction_wp Γ Γc hsub) <|
    hcons (lk_tc_lazy_delta_proj_reduction_wp Γ Γc hsub) <|
    hcons (lk_tc_is_unit_like_wp Γ Γc hsub) <|
    hcons (lk_tc_is_def_eq_core_wp Γ Γc hsub) fun _ h => by cases h

/-- Fuel-indexed mutually recursive specification family for `lkTcDefEqExtRecMod` over `Γext`. -/
@[expose] def lkTcDefEqExtRecEnv (Γext : Env) : Nat → Env
  | 0 => fun _ _ _ _ _ _ _ => False
  | k + 1 =>
    let Γprev : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcDefEqExtRecMod.fns.map Fn.sig ∧
        lkTcDefEqExtRecEnv Γext k f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcDefEqExtRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    lkTcDefEqExtStepEnv Γprev

/-- **Closed `20`-Function Cyclic `LinkRec.ModuleRecOk` Certificate (`<= std3`, `0` `sorry`)!** -/
theorem lkTcDefEqExtRecMod_moduleRecOk (Γext : Env) :
    ModuleRecOk (lkTcDefEqExtRecEnv Γext) Γext lkTcDefEqExtRecMod := by
  refine moduleRecOk_of_step lkTcDefEqExtRecMod_checkCyclic lkTcDefEqExtRecMod_fns_wf ?_
  intro k fn hfn Γ hrec hext xs m Q X hspec
  cases k with
  | zero => exact hspec.elim
  | succ k =>
    let Γp : Env := fun f as bs xs m Q X =>
      ((f, as, bs) ∈ lkTcDefEqExtRecMod.fns.map Fn.sig ∧
        lkTcDefEqExtRecEnv Γext k f as bs xs m Q X) ∨
      ((f, as, bs) ∈ lkTcDefEqExtRecMod.externs.map Extern.sig ∧ Γext f as bs xs m Q X)
    have hs : EnvSub Γp Γ := by
      rintro f as bs xs' m' Q' X' (⟨hsig, hg⟩ | ⟨hsig, hg⟩)
      · obtain ⟨g, hgmem, hgeq⟩ := List.mem_map.mp hsig
        cases hgeq; exact hrec g hgmem k (Nat.lt_succ_self k) xs' m' Q' X' hg
      · obtain ⟨ex, hexm, heeq⟩ := List.mem_map.mp hsig
        cases heeq; exact hext ex hexm xs' m' Q' X' hg
    exact lkTcDefEqExtFns_step_wp Γ Γp hs fn hfn xs m Q X hspec

/-- Closed `Env.ofModuleRec` soundness for all `20` newly verified `DefEq` functions. -/
theorem lkTcDefEqExtRecMod_sound_rec (Γext : Env) :
    ∀ fn ∈ lkTcDefEqExtRecMod.fns, ∀ xs m Q X,
      Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv Γext) Γext fn.name fn.as fn.rs
        xs m Q X →
      Func.wp (Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv Γext) Γext)
        fn.body xs m Q X :=
  Env.sound_rec (lkTcDefEqExtRecMod_moduleRecOk Γext)

/-- Strong-induction unfolding soundness (`Env.unfoldRecAt`) for `lkTcDefEqExtRecMod`. -/
theorem lkTcDefEqExtRecMod_sound_rec_unfold (Γext : Env) :
    ∀ (k : Nat) (fn : Fn), fn ∈ lkTcDefEqExtRecMod.fns → ∀ xs m Q X,
      lkTcDefEqExtRecEnv Γext k fn.name fn.as fn.rs xs m Q X →
      Env.unfoldRecAt lkTcDefEqExtRecMod Γext k fn.name fn.as fn.rs xs m Q X :=
  Env.sound_rec_unfold (lkTcDefEqExtRecMod_moduleRecOk Γext)

/-- Master `DefEq.lean` `20`-function cyclic WP closure certificate (`<= std3`, `XPost := False`,
completing `36/36 = 100%` of `DefEq.lean` with `EngineWpCore` + `EngineWpCore2`). -/
structure LkTcDefEqWpCert : Prop where
  cyclic_check : checkCyclic lkTcDefEqExtRecMod = true
  ext_fns_count : lkTcDefEqExtRecMod.fns.length = 20
  defeq_total_count : lkTcDefEq_fns.length = 36
  fns_wf : ∀ fn ∈ lkTcDefEqExtRecMod.fns, fn.Wf
  step_wp : ∀ Γ Γc, EnvSub Γc Γ → ∀ fn ∈ lkTcDefEqExtFns, ∀ xs m Q X,
    lkTcDefEqExtStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X
  module_rec_ok : ∀ Γext, ModuleRecOk (lkTcDefEqExtRecEnv Γext) Γext lkTcDefEqExtRecMod
  sound_rec : ∀ Γext fn, fn ∈ lkTcDefEqExtRecMod.fns → ∀ xs m Q X,
    Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv Γext) Γext fn.name fn.as fn.rs
      xs m Q X →
    Func.wp (Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv Γext) Γext)
      fn.body xs m Q X

theorem lkTcDefEqWpCert : LkTcDefEqWpCert where
  cyclic_check := lkTcDefEqExtRecMod_checkCyclic
  ext_fns_count := by
    simp only [lkTcDefEqExtRecMod, lkTcDefEqExtFns, List.length_cons, List.length_nil]
  defeq_total_count := by decide
  fns_wf := lkTcDefEqExtRecMod_fns_wf
  step_wp := lkTcDefEqExtFns_step_wp
  module_rec_ok := lkTcDefEqExtRecMod_moduleRecOk
  sound_rec := lkTcDefEqExtRecMod_sound_rec

/-! ## 4. Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`XPost := False`, `<= std3`) -/

@[expose] def nvDefEqTc : BitVec 64 := 0x1000#64
@[expose] def nvDefEqSt : BitVec 64 := 0x1080#64
@[expose] def nvDefEqPair : BitVec 64 := 0x1098#64
@[expose] def nvDefEqRt : BitVec 64 := 0x3000#64
@[expose] def nvDefEqPool : BitVec 64 := 0x4000#64
@[expose] def nvDefEqT : BitVec 64 := 0x5000#64
@[expose] def nvDefEqS : BitVec 64 := 0x5010#64

/-- Concrete 168-byte finite heap image at `nvDefEqTc = 0x1000` containing `LkTypeChecker`
(`st`, `rec_depth = 0`, `max_rec_depth = 100`, `fuel = fl`, `diag.err = 0`), `LkTcState` (`rt`,
`pool`, `env = 0`), and a 16-byte `ExprPair` buffer `[nvDefEqT, nvDefEqS]` at `nvDefEqPair`. -/
@[expose] def nvDefEqMemBytes (fl a0 b0 : BitVec 64) : List UInt8 :=
  Int.toBytes 8 nvDefEqSt.toInt ++ List.replicate 40 0 ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (100#64 : BitVec 64).toInt ++
  Int.toBytes 8 fl.toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 52 0 ++
  Int.toBytes 8 nvDefEqRt.toInt ++ Int.toBytes 8 nvDefEqPool.toInt ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++
  Int.toBytes 8 a0.toInt ++ Int.toBytes 8 b0.toInt

@[expose] def nvDefEqPad : Mem 64 → Prop :=
  bytes (nvDefEqTc + 8#64) (List.replicate 40 0) ⋆
  bytes (nvDefEqTc + 76#64) (List.replicate 52 0)

@[expose] def nvDefEqHeap (rd fl a0 b0 : BitVec 64) : Mem 64 → Prop :=
  cell64 nvDefEqTc nvDefEqSt ⋆ cell64 nvDefEqSt nvDefEqRt ⋆
  cell64 (nvDefEqSt + 8#64) nvDefEqPool ⋆ cell64 (nvDefEqSt + 16#64) 0#64 ⋆
  cell64 (nvDefEqTc + 48#64) rd ⋆ cell64 (nvDefEqTc + 56#64) 100#64 ⋆
  cell64 (nvDefEqTc + 64#64) fl ⋆ cell (t := i32) (nvDefEqTc + 72#64) 0#32 ⋆
  cell64 nvDefEqPair a0 ⋆ cell64 (nvDefEqPair + 8#64) b0 ⋆ nvDefEqPad

private theorem nv_eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

/-- Constructive finite-memory realization proof for `(nvDefEqMemBytes fl a0 b0).At nvDefEqTc`. -/
theorem nv_defeq_mem_realize (fl a0 b0 : BitVec 64) :
    nvDefEqHeap 0#64 fl a0 b0 ((nvDefEqMemBytes fl a0 b0).At nvDefEqTc) := by
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length = 4 := Int.toBytes_length 4 _
  have hc64 : ∀ a v, Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := fun _ _ => rfl
  have hc32 : Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (nvDefEqTc + 72#64)) =
      cell (t := i32) (nvDefEqTc + 72#64) 0#32 := by unfold cell; rfl
  have hb : ∀ a bs, Eq (bs.At a) = bytes a bs := fun _ _ => rfl
  have h0 : Eq ((nvDefEqMemBytes fl a0 b0).At nvDefEqTc) =
      (cell64 nvDefEqTc nvDefEqSt ⋆ (bytes (nvDefEqTc + 8#64) (List.replicate 40 0) ⋆
       (cell64 (nvDefEqTc + 48#64) 0#64 ⋆ (cell64 (nvDefEqTc + 56#64) 100#64 ⋆
       (cell64 (nvDefEqTc + 64#64) fl ⋆ (cell (t := i32) (nvDefEqTc + 72#64) 0#32 ⋆
       (bytes (nvDefEqTc + 76#64) (List.replicate 52 0) ⋆
       (cell64 nvDefEqSt nvDefEqRt ⋆ (cell64 (nvDefEqSt + 8#64) nvDefEqPool ⋆
       (cell64 (nvDefEqSt + 16#64) 0#64 ⋆ (cell64 nvDefEqPair a0 ⋆
        cell64 (nvDefEqPair + 8#64) b0))))))))))) := by
    unfold nvDefEqMemBytes; simp only [List.append_assoc]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine nv_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvDefEqTc + 8#64 + 40#64 = nvDefEqTc + 48#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvDefEqTc + 48#64 + 8#64 = nvDefEqTc + 56#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvDefEqTc + 56#64 + 8#64 = nvDefEqTc + 64#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvDefEqTc + 64#64 + 8#64 = nvDefEqTc + 72#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) hc32 ?_
    simp only [h4, show nvDefEqTc + 72#64 + 4#64 = nvDefEqTc + 76#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvDefEqTc + 76#64 + 52#64 = nvDefEqSt by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvDefEqSt + 8#64 + 8#64 = nvDefEqSt + 16#64 by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvDefEqSt + 16#64 + 8#64 = nvDefEqPair by decide]
    refine nv_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8]; exact hc64 _ _
  have hm := mem_at_cast h0; unfold nvDefEqHeap nvDefEqPad; fperm hm

/-- Concrete exit-free (`XPost := False`) external environment for non-vacuity witnesses. -/
@[expose] def nvDefEqΓ : Env := fun f as bs _ m Q _ =>
  match f, as, bs with
  | "lk_obj_tag", [.bits 64], [.bits 32] => Q (3#32, ()) m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lean__tc_quick_is_def_eq", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 32, .bits 32] => Q (true, 1#32, 0#32, ()) m
  | "lean__tc_is_def_eq_offset", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 32, .bits 32] => Q (true, 2#32, 0#32, ()) m
  | "lk_expr_has_fvar", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_reduce_nat", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_tc_is_delta", [.bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | _, _, _ => False

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness 1 (`lk_tc_is_def_eq_app`, `k = 2`):** executes
`lk_tc_is_def_eq_app` → `lean__tc_is_def_eq_app` inside closed `Env.ofModuleRec lkTcDefEqExtRecMod`
on concrete 168-byte heap `(nvDefEqMemBytes 5#64 nvDefEqT nvDefEqS).At nvDefEqTc` (`XPost := False`)
and returns `0#32` (`LK_TC_FALSE`) on non-`App` tag `3#32`! -/
theorem nv_defeq_app_nonapp_concrete :
    Func.wp (Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv nvDefEqΓ) nvDefEqΓ)
      lk_tc_is_def_eq_app.body (nvDefEqTc, nvDefEqT, nvDefEqS, ())
      ((nvDefEqMemBytes 5#64 nvDefEqT nvDefEqS).At nvDefEqTc)
      (fun (r, ()) m' => r = 0#32 ∧ nvDefEqHeap 0#64 5#64 nvDefEqT nvDefEqS m')
      (fun _ _ _ _ => False) := by
  have hm := nv_defeq_mem_realize 5#64 nvDefEqT nvDefEqS
  have hmem : lk_tc_is_def_eq_app ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  have hmemI : lean__tc_is_def_eq_app ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  refine lkTcDefEqExtRecMod_sound_rec nvDefEqΓ lk_tc_is_def_eq_app hmem _ _ _ _
    (Or.inl ⟨List.mem_map_of_mem hmem, 2, ?_⟩)
  refine ⟨nvDefEqSt, _, by unfold nvDefEqHeap at hm; fperm hm,
    nvDefEqRt, _, by unfold nvDefEqHeap at hm; fperm hm,
    ⟨fun res m' => res = (true, false, 0#32, ()) ∧ nvDefEqHeap 0#64 5#64 nvDefEqT nvDefEqS m',
     Or.inl ⟨List.mem_map_of_mem hmemI, ?_⟩, ?_⟩⟩
  · refine ⟨fun r m' => r = (3#32, ()) ∧ nvDefEqHeap 0#64 5#64 nvDefEqT nvDefEqS m',
      Or.inr ⟨by decide, ⟨rfl, hm⟩⟩, ?_⟩
    rintro ⟨t, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; dsimp only
    rw [ite_eq_left (by decide : (3#32 : BitVec 32) ≠ 5#32)]; exact ⟨rfl, hm'⟩
  · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, hm'⟩; cases heq; exact ⟨rfl, hm'⟩

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness 2 (`lk_tc_is_def_eq_core`, `k = 2`):** executes
`lk_tc_is_def_eq_core` → `lean__tc_is_def_eq_core` inside `Env.ofModuleRec lkTcDefEqExtRecMod`
on concrete 168-byte heap `(nvDefEqMemBytes 5#64 nvDefEqT nvDefEqS).At nvDefEqTc`, stepping through
`ScopedRecDepth` (`rec_depth: 0→1→0`, `fuel: 5→4`), `lk_tc_sync_env`, and `quick_is_def_eq = TRUE`
to return `1#32` (`LK_TC_TRUE`)! -/
theorem nv_defeq_core_quick_true_concrete :
    Func.wp (Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv nvDefEqΓ) nvDefEqΓ)
      lk_tc_is_def_eq_core.body (nvDefEqTc, nvDefEqT, nvDefEqS, ())
      ((nvDefEqMemBytes 5#64 nvDefEqT nvDefEqS).At nvDefEqTc)
      (fun (r, ()) m' => r = 1#32 ∧ nvDefEqHeap 0#64 4#64 nvDefEqT nvDefEqS m')
      (fun _ _ _ _ => False) := by
  have hm := nv_defeq_mem_realize 5#64 nvDefEqT nvDefEqS
  have hmem : lk_tc_is_def_eq_core ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  have hmemI : lean__tc_is_def_eq_core ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  refine lkTcDefEqExtRecMod_sound_rec nvDefEqΓ lk_tc_is_def_eq_core hmem _ _ _ _
    (Or.inl ⟨List.mem_map_of_mem hmem, 2, ?_⟩)
  refine ⟨nvDefEqSt, _, by unfold nvDefEqHeap at hm; fperm hm,
    nvDefEqRt, _, by unfold nvDefEqHeap at hm; fperm hm,
    ⟨fun res m' => res = (true, true, 0#32, ()) ∧ nvDefEqHeap 0#64 4#64 nvDefEqT nvDefEqS m',
     Or.inl ⟨List.mem_map_of_mem hmemI, ?_⟩, ?_⟩⟩
  · refine ⟨0#32, _, by unfold nvDefEqHeap at hm; fperm hm, ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨0#64, 100#64, 5#64, _, by unfold nvDefEqHeap at hm; fperm hm, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 100#64 = false)),
      ite_eq_right (by decide : (5#64 : BitVec 64) ≠ 0#64)]
    intro m1 hm1
    refine ⟨fun _ m' => m' = m1, Or.inr ⟨by decide, rfl⟩, ?_⟩
    rintro ⟨⟩ _ hm1'; rw [hm1']
    refine ⟨fun r m' => r = (true, 1#32, 0#32, ()) ∧ m' = m1,
      Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨ok, r, err, ⟨⟩⟩ _ ⟨heq, hm1''⟩; cases heq; rw [hm1'']; dsimp only
    rw [ite_eq_right (by decide : ¬ (true = false)),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 2#32)]
    refine ⟨1#64, _, by fperm hm1, fun m2 hm2 => ⟨rfl, by unfold nvDefEqHeap; fperm hm2⟩⟩
  · rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, hm'⟩; cases heq; exact ⟨rfl, hm'⟩

/-- **Concrete Finite-`Mem 64` Non-Vacuity Witness 3 (`lk_tc_lazy_delta_reduction`, 3-level cyclic
`k = 3`):** executes `lk_tc_lazy_delta_reduction` → `lean__tc_lazy_delta_reduction` →
`lean__tc_lazy_delta_reduction_step` inside closed `Env.ofModuleRec lkTcDefEqExtRecMod` on concrete
168-byte heap `(nvDefEqMemBytes 5#64 nvDefEqT nvDefEqS).At nvDefEqTc`, decrementing `fuel: 5→4`,
updating & restoring `pair[0..1]`, and returning `2#32` (`LK_LBOOL_UNDEF`)! -/
theorem nv_defeq_lazy_delta_unknown_concrete :
    Func.wp (Env.ofModuleRec lkTcDefEqExtRecMod (lkTcDefEqExtRecEnv nvDefEqΓ) nvDefEqΓ)
      lk_tc_lazy_delta_reduction.body (nvDefEqTc, nvDefEqPair, ())
      ((nvDefEqMemBytes 5#64 nvDefEqT nvDefEqS).At nvDefEqTc)
      (fun (r, ()) m' => r = 2#32 ∧ nvDefEqHeap 0#64 4#64 nvDefEqT nvDefEqS m')
      (fun _ _ _ _ => False) := by
  have hm := nv_defeq_mem_realize 5#64 nvDefEqT nvDefEqS
  have hmem : lk_tc_lazy_delta_reduction ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  have hmemR : lean__tc_lazy_delta_reduction ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  have hmemS : lean__tc_lazy_delta_reduction_step ∈ lkTcDefEqExtRecMod.fns := by
    simp [lkTcDefEqExtRecMod, lkTcDefEqExtFns]
  have hdecN : ∀ (n : Nat) (m' : Mem 64) (P : Mem 64 → Prop), P m' →
      cDec1N (fun f as bs xs m Q X =>
        ((f, as, bs) ∈ lkTcDefEqExtRecMod.fns.map Fn.sig ∧
          lkTcDefEqExtRecEnv nvDefEqΓ 1 f as bs xs m Q X) ∨
        ((f, as, bs) ∈ lkTcDefEqExtRecMod.externs.map Extern.sig ∧ nvDefEqΓ f as bs xs m Q X))
        nvDefEqRt n P m' := by
    intro n; induction n with
    | zero => intro m' P hp; exact hp
    | succ n ih =>
      intro m' P hp
      refine ⟨fun _ m'' => m'' = m', Or.inr ⟨by decide, rfl⟩, ?_⟩
      rintro _ _ hm'; rw [hm']; exact ih m' P hp
  have hdecN2 : ∀ (n : Nat) (m' : Mem 64) (P : Mem 64 → Prop), P m' →
      cDec1N (fun f as bs xs m Q X =>
        ((f, as, bs) ∈ lkTcDefEqExtRecMod.fns.map Fn.sig ∧
          lkTcDefEqExtRecEnv nvDefEqΓ 2 f as bs xs m Q X) ∨
        ((f, as, bs) ∈ lkTcDefEqExtRecMod.externs.map Extern.sig ∧ nvDefEqΓ f as bs xs m Q X))
        nvDefEqRt n P m' := by
    intro n; induction n with
    | zero => intro m' P hp; exact hp
    | succ n ih =>
      intro m' P hp
      refine ⟨fun _ m'' => m'' = m', Or.inr ⟨by decide, rfl⟩, ?_⟩
      rintro _ _ hm'; rw [hm']; exact ih m' P hp
  have hdecN0 : ∀ (n : Nat) (m' : Mem 64) (P : Mem 64 → Prop), P m' →
      cDec1N (fun f as bs xs m Q X =>
        ((f, as, bs) ∈ lkTcDefEqExtRecMod.fns.map Fn.sig ∧
          lkTcDefEqExtRecEnv nvDefEqΓ 0 f as bs xs m Q X) ∨
        ((f, as, bs) ∈ lkTcDefEqExtRecMod.externs.map Extern.sig ∧ nvDefEqΓ f as bs xs m Q X))
        nvDefEqRt n P m' := by
    intro n; induction n with
    | zero => intro m' P hp; exact hp
    | succ n ih =>
      intro m' P hp
      refine ⟨fun _ m'' => m'' = m', Or.inr ⟨by decide, rfl⟩, ?_⟩
      rintro _ _ hm'; rw [hm']; exact ih m' P hp
  refine lkTcDefEqExtRecMod_sound_rec nvDefEqΓ lk_tc_lazy_delta_reduction hmem _ _ _ _
    (Or.inl ⟨List.mem_map_of_mem hmem, 3, ?_⟩)
  refine ⟨nvDefEqSt, _, by unfold nvDefEqHeap at hm; fperm hm,
    nvDefEqRt, _, by unfold nvDefEqHeap at hm; fperm hm,
    nvDefEqT, nvDefEqS, _, by unfold nvDefEqHeap at hm; fperm hm, fun m1 hm1 => ?_⟩
  refine ⟨fun res m' => res = (nvDefEqT, nvDefEqS, 2#32, 0#32, ()) ∧
      nvDefEqHeap 0#64 4#64 1#64 1#64 m',
    Or.inl ⟨List.mem_map_of_mem hmemR, 1, ?_⟩, ?_⟩
  · refine ⟨5#64, _, by fperm hm1, ?_⟩
    rw [ite_eq_right (by decide : (5#64 : BitVec 64) ≠ 0#64)]; intro m2 hm2
    have hm2h : nvDefEqHeap 0#64 4#64 1#64 1#64 m2 := by unfold nvDefEqHeap; fperm hm2
    refine ⟨fun r m' => r = (true, 2#32, 0#32, ()) ∧ m' = m2,
      Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨ok, rOff, err, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']; dsimp only
    rw [ite_eq_right (by decide : ¬ (true = false)),
      ite_eq_right (by decide : ¬ ((2#32 : BitVec 32) ≠ 2#32))]
    refine ⟨fun r m' => r = (0#32, ()) ∧ m' = m2, Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨hfa, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨fun r m' => r = (0#32, ()) ∧ m' = m2, Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨hfb, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    refine ⟨fun r m' => r = (0#64, ()) ∧ m' = m2, Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨tv, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']; dsimp only [mAdoptTcOptRes]
    refine ⟨0#32, _, by unfold nvDefEqHeap at hm2h; fperm hm2h, ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32)), ite_eq_left rfl]
    refine ⟨fun r m' => r = (0#64, ()) ∧ m' = m2, Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨sv, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']; dsimp only [mAdoptTcOptRes]
    refine ⟨0#32, _, by unfold nvDefEqHeap at hm2h; fperm hm2h, ?_⟩; dsimp only
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32)), ite_eq_left rfl]
    refine ⟨fun res m' => res = (nvDefEqT, nvDefEqS, 1#32, 0#32, ()) ∧ m' = m2,
      Or.inl ⟨List.mem_map_of_mem hmemS, ?_⟩, ?_⟩
    · refine ⟨nvDefEqSt, _, by unfold nvDefEqHeap at hm2h; fperm hm2h,
        nvDefEqPool, _, by unfold nvDefEqHeap at hm2h; fperm hm2h, ?_⟩
      refine ⟨fun r m' => r = (0#64, ()) ∧ m' = m2, Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨dt, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']
      refine ⟨fun r m' => r = (0#64, ()) ∧ m' = m2, Or.inr ⟨by decide, ⟨rfl, rfl⟩⟩, ?_⟩
      rintro ⟨ds, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']; dsimp only
      rw [ite_eq_left ⟨rfl, rfl⟩]; exact hdecN0 4 m2 _ ⟨rfl, rfl⟩
    · rintro ⟨a', b', st, err, ⟨⟩⟩ _ ⟨heq, hm'⟩; cases heq; rw [hm']
      refine hdecN 4 m2 _ ?_; dsimp only
      rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32)), ite_eq_left rfl]
      exact hdecN 4 m2 _ (hdecN 2 m2 _ ⟨rfl, hm2h⟩)
  · rintro ⟨a1, b1, st, err, ⟨⟩⟩ m' ⟨heq, hm'⟩; cases heq
    refine hdecN2 4 m' _ ⟨1#64, 1#64, _, by unfold nvDefEqHeap at hm'; fperm hm', fun m3 hm3 => ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))]
    exact hdecN2 6 m3 _ ⟨rfl, by unfold nvDefEqHeap; fperm hm3⟩

end

private theorem lkTcDefEqWp3_std3_bundle : True := by
  let _ := @wp_tcErrCode_grp; let _ := @wp_tcUnfoldWhnfCore_grp
  let _ := @wp_tcPsetContains_grp; let _ := @wp_tcPsetInsert_grp
  let _ := @wp_tcLevelListEquiv_grp; let _ := @wp_tcIsPropCall_grp
  let _ := @wp_nameEq_grp; let _ := @wp_scopedRecDepth_grp
  let _ := @lean__tc_lazy_delta_reduction_step_wp; let _ := @lk_tc_lazy_delta_reduction_step_wp
  let _ := @lean__tc_lazy_delta_reduction_wp; let _ := @lk_tc_lazy_delta_reduction_wp
  let _ := @lean__tc_lazy_delta_proj_reduction_wp; let _ := @lk_tc_lazy_delta_proj_reduction_wp
  let _ := @lean__tc_is_unit_like_wp; let _ := @lk_tc_is_unit_like_wp
  let _ := @lean__tc_is_def_eq_core_wp; let _ := @lk_tc_is_def_eq_core_wp
  let _ := @lkTcDefEqExtRecMod_checkCyclic; let _ := @lkTcDefEqExtRecMod_fns_wf
  let _ := @lkTcDefEqExtFns_step_wp; let _ := @lkTcDefEqExtRecMod_moduleRecOk
  let _ := @lkTcDefEqExtRecMod_sound_rec; let _ := @lkTcDefEqExtRecMod_sound_rec_unfold
  let _ := @lkTcDefEqWpCert; let _ := @nv_defeq_mem_realize
  let _ := @nv_defeq_app_nonapp_concrete; let _ := @nv_defeq_core_quick_true_concrete
  let _ := @nv_defeq_lazy_delta_unknown_concrete
  trivial

#assert_std3 lkTcDefEqWp3_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
