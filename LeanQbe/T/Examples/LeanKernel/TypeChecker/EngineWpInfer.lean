/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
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
# Remaining `Infer.lean` `c0++1` FrameCalc WP Proofs (`10` fns → `22/22 = 100%` of `Infer.lean`)

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `C191`-clean) FrameCalc V2.10 `Func.wp Γ` verification closing ALL remaining
`10` functions of `TypeChecker/Infer.lean` (`5` `namespace lean` implementations + `5` pinned
`extern "C"` C-ABI wrappers):
1. `lean__tc_infer_lambda` + `lk_tc_infer_lambda`
2. `lean__tc_infer_pi` + `lk_tc_infer_pi`
3. `lean__tc_infer_app` + `lk_tc_infer_app`
4. `lean__tc_infer_let` + `lk_tc_infer_let`
5. `lean__tc_infer_proj` (including `WT27` `P1-03` lparams arity check) + `lk_tc_infer_proj`
6. Composable `lkTcInferRemStepEnv` (`10` fns) & `lkTcInferAllStepEnv` (`22/22` fns of
   `Infer.lean`), concrete finite-`Mem 64` non-vacuity witnesses (`nv_*`), and `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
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
    throwError "TypeChecker.EngineWpInfer leaked forbidden imports: {bad.toList}"

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

public section

/-! ## 1. Reusable `Infer` CPS Combinators (`ScopedLctxCtx`, `ScopedObjVec`, `ScopedEagerReduce`) -/

abbrev inferT5i : List Ty := [i64, i64, i64, i64, i64, i32]
abbrev inferT6 : List Ty := [i64, i64, i64, i64, i64, i64]
abbrev inferT7 : List Ty := [i64, i64, i64, i64, i64, i64, i64]
abbrev inferT3i : List Ty := [i64, i64, i64, i32]

/-- Overwrite 32-bit cell at `a` with `v`. -/
@[expose] def inferWr32 (a : BitVec 64) (v : BitVec 32) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 32) (R : Mem 64 → Prop),
    (cell (t := i32) a old ⋆ R) m ∧ ∀ m', (cell (t := i32) a v ⋆ R) m' → k m'

/-- Read-modify-write 32-bit cell at `a` via `f`, passing old value to `k`. -/
@[expose] def inferUpd32 (a : BitVec 64) (f : BitVec 32 → BitVec 32)
    (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 32) (R : Mem 64 → Prop),
    (cell (t := i32) a old ⋆ R) m ∧ ∀ m', (cell (t := i32) a (f old) ⋆ R) m' → k old m'

/-- `ScopedLctxCtx(&tc->lctx)` entry: reads `(head, num_indices)` and `lk_inc(head)`. -/
@[expose] def inferLctxSave (Γc : Env) (tc : BitVec 64)
    (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 (tc + 8#64) (fun sh => mRd64 (tc + 16#64) (fun sn => cInc Γc sh (k sh sn))) m

/-- `~ScopedLctxCtx()` exit: restores `(head, num_indices)` and `lk_dec(rt, cur)`. -/
@[expose] def inferLctxRestore (Γc : Env) (rt tc sh sn : BitVec 64)
    (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (cur oldN : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R) m ∧
    ∀ m', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m' → cDec Γc rt cur k m'

/-- `ScopedObjVec::push_owned(o)` on SROA state `(data, sz, cap)`. -/
@[expose] def inferObjVecPush (Γc : Env) (rt data sz cap o : BitVec 64)
    (onFail : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  let store (d c : BitVec 64) (m' : Mem 64) : Prop :=
    mWr64 (d + sz * 8#64) o (onOk d (sz + 1#64) c) m'
  if sz = cap then
    let want := sz + 1#64
    if want.ule cap = true then store data cap m
    else cCall1 Γc "lk_tc_vec_next_cap" t2 i64 (cap, want, ()) (fun ncap m1 =>
      if ncap = 0#64 then cDec Γc rt o (onFail data sz cap) m1
      else cCall1 Γc "lk_tc_u64_vec_alloc" t3 i64 (rt, data, ncap, ()) (fun raw m2 =>
        if raw = 0#64 then cDec Γc rt o (onFail data sz cap) m2
        else store raw ncap m2) m1) m
  else store data cap m

/-- `lean::tc_find_cinfo(tc, nm)`: `0#64` if `tc->st->env == nullptr`, else `lk_env_find_rt`. -/
@[expose] def inferTcFindCinfo (Γc : Env) (tc nm : BitVec 64)
    (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 (st + 16#64) (fun env m0 =>
    if env ≠ 0#64 then
      mRd64 st (fun rt2 => mRd64 (st + 8#64) (fun pool2 =>
        cCall1 Γc "lk_env_find_rt" t4 i64 (rt2, pool2, env, nm, ()) k)) m0
    else k 0#64 m0)) m

/-- `bname::eq(pool, other)` (`a == b || lk_name_eq(pool, a, b) != 0`). -/
@[expose] def inferNameEq (Γc : Env) (pool a b : BitVec 64)
    (k : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if a = b then k true m
  else cCall1 Γc "lk_name_eq" t3 i32 (pool, a, b, ()) (fun r => k (decide (r ≠ 0#32))) m

/-- `lean::tc_is_def_eq_call(tc, t, s)`: calls `lk_tc_is_def_eq`, checks `LK_TC_ERR (2)`. -/
@[expose] def inferIsDefEqCall (Γc : Env) (tc t s : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_is_def_eq" t3 i32 (tc, t, s, ()) (fun r m1 =>
    if r = 2#32 then mTcErrCode Γc tc 13#32 onErr m1
    else onOk (decide (r = 1#32)) m1) m

/-- `lean::tc_lctx_mk_pi_call(tc, num, fvars, body, remDead)`. -/
@[expose] def inferLctxMkPi (Γc : Env) (rt tc num fvars body : BitVec 64) (remDead : BitVec 32)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_lctx_mk_pi" inferT5i i64 (rt, tc + 8#64, num, fvars, body, remDead, ())
    (fun res m1 =>
      if res = 0#64 then
        cCall1 Γc "lk_lctx_validate_fvars" t3 i32 (tc + 8#64, num, fvars, ()) (fun okV m2 =>
          if okV = 0#32 then mTcFail Γc tc 13#32 body 0#64 0#64 onErr m2
          else mTcFailOom Γc tc onErr m2) m1
      else onOk res m1) m

/-- `lean::tc_whnf_call(tc, e)`. -/
@[expose] def inferWhnfCall (Γc : Env) (rt tc e : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_whnf" t2 i64 (tc, e, ()) (fun raw => mAdoptTcRes Γc rt tc raw onErr onOk) m

/-- `lean::tc_ensure_sort_core_call(tc, e, s)`. -/
@[expose] def inferEnsureSortCall (Γc : Env) (rt tc e s : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_ensure_sort_core" t3 i64 (tc, e, s, ())
    (fun raw => mAdoptTcRes Γc rt tc raw onErr onOk) m

/-- `lean::tc_ensure_pi_core_call(tc, e, s)`. -/
@[expose] def inferEnsurePiCall (Γc : Env) (rt tc e s : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_ensure_pi_core" t3 i64 (tc, e, s, ())
    (fun raw => mAdoptTcRes Γc rt tc raw onErr onOk) m

/-! ## 2. `infer_lambda` CPS Spec (`2` fns) -/

/-- Fuel-bounded `while (e.is_lambda())` loop of `lean__tc_infer_lambda`. -/
@[expose] def leanTcInferLambdaLoop (Γc : Env) (rt tc st sh sn : BitVec 64) (io : Bool)
    (Q : Post tExpE) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, e, fd, fs, fc, m =>
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m'
    cTag Γc e (fun tag m1 =>
      if tag = 6#32 then
        cGet Γc e 1#32 (fun dom =>
        cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, dom, fs, fd, ()) (fun dRaw =>
          mAdoptExpr Γc tc dRaw (fun ec => clean fd fs (false, 0#64, ec, ())) (fun d m2 =>
            let afterChk (m3 : Mem 64) : Prop :=
              cGet Γc e 0#32 (fun bn =>
              cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ()) (fun bi =>
              cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
                (rt, tc + 8#64, st + 24#64, bn, d, bi, ()) (fun fvRaw =>
                  mAdoptExpr Γc tc fvRaw
                    (fun ec => cDec Γc rt d (clean fd fs (false, 0#64, ec, ())))
                    (fun fv =>
                      inferObjVecPush Γc rt fd fs fc fv
                        (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                          cDec Γc rt d (clean d' s' (false, 0#64, ec, ())))))
                        (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                          cDec Γc rt d
                            (leanTcInferLambdaLoop Γc rt tc st sh sn io Q n eb d' s' c')))))))) m3
            if io = false then
              cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, d, false, ())
                (fun (okDt, dt, errDt, ()) m3 =>
                  if okDt = false then cDec Γc rt d (clean fd fs (false, 0#64, errDt, ())) m3
                  else inferEnsureSortCall Γc rt tc dt d
                    (fun ec => cDec Γc rt dt (cDec Γc rt d (clean fd fs (false, 0#64, ec, ()))))
                    (fun ds => cDec Γc rt ds (cDec Γc rt dt afterChk)) m3) m2
            else afterChk m2))) m1
      else
        cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, e, fs, fd, ()) (fun bRaw =>
          mAdoptExpr Γc tc bRaw (fun ec => clean fd fs (false, 0#64, ec, ())) (fun body =>
            cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
              (fun (okR0, r0, errR0, ()) m2 =>
                if okR0 = false then cDec Γc rt body (clean fd fs (false, 0#64, errR0, ())) m2
                else cCall1 Γc "lk_expr_cheap_beta_reduce" t2 i64 (rt, r0, ()) (fun r1Raw =>
                  mAdoptExpr Γc tc r1Raw
                    (fun ec => cDec Γc rt r0 (cDec Γc rt body (clean fd fs (false, 0#64, ec, ()))))
                    (fun r1 => inferLctxMkPi Γc rt tc fs fd r1 0#32
                      (fun ec => cDec Γc rt r1 (cDec Γc rt r0
                        (cDec Γc rt body (clean fd fs (false, 0#64, ec, ())))))
                      (fun res => cDec Γc rt r1 (cDec Γc rt r0
                        (cDec Γc rt body (clean fd fs (true, res, 0#32, ()))))))) m2))) m1) m

@[expose] def leanTcInferLambdaSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e0, io, ()) m Q _ =>
    mRd64 tc (fun st =>
    inferLctxSave Γc tc (fun sh sn m0 =>
      ∃ n : Nat, leanTcInferLambdaLoop Γc rt tc st sh sn io Q n e0 0#64 0#64 0#64 m0)) m

@[expose] def lkTcInferLambdaSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e0, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_lambda" t3b tc (fun rt => (rt, tc, e0, decide (io ≠ 0#32), ()))

/-! ## 3. `infer_pi` CPS Spec (`2` fns) -/

/-- Fuel-bounded reverse `imax` folding loop of `lean__tc_infer_pi`. -/
@[expose] def leanTcInferPiImaxLoop (Γc : Env) (rt tc st ud : BitVec 64)
    (onDone : BitVec 64 → Mem 64 → Prop) (onErr : BitVec 64 → BitVec 32 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, i, rLvl, m =>
    if (0#64 : BitVec 64).ult i = true then
      let i' := i - 1#64
      mRd64 (st + 8#64) (fun pool =>
      mRd64 (ud + i' * 8#64) (fun ui =>
      cCall1 Γc "lk_level_mk_imax" t4 i64 (rt, pool, ui, rLvl, ()) (fun nxtRaw =>
        mAdoptExpr Γc tc nxtRaw (onErr rLvl) (fun nxt =>
          cDec Γc rt rLvl (leanTcInferPiImaxLoop Γc rt tc st ud onDone onErr n i' nxt))))) m
    else onDone rLvl m

/-- Fuel-bounded `while (e.is_pi())` loop of `lean__tc_infer_pi`. -/
@[expose] def leanTcInferPiLoop (Γc : Env) (rt tc st sh sn : BitVec 64) (io : Bool)
    (Q : Post tExpE) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _, _, _, _, _, _ => False
  | n + 1, e, fd, fs, fc, ud, usz, uc, m =>
    let clean (u1 s1 f1 sf1 : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
          (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))) m'
    cTag Γc e (fun tag m1 =>
      if tag = 7#32 then
        cGet Γc e 1#32 (fun dom =>
        cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, dom, fs, fd, ()) (fun dRaw =>
          mAdoptExpr Γc tc dRaw (fun ec => clean ud usz fd fs (false, 0#64, ec, ())) (fun d =>
            cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, d, io, ())
              (fun (okDt, dt, errDt, ()) m2 =>
                if okDt = false then cDec Γc rt d (clean ud usz fd fs (false, 0#64, errDt, ())) m2
                else inferEnsureSortCall Γc rt tc dt d
                  (fun ec => cDec Γc rt dt (cDec Γc rt d
                    (clean ud usz fd fs (false, 0#64, ec, ()))))
                  (fun s1 => cGet Γc s1 0#32 (fun u => cInc Γc u (
                    inferObjVecPush Γc rt ud usz uc u
                      (fun ud' us' _ => mTcFailOom Γc tc (fun ec =>
                        cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt d
                          (clean ud' us' fd fs (false, 0#64, ec, ()))))))
                      (fun ud' us' uc' =>
                        cGet Γc e 0#32 (fun bn =>
                        cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ()) (fun bi =>
                        cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
                          (rt, tc + 8#64, st + 24#64, bn, d, bi, ()) (fun fvRaw =>
                            mAdoptExpr Γc tc fvRaw
                              (fun ec => cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt d
                                (clean ud' us' fd fs (false, 0#64, ec, ())))))
                              (fun fv =>
                                inferObjVecPush Γc rt fd fs fc fv
                                  (fun fd' fs' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                                    cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt d
                                      (clean ud' us' fd' fs' (false, 0#64, ec, ())))))))
                                  (fun fd' fs' fc' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                                    cDec Γc rt s1 (cDec Γc rt dt (cDec Γc rt d
                                      (leanTcInferPiLoop Γc rt tc st sh sn io Q n
                                        eb fd' fs' fc' ud' us' uc')))))))))))))) m2)))) m1
      else
        cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, e, fs, fd, ()) (fun bRaw =>
          mAdoptExpr Γc tc bRaw (fun ec => clean ud usz fd fs (false, 0#64, ec, ())) (fun body =>
            cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
              (fun (okBt, bt, errBt, ()) m2 =>
                if okBt = false then
                  cDec Γc rt body (clean ud usz fd fs (false, 0#64, errBt, ())) m2
                else inferEnsureSortCall Γc rt tc bt body
                  (fun ec => cDec Γc rt bt (cDec Γc rt body
                    (clean ud usz fd fs (false, 0#64, ec, ()))))
                  (fun s => cGet Γc s 0#32 (fun sl => cInc Γc sl (fun m3 =>
                    let cleanTail (rl : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
                      cDec Γc rt rl (cDec Γc rt s (cDec Γc rt bt (cDec Γc rt body
                        (clean ud usz fd fs res)))) m'
                    ∃ k : Nat, leanTcInferPiImaxLoop Γc rt tc st ud
                      (fun rLvl => cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, rLvl, ()) (fun resRaw =>
                        mAdoptExpr Γc tc resRaw
                          (fun ec => cleanTail 1#64 (false, 0#64, ec, ()))
                          (fun res => cleanTail 1#64 (true, res, 0#32, ()))))
                      (fun rLvl ec => cleanTail rLvl (false, 0#64, ec, ()))
                        k fs sl m3))) m2))) m1) m

@[expose] def leanTcInferPiSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e0, io, ()) m Q _ =>
    mRd64 tc (fun st =>
    inferLctxSave Γc tc (fun sh sn m0 =>
      ∃ n : Nat, leanTcInferPiLoop Γc rt tc st sh sn io Q n
        e0 0#64 0#64 0#64 0#64 0#64 0#64 m0)) m

@[expose] def lkTcInferPiSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e0, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_pi" t3b tc (fun rt => (rt, tc, e0, decide (io ≠ 0#32), ()))

/-! ## 4. `infer_app` CPS Spec (`2` fns) -/

/-- Fuel-bounded `while (i < nargs)` spine traversal loop of `lean__tc_infer_app` (`infer_only`). -/
@[expose] def leanTcInferAppLoop (Γc : Env) (rt tc e data nargs : BitVec 64) (Q : Post tExpE) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _, _ => False
  | n + 1, i, j, fType, m =>
    let clean (ft : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cDec Γc rt ft (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'')) m'
    if i.ult nargs = true then
      cTag Γc fType (fun tag m1 =>
        if tag = 7#32 then
          cGet Γc fType 2#32 (fun b =>
            cInc Γc b (cDec Γc rt fType
              (leanTcInferAppLoop Γc rt tc e data nargs Q n (i + 1#64) j b))) m1
        else
          cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, fType, i - j, data + j * 8#64, ())
            (fun instRaw =>
              mAdoptExpr Γc tc instRaw (fun ec => clean fType (false, 0#64, ec, ())) (fun inst =>
                cDec Γc rt fType (inferEnsurePiCall Γc rt tc inst e
                  (fun ec => clean inst (false, 0#64, ec, ()))
                  (fun pi => cDec Γc rt inst (cGet Γc pi 2#32 (fun b =>
                    cInc Γc b (cDec Γc rt pi
                      (leanTcInferAppLoop Γc rt tc e data nargs Q n (i + 1#64) i b)))))))) m1) m
    else
      cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, fType, nargs - j, data + j * 8#64, ())
        (fun resRaw =>
          mAdoptExpr Γc tc resRaw
            (fun ec => clean fType (false, 0#64, ec, ()))
            (fun res => clean fType (true, res, 0#32, ()))) m

@[expose] def leanTcInferAppSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e, io, ()) m Q _ =>
    if io = false then
      cGet Γc e 0#32 (fun fn =>
      cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, fn, false, ())
        (fun (ok0, ft0, err0, ()) m1 =>
          if ok0 = false then Q (false, 0#64, err0, ()) m1
          else inferEnsurePiCall Γc rt tc ft0 e
            (fun ec => cDec Γc rt ft0 (fun m' => Q (false, 0#64, ec, ()) m'))
            (fun fType =>
              cGet Γc e 1#32 (fun arg =>
              cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, arg, false, ())
                (fun (okA, aType, errA, ()) m2 =>
                  if okA = false then
                    cDec Γc rt fType (cDec Γc rt ft0 (fun m' => Q (false, 0#64, errA, ()) m')) m2
                  else
                    let dec3 (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
                      cDec Γc rt aType (cDec Γc rt fType (cDec Γc rt ft0 (fun m'' => Q res m''))) m'
                    let afterEq (eq : Bool) (m3 : Mem 64) : Prop :=
                      if eq = false then
                        mTcFail Γc tc 10#32 e aType 0#64 (fun ec => dec3 (false, 0#64, ec, ())) m3
                      else cGet Γc fType 2#32 (fun fb =>
                        cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, fb, arg, ()) (fun resRaw =>
                          mAdoptExpr Γc tc resRaw
                            (fun ec => dec3 (false, 0#64, ec, ()))
                            (fun res => dec3 (true, res, 0#32, ())))) m3
                    cGet Γc fType 1#32 (fun dType =>
                    cCall1 Γc "lk_tc_is_eager_reduce" t1 i32 (arg, ()) (fun er m3 =>
                      if er ≠ 0#32 then
                        inferUpd32 (tc + 36#64) (fun _ => 1#32) (fun prevEr =>
                          inferIsDefEqCall Γc tc aType dType
                            (fun ec => inferWr32 (tc + 36#64) prevEr (dec3 (false, 0#64, ec, ())))
                            (fun eq => inferWr32 (tc + 36#64) prevEr (afterEq eq))) m3
                      else
                        inferIsDefEqCall Γc tc aType dType
                          (fun ec => dec3 (false, 0#64, ec, ())) afterEq m3)) m2))) m1)) m
    else
      collectAppArgsSpec Γc rt e (fun data nargs fRaw m1 =>
        let freeRet (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
          cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'') m'
        if fRaw = 0#64 then mTcFailOom Γc tc (fun ec => freeRet (false, 0#64, ec, ())) m1
        else cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, fRaw, true, ())
          (fun (okF, fType, errF, ()) m2 =>
            if okF = false then freeRet (false, 0#64, errF, ()) m2
            else ∃ n : Nat, leanTcInferAppLoop Γc rt tc e data nargs Q n 0#64 0#64 fType m2) m1) m

@[expose] def lkTcInferAppSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_app" t3b tc (fun rt => (rt, tc, e, decide (io ≠ 0#32), ()))

/-! ## 5. `infer_let` CPS Spec (`2` fns) -/

/-- Fuel-bounded `while (e.is_let())` loop of `lean__tc_infer_let`. -/
@[expose] def leanTcInferLetLoop (Γc : Env) (rt tc st sh sn : BitVec 64) (io : Bool)
    (Q : Post tExpE) : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, e, fd, fs, fc, m =>
    let clean (d s : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d, s, ())
        (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m'')) m'
    cTag Γc e (fun tag m1 =>
      if tag = 8#32 then
        cGet Γc e 1#32 (fun lTy =>
        cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, lTy, fs, fd, ()) (fun tyRaw =>
          mAdoptExpr Γc tc tyRaw (fun ec => clean fd fs (false, 0#64, ec, ())) (fun ty =>
            cGet Γc e 2#32 (fun lVal =>
            cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, lVal, fs, fd, ()) (fun valRaw =>
              mAdoptExpr Γc tc valRaw (fun ec => cDec Γc rt ty (clean fd fs (false, 0#64, ec, ())))
                (fun val m2 =>
                  let afterChk (m3 : Mem 64) : Prop :=
                    cGet Γc e 0#32 (fun ln =>
                    cCall1 Γc "lk_lctx_mk_ldecl_fresh" inferT6 i64
                      (rt, tc + 8#64, st + 24#64, ln, ty, val, ()) (fun fvRaw =>
                        mAdoptExpr Γc tc fvRaw
                          (fun ec => cDec Γc rt val (cDec Γc rt ty
                            (clean fd fs (false, 0#64, ec, ()))))
                          (fun fv =>
                            inferObjVecPush Γc rt fd fs fc fv
                              (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                                cDec Γc rt val (cDec Γc rt ty
                                  (clean d' s' (false, 0#64, ec, ()))))))
                              (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 3#32 (fun eb =>
                                cDec Γc rt val (cDec Γc rt ty
                                  (leanTcInferLetLoop Γc rt tc st sh sn io Q n
                                    eb d' s' c')))))))) m3
                  if io = false then
                    cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, ty, false, ())
                      (fun (okTt, tt, errTt, ()) m3 =>
                        if okTt = false then
                          cDec Γc rt val (cDec Γc rt ty (clean fd fs (false, 0#64, errTt, ()))) m3
                        else inferEnsureSortCall Γc rt tc tt ty
                          (fun ec => cDec Γc rt tt (cDec Γc rt val (cDec Γc rt ty
                            (clean fd fs (false, 0#64, ec, ())))))
                          (fun ts =>
                            cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, val, false, ())
                              (fun (okVt, vt, errVt, ()) m4 =>
                                if okVt = false then
                                  cDec Γc rt ts (cDec Γc rt tt (cDec Γc rt val (cDec Γc rt ty
                                    (clean fd fs (false, 0#64, errVt, ()))))) m4
                                else inferIsDefEqCall Γc tc vt ty
                                  (fun ec => cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt
                                    (cDec Γc rt val (cDec Γc rt ty
                                      (clean fd fs (false, 0#64, ec, ())))))))
                                  (fun eq m5 =>
                                    if eq = false then
                                      cGet Γc e 0#32 (fun ln =>
                                        mTcFail Γc tc 8#32 vt ty ln (fun ec =>
                                          cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt
                                            (cDec Γc rt val (cDec Γc rt ty
                                              (clean fd fs (false, 0#64, ec, ())))))))) m5
                                    else cDec Γc rt vt (cDec Γc rt ts (cDec Γc rt tt afterChk)) m5)
                                  m4)) m3) m2
                  else afterChk m2)))))) m1
      else
        cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, e, fs, fd, ()) (fun bRaw =>
          mAdoptExpr Γc tc bRaw (fun ec => clean fd fs (false, 0#64, ec, ())) (fun body =>
            cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, body, io, ())
              (fun (okR0, r0, errR0, ()) m2 =>
                if okR0 = false then cDec Γc rt body (clean fd fs (false, 0#64, errR0, ())) m2
                else cCall1 Γc "lk_expr_cheap_beta_reduce" t2 i64 (rt, r0, ()) (fun r1Raw =>
                  mAdoptExpr Γc tc r1Raw
                    (fun ec => cDec Γc rt r0 (cDec Γc rt body (clean fd fs (false, 0#64, ec, ()))))
                    (fun r1 => inferLctxMkPi Γc rt tc fs fd r1 1#32
                      (fun ec => cDec Γc rt r1 (cDec Γc rt r0
                        (cDec Γc rt body (clean fd fs (false, 0#64, ec, ())))))
                      (fun res => cDec Γc rt r1 (cDec Γc rt r0
                        (cDec Γc rt body (clean fd fs (true, res, 0#32, ()))))))) m2))) m1) m

@[expose] def leanTcInferLetSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e0, io, ()) m Q _ =>
    mRd64 tc (fun st =>
    inferLctxSave Γc tc (fun sh sn m0 =>
      ∃ n : Nat, leanTcInferLetLoop Γc rt tc st sh sn io Q n e0 0#64 0#64 0#64 m0)) m

@[expose] def lkTcInferLetSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e0, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_let" t3b tc (fun rt => (rt, tc, e0, decide (io ≠ 0#32), ()))

/-! ## 6. `infer_proj` CPS Spec (`2` fns, including `WT27` `P1-03` lparams arity check) -/

/-- Second loop (`while (i < idx)`) + final `whnf`/`is_pi`/`binding_domain` of `infer_proj`. -/
@[expose] def leanTcInferProjFieldsLoop (Γc : Env) (rt tc e sname pe idx : BitVec 64)
    (cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, i, r, m =>
    if i.ult idx = true then
      inferWhnfCall Γc rt tc r (fun ec => cleanR r (false, 0#64, ec, ())) (fun wr =>
        cDec Γc rt r (cTag Γc wr (fun wt m1 =>
          if wt ≠ 7#32 then
            mTcFail Γc tc 11#32 e 0#64 sname (fun ec => cleanR wr (false, 0#64, ec, ())) m1
          else cGet Γc wr 2#32 (fun body =>
            cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (body, ()) (fun hlb m2 =>
              if hlb ≠ 0#32 then
                cInc Γc sname (cCall1 Γc "lk_box" t1 i64 (i, ()) (fun bi =>
                  cInc Γc pe (cCall1 Γc "lk_expr_mk_proj" t4 i64 (rt, sname, bi, pe, ())
                    (fun prRaw =>
                      mAdoptExpr Γc tc prRaw (fun ec => cleanR wr (false, 0#64, ec, ()))
                        (fun pr => cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, pr, ())
                          (fun nxtRaw =>
                            mAdoptExpr Γc tc nxtRaw
                              (fun ec => cDec Γc rt pr (cleanR wr (false, 0#64, ec, ())))
                              (fun nxt => cDec Γc rt wr (cDec Γc rt pr
                                (leanTcInferProjFieldsLoop Γc rt tc e sname pe idx
                                  cleanR n (i + 1#64) nxt))))))))) m2
              else cInc Γc body (cDec Γc rt wr
                (leanTcInferProjFieldsLoop Γc rt tc e sname pe idx cleanR n (i + 1#64) body)) m2))
          m1))) m
    else
      inferWhnfCall Γc rt tc r (fun ec => cleanR r (false, 0#64, ec, ())) (fun wr =>
        cDec Γc rt r (cTag Γc wr (fun wt m1 =>
          if wt ≠ 7#32 then
            mTcFail Γc tc 11#32 e 0#64 sname (fun ec => cleanR wr (false, 0#64, ec, ())) m1
          else cGet Γc wr 1#32 (fun dom =>
            cInc Γc dom (cleanR wr (true, dom, 0#32, ()))) m1))) m

/-- First loop (`while (i < nparams)`) instantiating inductive parameters in `infer_proj`. -/
@[expose] def leanTcInferProjParamsLoop (Γc : Env) (rt tc e sname pe data nparams idx : BitVec 64)
    (cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, i, r, m =>
    if i.ult nparams = true then
      inferWhnfCall Γc rt tc r (fun ec => cleanR r (false, 0#64, ec, ())) (fun wr =>
        cDec Γc rt r (cTag Γc wr (fun wt m1 =>
          if wt ≠ 7#32 then
            mTcFail Γc tc 11#32 e 0#64 sname (fun ec => cleanR wr (false, 0#64, ec, ())) m1
          else cGet Γc wr 2#32 (fun body =>
            mRd64 (data + i * 8#64) (fun ai =>
              cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, ai, ()) (fun nxtRaw =>
                mAdoptExpr Γc tc nxtRaw (fun ec => cleanR wr (false, 0#64, ec, ()))
                  (fun nxt => cDec Γc rt wr
                    (leanTcInferProjParamsLoop Γc rt tc e sname pe data nparams idx
                      cleanR n (i + 1#64) nxt))))) m1))) m
    else ∃ k : Nat, leanTcInferProjFieldsLoop Γc rt tc e sname pe idx cleanR k 0#64 r m

/-- Continuation of `lean__tc_infer_proj` after `args.collect_app_args(type)` gives `(data,sz,ind)`.
Includes `WT27` `P1-03` (`c_info.lparams().length() != ind.const_levels().length()`). -/
@[expose] def leanTcInferProjAfterArgs (Γc : Env)
    (rt tc pool e sname pe ty0 type idx data sz ind : BitVec 64) (Q : Post tExpE)
    (m1 : Mem 64) : Prop :=
  let clean (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
      (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q res m''))) m'
  let invProj (m' : Mem 64) : Prop :=
    mTcFail Γc tc 11#32 e 0#64 sname (fun ec => clean (false, 0#64, ec, ())) m'
  if ind = 0#64 then mTcFailOom Γc tc (fun ec => clean (false, 0#64, ec, ())) m1
  else cTag Γc ind (fun it m2 =>
    if it ≠ 4#32 then invProj m2
    else cGet Γc ind 0#32 (fun indNm =>
      inferNameEq Γc pool indNm sname (fun eqN m3 =>
        if eqN = false then invProj m3
        else inferTcFindCinfo Γc tc indNm (fun iInfo m4 =>
          if iInfo = 0#64 then
            mTcFail Γc tc 1#32 e 0#64 indNm (fun ec => clean (false, 0#64, ec, ())) m4
          else cCall1 Γc "lk_cinfo_is_induct" t1 i32 (iInfo, ()) (fun isi m5 =>
            if isi = 0#32 then invProj m5
            else cCall1 Γc "lk_cinfo_val" t1 i64 (iInfo, ()) (fun iVal =>
              cCall1 Γc "lk_induct_val_has_projections" t1 i32 (iVal, ()) (fun hp m6 =>
                if hp = 0#32 then invProj m6
                else cCall1 Γc "lk_induct_val_nparams" t1 i64 (iVal, ()) (fun npRaw m7 =>
                  if (npRaw &&& 1#64) = 0#64 then invProj m7
                  else
                    let nparams := npRaw >>> 1#64
                    if sz ≠ nparams then invProj m7
                    else cCall1 Γc "lk_induct_val_ctors" t1 i64 (iVal, ()) (fun ctors m8 =>
                      if ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64 then invProj m8
                      else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun ctorNm =>
                        inferTcFindCinfo Γc tc ctorNm (fun cInfo m9 =>
                          if cInfo = 0#64 then
                            mTcFail Γc tc 1#32 e 0#64 ctorNm
                              (fun ec => clean (false, 0#64, ec, ())) m9
                          else cCall1 Γc "lk_cinfo_lparams" t1 i64 (cInfo, ()) (fun clp =>
                            cCall1 Γc "lk_list_length" t1 i64 (clp, ()) (fun nclp =>
                            cGet Γc ind 1#32 (fun indLvls1 =>
                            cCall1 Γc "lk_list_length" t1 i64 (indLvls1, ()) (fun nil m10 =>
                              if nclp ≠ nil then invProj m10
                              else cCall1 Γc "lk_cinfo_type" t1 i64 (cInfo, ()) (fun cTy =>
                                cCall1 Γc "lk_cinfo_lparams" t1 i64 (cInfo, ()) (fun clp2 =>
                                cGet Γc ind 1#32 (fun indLvls2 =>
                                cCall1 Γc "lk_expr_instantiate_lparams" t5 i64
                                  (rt, pool, cTy, clp2, indLvls2, ()) (fun rRaw =>
                                    mAdoptExpr Γc tc rRaw
                                      (fun ec => clean (false, 0#64, ec, ()))
                                      (fun r m11 =>
                                        ∃ n : Nat, leanTcInferProjParamsLoop Γc rt tc e sname pe
                                          data nparams idx (fun r' res => cDec Γc rt r' (clean res))
                                          n 0#64 r m11)))))
                                m10)))) m9)) m8) m7) m6)) m5) m4) m3)) m2)
    m1

@[expose] def leanTcInferProjSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e, io, ()) m Q _ =>
    mTcStPool tc (fun _ pool =>
    cGet Γc e 0#32 (fun sname =>
    cGet Γc e 1#32 (fun idxNat =>
    cGet Γc e 2#32 (fun pe =>
    cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, pe, io, ())
      (fun (ok0, ty0, err0, ()) m1 =>
        if ok0 = false then Q (false, 0#64, err0, ()) m1
        else inferWhnfCall Γc rt tc ty0
          (fun ec => cDec Γc rt ty0 (fun m' => Q (false, 0#64, ec, ()) m'))
          (fun type =>
            cCall1 Γc "lk_tc_to_proj_idx" t1 i64 (idxNat, ()) (fun idx m2 =>
              if idx = 0xFFFFFFFFFFFFFFFF#64 then
                mTcFail Γc tc 11#32 e 0#64 sname (fun ec =>
                  cDec Γc rt type (cDec Γc rt ty0 (fun m' => Q (false, 0#64, ec, ()) m'))) m2
              else collectAppArgsSpec Γc rt type (fun data sz ind =>
                leanTcInferProjAfterArgs Γc rt tc pool e sname pe ty0 type idx data sz ind Q)
                m2)) m1))))) m

@[expose] def lkTcInferProjSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_proj" t3b tc (fun rt => (rt, tc, e, decide (io ≠ 0#32), ()))

end

/-! ## 7. Private Reusable FrameCalc Building Blocks (Eliminates Per-Site Heartbeat Bloat) -/

private theorem wp_lctx_restore {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt tc sh sn : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {hint : InlineHint}
    {k : Tup Val [i32] → Expr Val Cont rs} {P : Mem 64 → Prop}
    (h : inferLctxRestore Γc rt tc sh sn P m)
    (hk : ∀ r m', P m' → wp Γ Q X (k r) m') :
    wp Γ Q X
      (.load i64 (.var (tc + 8#64)) fun cur =>
        .store (t := i64) (.var sh) (.var (tc + 8#64))
          (.let_ (.mk (.add i64) (.var (tc + 8#64), .imm 8#64, ())) fun p1 =>
            .store (t := i64) (.var sn) (.var p1.1)
              (.call "lk_dec" (as := t2) (bs := [i32]) (hint := hint)
                (.var rt, .var cur, ()) k))) m := by
  obtain ⟨cur, oldN, R, hm, hlr⟩ := h
  sym => fsteps; ftactic =>
    refine wp_cCall hsub (hlr _ (by framecalc)) ?_; exact hk

private theorem wp_tc_fail {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {tc v1 v2 v3 : BitVec 64} {code : BitVec 32} {a1 a2 a3 : Arg Val i64} {m : Mem 64}
    {Q : Post rs} {X : XPost} {hint : InlineHint}
    {blk : Tup Val [i32] → Expr Val Cont rs} {k : BitVec 32 → Mem 64 → Prop}
    (h : mTcFail Γc tc code v1 v2 v3 k m)
    (hblk : ∀ (ec : BitVec 32) m', k ec m' → wp Γ Q X (blk (ec, ())) m')
    (ha1 : a1.val = v1 := by rfl) (ha2 : a2.val = v2 := by rfl) (ha3 : a3.val = v3 := by rfl) :
    wp Γ Q X
      (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := []) (hint := hint)
        (.var tc, .imm code, a1, a2, a3, ()) fun _ =>
        .group (sig := [[i32]]) (fun _ => .cons blk .nil) fun Js =>
          .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p1 =>
            .load i32 (.var p1.1) fun ld =>
              .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld, .imm 0#32, ())) fun p2 =>
                .jnz (.var p2.1)
                  (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p3 =>
                    .load i32 (.var p3.1) fun ld2 => .jump Js.1 (.var ld2, ()))
                  (.jump Js.1 (.imm code, ()))) m := by
  subst ha1 ha2 ha3; cstep0 hsub h
  refine wp_join_group (fun (ec, ()) m' => k ec m') (fun _ ⟨ec, ⟨⟩⟩ m' hk => hblk ec m' hk) ?_
  intro J hJ; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
  · rw [ite_eq_left he2] at h; sym => fsteps
  · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps

private theorem wp_adopt_expr {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {tc raw : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {hint : InlineHint}
    {blk : Tup Val tExpE → Expr Val Cont rs}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (h : mAdoptExpr Γc tc raw onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (blk (false, 0#64, ec, ())) m')
    (hOk : ∀ m', raw ≠ 0#64 → onOk raw m' → wp Γ Q X (blk (true, raw, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons blk .nil) fun Js =>
        .let_ (.mk (.cmp .eq i64 .bool rfl) (.var raw, .imm 0#64, ())) fun p1 =>
          .jnz (.var p1.1)
            (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := []) (hint := hint)
              (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun _ =>
              .group (sig := [[i32]]) (fun _ => .cons (fun (p : Tup Val [i32]) =>
                .jump Js.1 (.imm false, .imm 0#64, .var p.1, ())) .nil) fun Js2 =>
                  .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p2 =>
                    .load i32 (.var p2.1) fun ld =>
                      .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld, .imm 0#32, ())) fun p3 =>
                        .jnz (.var p3.1)
                          (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p4 =>
                            .load i32 (.var p4.1) fun ld2 => .jump Js2.1 (.var ld2, ()))
                          (.jump Js2.1 (.imm 15#32, ())))
            (.jump Js.1 (.imm true, .var raw, .imm 0#32, ()))) m := by
  dsimp only [mAdoptExpr] at h
  refine wp_join_group (fun r m' =>
    (r.1 = false ∧ r.2.1 = 0#64 ∧ onErr r.2.2.1 m') ∨
    (r.1 = true ∧ r.2.1 = raw ∧ r.2.2.1 = 0#32 ∧ raw ≠ 0#64 ∧ onOk raw m')) ?_ ?_
  · rintro _ ⟨ok, v, ec, ⟨⟩⟩ m' (⟨rfl, rfl, he⟩ | ⟨rfl, rfl, rfl, hne, ho⟩)
    · exact hErr ec m' he
    · exact hOk m' hne ho
  · intro J hJ; by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
        refine wp_tc_fail hsub h fun ec _ he => ?_
        exact hJ (false, 0#64, ec, ()) _ (Or.inl ⟨rfl, rfl, he⟩)
    · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact Or.inr ⟨rfl, rfl, rfl, hr0, h⟩

private theorem wp_adopt_tc_res {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt tc raw : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {h1 h2 : InlineHint}
    {blk : Tup Val tExpE → Expr Val Cont rs}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (h : mAdoptTcRes Γc rt tc raw onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (blk (false, 0#64, ec, ())) m')
    (hOk : ∀ m', raw ≠ 0#64 → onOk raw m' → wp Γ Q X (blk (true, raw, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons blk .nil) fun Js =>
        .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p1 =>
          .load i32 (.var p1.1) fun ld =>
            .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld, .imm 0#32, ())) fun p2 =>
              .jnz (.var p2.1)
                (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                  .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p3 =>
                    .load i32 (.var p3.1) fun ld2 =>
                      .jump Js.1 (.imm false, .imm 0#64, .var ld2, ())) .nil) fun Js2 =>
                  .let_ (.mk (.cmp .ne i64 .bool rfl) (.var raw, .imm 0#64, ())) fun p4 =>
                    .jnz (.var p4.1)
                      (.call "lk_dec" (as := t2) (bs := [i32]) (hint := h1)
                        (.var rt, .var raw, ()) fun _ => .jump Js2.1 ())
                      (.jump Js2.1 ()))
                (.let_ (.mk (.cmp .eq i64 .bool rfl) (.var raw, .imm 0#64, ())) fun p5 =>
                  .jnz (.var p5.1)
                    (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
                      (hint := h2) (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ())
                      fun _ =>
                      .group (sig := [[i32]]) (fun _ => .cons (fun (p : Tup Val [i32]) =>
                        .jump Js.1 (.imm false, .imm 0#64, .var p.1, ())) .nil) fun Js3 =>
                        .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p6 =>
                          .load i32 (.var p6.1) fun ld3 =>
                            .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld3, .imm 0#32, ())) fun p7 =>
                              .jnz (.var p7.1)
                                (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p8 =>
                                  .load i32 (.var p8.1) fun ld4 => .jump Js3.1 (.var ld4, ()))
                                (.jump Js3.1 (.imm 15#32, ())))
                    (.jump Js.1 (.imm true, .var raw, .imm 0#32, ())))) m := by
  dsimp only [mAdoptTcRes] at h
  refine wp_join_group (fun r m' =>
    (r.1 = false ∧ r.2.1 = 0#64 ∧ onErr r.2.2.1 m') ∨
    (r.1 = true ∧ r.2.1 = raw ∧ r.2.2.1 = 0#32 ∧ raw ≠ 0#64 ∧ onOk raw m')) ?_ ?_
  · rintro _ ⟨ok, v, ec, ⟨⟩⟩ m' (⟨rfl, rfl, he⟩ | ⟨rfl, rfl, rfl, hne, ho⟩)
    · exact hErr ec m' he
    · exact hOk m' hne ho
  · intro J hJ; rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h; by_cases hr0 : raw ≠ 0#64
      · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; sym => fsteps; ftactic =>
            exact Or.inl ⟨rfl, rfl, h⟩
      · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps; ftactic => exact Or.inl ⟨rfl, rfl, h⟩
    · rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : raw = 0#64
      · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
          clear hme1; refine wp_tc_fail hsub h fun ec _ he => ?_
          exact hJ (false, 0#64, ec, ()) _ (Or.inl ⟨rfl, rfl, he⟩)
      · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact Or.inr ⟨rfl, rfl, rfl, hr0, h⟩

private theorem wp_try_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {v : BitVec 64} {ec : BitVec 32} {m : Mem 64}
    {okBlk : Tup Val tExpE → Expr Val Cont rs} {errExpr : Expr Val Cont rs}
    (h : wp Γ Q X (okBlk (false, 0#64, 0#32, ())) m) :
    wp Γ Q X (.jnz (.var true)
      (.group (sig := [tExpE]) (fun _ => .cons okBlk .nil) fun Js =>
        .jnz (.var true) (.jump Js.1 (.imm false, .imm 0#64, .imm 0#32, ()))
          (.jump Js.1 (.var true, .var v, .var ec, ())))
      errExpr) m := by
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun r m' => r = (false, 0#64, 0#32, ()) ∧ m' = m)
      (fun _ _ _ ⟨hr, hm⟩ => by subst hr; subst hm; exact h) ?_
    intro J hJ; sym => fsteps; ftactic => exact ⟨rfl, rfl⟩

private theorem wp_try_err {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt v : BitVec 64} {m : Mem 64} {hint : InlineHint}
    {okExpr : Expr Val Cont rs} {errBlk : Tup Val [] → Expr Val Cont rs}
    (h : wp Γ Q X (errBlk ()) m) :
    wp Γ Q X (.jnz (.var false) okExpr
      (.group (sig := [[]]) (fun _ => .cons errBlk .nil) fun Js =>
        .jnz (.var false)
          (.call "lk_dec" (as := t2) (bs := [i32]) (hint := hint) (.var rt, .var v, ())
            fun _ => .jump Js.1 ())
          (.jump Js.1 ()))) m := by
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m' => m' = m) (fun _ ⟨⟩ _ hm => by subst hm; exact h) ?_
    intro J hJ; sym => fsteps; ftactic => rfl

private theorem wp_move_assign {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt oldV newV : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {hint : InlineHint}
    {blk : Tup Val t2 → Expr Val Cont rs} {P : Mem 64 → Prop}
    (h : cDec Γc rt oldV P m)
    (hk : ∀ m', P m' → wp Γ Q X (blk (newV, 1#64, ())) m') :
    wp Γ Q X (.group (sig := [t2]) (fun _ => .cons blk .nil) fun Js =>
      .jnz (.imm true)
        (.call "lk_dec" (as := t2) (bs := [i32]) (hint := hint) (.var rt, .var oldV, ()) fun _ =>
          .jump Js.1 (.var newV, .imm 1#64, ()))
        (.jump Js.1 (.var oldV, .var newV, ()))) m := by
  refine wp_join_group (fun x m' => x = (newV, 1#64, ()) ∧ P m')
    (fun _ _ m' ⟨hx, hp⟩ => by subst hx; exact hk m' hp) ?_
  intro J hJ; sym => fsteps; ftactic => cdec hsub h; exact hJ _ _ ⟨rfl, h⟩

private theorem wp_obj_vec_push_owned {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt fd fs fc o : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {h1 h2 h3 : InlineHint}
    {Jout : Cont inferT3i}
    {onFail onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (h : inferObjVecPush Γc rt fd fs fc o onFail onOk m)
    (hFail : ∀ d s c m', onFail d s c m' → Jout (d, s, c, 0#32, ()) m')
    (hOk : ∀ d s c m', onOk d s c m' → Jout (d, s, c, 1#32, ()) m') :
    wp Γ Q X
      (.group (sig := [t3]) (fun _ => .cons (fun (p : Tup Val t3) =>
        .let_ (.mk (.mul i64) (.var p.2.1, .imm 8#64, ())) fun p1 =>
          .let_ (.mk (.add i64) (.var p.1, .var p1.1, ())) fun p2 =>
            .store (t := i64) (.var o) (.var p2.1)
              (.let_ (.mk (.add i64) (.var p.2.1, .imm 1#64, ())) fun p3 =>
                .jump Jout (.var p.1, .var p3.1, .var p.2.2.1, .imm 1#32, ()))) .nil) fun Js =>
        .let_ (.mk (.cmp .eq i64 .bool rfl) (.var fs, .var fc, ())) fun p1 =>
          .jnz (.var p1.1)
            (.let_ (.mk (.add i64) (.var fs, .imm 1#64, ())) fun p2 =>
              .group (sig := [inferT3i]) (fun _ => .cons (fun (p3 : Tup Val inferT3i) =>
                .let_ (.mk (.cmp .eq i32 .bool rfl) (.var p3.2.2.2.1, .imm 0#32, ())) fun p4 =>
                  .jnz (.var p4.1)
                    (.call "lk_dec" (as := t2) (bs := [i32]) (hint := h1) (.var rt, .var o, ())
                      fun _ => .jump Jout (.var p3.1, .var p3.2.1, .var p3.2.2.1, .imm 0#32, ()))
                    (.jump Js.1 (.var p3.1, .var p3.2.1, .var p3.2.2.1, ()))) .nil) fun Jr =>
                .let_ (.mk (.cmp .ule i64 .bool rfl) (.var p2.1, .var fc, ())) fun p5 =>
                  .jnz (.var p5.1) (.jump Jr.1 (.var fd, .var fs, .var fc, .imm 1#32, ()))
                    (.call "lk_tc_vec_next_cap" (as := t2) (bs := t1) (hint := h2)
                      (.var fc, .var p2.1, ()) fun nc =>
                      .let_ (.mk (.cmp .eq i64 .bool rfl) (.var nc.1, .imm 0#64, ())) fun p6 =>
                        .jnz (.var p6.1) (.jump Jr.1 (.var fd, .var fs, .var fc, .imm 0#32, ()))
                          (.call "lk_tc_u64_vec_alloc" (as := t3) (bs := t1) (hint := h3)
                            (.var rt, .var fd, .var nc.1, ()) fun rw =>
                            .let_ (.mk (.cmp .eq i64 .bool rfl) (.var rw.1, .imm 0#64, ()))
                              fun p7 =>
                              .jnz (.var p7.1)
                                (.jump Jr.1 (.var fd, .var fs, .var fc, .imm 0#32, ()))
                                (.jump Jr.1 (.var rw.1, .var fs, .var nc.1, .imm 1#32, ())))))
            (.jump Js.1 (.var fd, .var fs, .var fc, ()))) m := by
  dsimp only [inferObjVecPush] at h
  refine wp_join_group (fun (x : Tup Val t3) m' =>
    mWr64 (x.1 + x.2.1 * 8#64) o (onOk x.1 (x.2.1 + 1#64) x.2.2.1) m') ?_ ?_
  · rintro _ ⟨d', s', c', ⟨⟩⟩ m' ⟨old, Rm, hm, hk⟩
    sym => fsteps; ftactic => apply hOk; apply hk; framecalc
  · intro Js hJs; by_cases hsc : fs = fc
    · rw [ite_eq_left hsc] at h; subst hsc; sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (x : Tup Val inferT3i) m' =>
          if x.2.2.2.1 = 0#32 then cDec Γc rt o (onFail x.1 x.2.1 x.2.2.1) m'
          else mWr64 (x.1 + x.2.1 * 8#64) o (onOk x.1 (x.2.1 + 1#64) x.2.2.1) m') ?_ ?_
        · rintro _ ⟨d', s', c', okR, ⟨⟩⟩ m' hr; dsimp only [Blocks.get] at hr ⊢
          by_cases hok : okR = 0#32
          · rw [ite_eq_left hok] at hr; subst hok; sym => fsteps; ftactic =>
              cdec hsub hr; exact hFail d' s' c' _ hr
          · rw [ite_eq_right hok] at hr; sym => fsteps; ftactic => exact hr
        · intro Jr hJr; cases hule : (fs + 1#64).ule fs
          · simp only [hule, Bool.false_eq_true, ↓reduceIte] at h; sym => fsteps; ftactic =>
              cstep1 hsub h ncap; by_cases hnc : ncap = 0#64
              · rw [ite_eq_left hnc] at h; subst hnc; sym => fsteps; ftactic => exact h
              rw [ite_eq_right hnc] at h; sym => fsteps; ftactic =>
                cstep1 hsub h raw; by_cases hr0 : raw = 0#64
                · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic => exact h
                · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact h
          · simp only [hule, ↓reduceIte] at h; sym => fsteps; ftactic => exact h
    · rw [ite_eq_right hsc] at h; sym => fsteps; ftactic => exact h

private theorem wp_is_def_eq_call {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {tc t s : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {h1 h2 : InlineHint}
    {blk : Tup Val tExpB → Expr Val Cont rs}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (h : inferIsDefEqCall Γc tc t s onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (blk (false, false, ec, ())) m')
    (hOk : ∀ b m', onOk b m' → wp Γ Q X (blk (true, b, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpB]) (fun _ => .cons blk .nil) fun Js =>
        .call "lk_tc_is_def_eq" (as := t3) (bs := [i32]) (hint := h1)
          (.var tc, .var t, .var s, ()) fun p1 =>
          .let_ (.mk (.cmp .eq i32 .bool rfl) (.var p1.1, .imm 2#32, ())) fun p2 =>
            .jnz (.var p2.1)
              (.group (sig := [[i32]]) (fun _ => .cons (fun (p : Tup Val [i32]) =>
                .jump Js.1 (.imm false, .imm false, .var p.1, ())) .nil) fun Js2 =>
                .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p3 =>
                  .load i32 (.var p3.1) fun ld =>
                    .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld, .imm 0#32, ())) fun p4 =>
                      .jnz (.var p4.1)
                        (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p5 =>
                          .load i32 (.var p5.1) fun ld2 => .jump Js2.1 (.var ld2, ()))
                        (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
                          (hint := h2) (.var tc, .imm 13#32, .imm 0#64, .imm 0#64, .imm 0#64, ())
                          fun _ =>
                          .group (sig := [[i32]]) (fun _ => .cons (fun (p : Tup Val [i32]) =>
                            .jump Js2.1 (.var p.1, ())) .nil) fun Js3 =>
                            .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p6 =>
                              .load i32 (.var p6.1) fun ld3 =>
                                .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld3, .imm 0#32, ()))
                                  fun p7 =>
                                  .jnz (.var p7.1)
                                    (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p8 =>
                                      .load i32 (.var p8.1) fun ld4 => .jump Js3.1 (.var ld4, ()))
                                    (.jump Js3.1 (.imm 13#32, ()))))
              (.let_ (.mk (.cmp .eq i32 .bool rfl) (.var p1.1, .imm 1#32, ())) fun p9 =>
                .jump Js.1 (.imm true, .var p9.1, .imm 0#32, ()))) m := by
  dsimp only [inferIsDefEqCall] at h
  refine wp_join_group (fun r m' =>
    (r.1 = false ∧ r.2.1 = false ∧ onErr r.2.2.1 m') ∨
    (r.1 = true ∧ r.2.2.1 = 0#32 ∧ onOk r.2.1 m')) ?_ ?_
  · rintro _ ⟨ok, b, ec, ⟨⟩⟩ m' (⟨rfl, rfl, he⟩ | ⟨rfl, rfl, ho⟩)
    · exact hErr ec m' he
    · exact hOk b m' ho
  · intro J hJ; cstep1 hsub h r; by_cases hr2 : r = 2#32
    · rw [ite_eq_left hr2] at h; subst hr2; rcases h with ⟨e1, Re1, hme1, h⟩
      by_cases he1 : e1 ≠ 0#32
      · rw [ite_eq_left he1] at h; sym => fsteps; ftactic => exact Or.inl ⟨rfl, rfl, h⟩
      · rw [ite_eq_right he1] at h; cnot he1; sym => fsteps; ftactic =>
          clear hme1; refine wp_tc_fail hsub h fun ec _ he => ?_
          sym => fsteps; ftactic => exact Or.inl ⟨rfl, rfl, he⟩
    · rw [ite_eq_right hr2] at h; by_cases hr1 : r = 1#32
      · simp only [hr1, decide_true] at h; subst hr1; sym => fsteps; ftactic =>
          exact Or.inr ⟨rfl, rfl, h⟩
      · simp only [hr1, decide_false] at h; sym => fsteps; ftactic =>
          have hne : (r == 1#32) = false := beq_false_of_ne hr1
          rw [hne]; exact Or.inr ⟨rfl, rfl, h⟩

private theorem wp_lctx_mk_pi {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt tc num fvars body : BitVec 64} {remDead : BitVec 32} {m : Mem 64}
    {Q : Post rs} {X : XPost} {h1 h2 h3 h4 : InlineHint}
    {blk : Tup Val tExpE → Expr Val Cont rs}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (h : inferLctxMkPi Γc rt tc num fvars body remDead onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (blk (false, 0#64, ec, ())) m')
    (hOk : ∀ v m', v ≠ 0#64 → onOk v m' → wp Γ Q X (blk (true, v, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons blk .nil) fun Js =>
        .let_ (.mk (.add i64) (.var tc, .imm 8#64, ())) fun p1 =>
          .call "lk_lctx_mk_pi" (as := inferT5i) (bs := t1) (hint := h1)
            (.var rt, .var p1.1, .var num, .var fvars, .var body, .imm remDead, ()) fun r1 =>
            .let_ (.mk (.cmp .eq i64 .bool rfl) (.var r1.1, .imm 0#64, ())) fun p2 =>
              .jnz (.var p2.1)
                (.let_ (.mk (.add i64) (.var tc, .imm 8#64, ())) fun p3 =>
                  .call "lk_lctx_validate_fvars" (as := t3) (bs := [i32]) (hint := h2)
                    (.var p3.1, .var num, .var fvars, ()) fun rv =>
                    .let_ (.mk (.cmp .eq i32 .bool rfl) (.var rv.1, .imm 0#32, ())) fun p4 =>
                      .jnz (.var p4.1)
                        (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
                          (hint := h3) (.var tc, .imm 13#32, .var body, .imm 0#64, .imm 0#64, ())
                          fun _ =>
                          .group (sig := [[i32]]) (fun _ => .cons (fun (p : Tup Val [i32]) =>
                            .jump Js.1 (.imm false, .imm 0#64, .var p.1, ())) .nil) fun Js2 =>
                            .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p5 =>
                              .load i32 (.var p5.1) fun ld =>
                                .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld, .imm 0#32, ()))
                                  fun p6 =>
                                  .jnz (.var p6.1)
                                    (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p7 =>
                                      .load i32 (.var p7.1) fun ld2 => .jump Js2.1 (.var ld2, ()))
                                    (.jump Js2.1 (.imm 13#32, ())))
                        (.call "lk_tc_set_err" (as := [i64, i32, i64, i64, i64]) (bs := [])
                          (hint := h4) (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ())
                          fun _ =>
                          .group (sig := [[i32]]) (fun _ => .cons (fun (p : Tup Val [i32]) =>
                            .jump Js.1 (.imm false, .imm 0#64, .var p.1, ())) .nil) fun Js3 =>
                            .let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p8 =>
                              .load i32 (.var p8.1) fun ld3 =>
                                .let_ (.mk (.cmp .ne i32 .bool rfl) (.var ld3, .imm 0#32, ()))
                                  fun p9 =>
                                  .jnz (.var p9.1)
                                    (.let_ (.mk (.add i64) (.var tc, .imm 72#64, ())) fun p10 =>
                                      .load i32 (.var p10.1) fun ld4 => .jump Js3.1 (.var ld4, ()))
                                    (.jump Js3.1 (.imm 15#32, ()))))
                (.jump Js.1 (.imm true, .var r1.1, .imm 0#32, ()))) m := by
  dsimp only [inferLctxMkPi] at h
  refine wp_join_group (fun r m' =>
    (r.1 = false ∧ r.2.1 = 0#64 ∧ onErr r.2.2.1 m') ∨
    (r.1 = true ∧ r.2.2.1 = 0#32 ∧ r.2.1 ≠ 0#64 ∧ onOk r.2.1 m')) ?_ ?_
  · rintro _ ⟨ok, v, ec, ⟨⟩⟩ m' (⟨rfl, rfl, he⟩ | ⟨rfl, rfl, hne, ho⟩)
    · exact hErr ec m' he
    · exact hOk v m' hne ho
  · intro J hJ; sym => fsteps; ftactic =>
      cstep1 hsub h res; by_cases hres : res = 0#64
      · rw [ite_eq_left hres] at h; subst hres; sym => fsteps; ftactic =>
          cstep1 hsub h okV; by_cases hokV : okV = 0#32
          · rw [ite_eq_left hokV] at h; subst hokV; sym => fsteps; ftactic =>
              refine wp_tc_fail hsub h fun ec _ he => ?_
              exact hJ (false, 0#64, ec, ()) _ (Or.inl ⟨rfl, rfl, he⟩)
          · rw [ite_eq_right hokV] at h; sym => fsteps; ftactic =>
              refine wp_tc_fail hsub h fun ec _ he => ?_
              exact hJ (false, 0#64, ec, ()) _ (Or.inl ⟨rfl, rfl, he⟩)
      · rw [ite_eq_right hres] at h; sym => fsteps; ftactic => exact Or.inr ⟨rfl, rfl, hres, h⟩

private theorem wp_collect_app_args {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt e : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {h1 h2 h3 : InlineHint}
    {blk : Tup Val t4 → Expr Val Cont rs}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (h : collectAppArgsSpec Γc rt e k m)
    (hblk : ∀ data sz cap hd m', k data sz hd m' → wp Γ Q X (blk (data, sz, cap, hd, ())) m') :
    wp Γ Q X
      (.group (sig := [t4]) (fun _ => .cons blk .nil) fun Js =>
        .call "lk_expr_get_app_num_args" (as := t1) (bs := t1) (hint := h1) (.var e, ()) fun n =>
          .let_ (.mk (.cmp .eq i64 .bool rfl) (.var n.1, .imm 0#64, ())) fun p1 =>
            .jnz (.var p1.1) (.jump Js.1 (.imm 0#64, .imm 0#64, .imm 0#64, .var e, ()))
              (.group (sig := [t2]) (fun _ => .cons (fun (p2 : Tup Val t2) =>
                .call "lk_tc_u64_vec_fill_fwd" (as := t3) (bs := t1) (hint := h2)
                  (.var e, .var p2.1, .var n.1, ()) fun hd =>
                  .jump Js.1 (.var p2.1, .var n.1, .var p2.2.1, .var hd.1, ())) .nil) fun Jf =>
                .let_ (.mk (.cmp .ugt i64 .bool rfl) (.var n.1, .imm 0#64, ())) fun p3 =>
                  .jnz (.var p3.1)
                    (.call "lk_tc_u64_vec_alloc" (as := t3) (bs := t1) (hint := h3)
                      (.var rt, .imm 0#64, .var n.1, ()) fun raw =>
                      .let_ (.mk (.cmp .eq i64 .bool rfl) (.var raw.1, .imm 0#64, ())) fun p4 =>
                        .jnz (.var p4.1)
                          (.jump Js.1 (.imm 0#64, .imm 0#64, .imm 0#64, .imm 0#64, ()))
                          (.jump Jf.1 (.var raw.1, .var n.1, ())))
                    (.jump Jf.1 (.imm 0#64, .imm 0#64, ())))) m := by
  dsimp only [collectAppArgsSpec] at h
  refine wp_join_group (fun (x : Tup Val t4) m' => k x.1 x.2.1 x.2.2.2.1 m')
    (fun _ ⟨d, s, c, hd, ⟨⟩⟩ m' hk => hblk d s c hd m' hk) ?_
  intro J hJ; cstep1 hsub h n; by_cases hn : n = 0#64
  · rw [ite_eq_left hn] at h; subst hn; sym => fsteps
  · rw [ite_eq_right hn] at h
    have hgt : (0#64 : BitVec 64).ult n = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
    sym => fsteps; ftactic =>
      cstep1 hsub h raw; by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h; subst hr; sym => fsteps
      · rw [ite_eq_right hr] at h; sym => fsteps; ftactic => cstep1 hsub h hd; sym => fsteps

private theorem wp_tc_find_cinfo {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {tc nm : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {hint : InlineHint}
    {blk : Tup Val t1 → Expr Val Cont rs} {k : BitVec 64 → Mem 64 → Prop}
    (h : inferTcFindCinfo Γc tc nm k m)
    (hblk : ∀ ci m', k ci m' → wp Γ Q X (blk (ci, ())) m') :
    wp Γ Q X
      (.group (sig := [t1]) (fun _ => .cons blk .nil) fun Js =>
        .load i64 (.var tc) fun st =>
          .let_ (.mk (.add i64) (.var st, .imm 16#64, ())) fun p1 =>
            .load i64 (.var p1.1) fun env =>
              .let_ (.mk (.cmp .eq i64 .bool rfl) (.var env, .imm 0#64, ())) fun p2 =>
                .jnz (.var p2.1) (.jump Js.1 (.imm 0#64, ()))
                  (.load i64 (.var tc) fun st2 =>
                    .load i64 (.var st2) fun rt2 =>
                      .load i64 (.var tc) fun st3 =>
                        .let_ (.mk (.add i64) (.var st3, .imm 8#64, ())) fun p3 =>
                          .load i64 (.var p3.1) fun pool2 =>
                            .call "lk_env_find_rt" (as := t4) (bs := t1) (hint := hint)
                              (.var rt2, .var pool2, .var env, .var nm, ()) fun ci =>
                              .jump Js.1 (.var ci.1, ()))) m := by
  dsimp only [inferTcFindCinfo] at h
  refine wp_join_group (fun (ci, ()) m' => k ci m') (fun _ ⟨ci, ⟨⟩⟩ m' hk => hblk ci m' hk) ?_
  intro J hJ; rcases h with ⟨st, R1, hm1, env, R2, hm2, h⟩; by_cases henv : env ≠ 0#64
  · rw [ite_eq_left henv] at h; sym => fsteps; ftactic =>
      clear hm2; rcases h with ⟨rt2, Rrt, hmrt, pool2, R5, hm5, h⟩; sym => fsteps; ftactic =>
        clear hm1 hmrt hm5; cstep1 hsub h ci; exact hJ (ci, ()) _ h
  · rw [ite_eq_right henv] at h; cnot henv; sym => fsteps

private theorem wp_name_eq {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {pool a b : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {hint : InlineHint}
    {blk : Tup Val [.bool] → Expr Val Cont rs} {k : Bool → Mem 64 → Prop}
    (h : inferNameEq Γc pool a b k m)
    (hblk : ∀ eqN m', k eqN m' → wp Γ Q X (blk (eqN, ())) m') :
    wp Γ Q X
      (.group (sig := [[.bool]]) (fun _ => .cons blk .nil) fun Js =>
        .let_ (.mk (.cmp .eq i64 .bool rfl) (.var a, .var b, ())) fun p1 =>
          .jnz (.var p1.1) (.jump Js.1 (.imm true, ()))
            (.call "lk_name_eq" (as := t3) (bs := [i32]) (hint := hint)
              (.var pool, .var a, .var b, ()) fun r =>
              .let_ (.mk (.cmp .ne i32 .bool rfl) (.var r.1, .imm 0#32, ())) fun p2 =>
                .jnz (.var p2.1) (.jump Js.1 (.imm true, ()))
                  (.jump Js.1 (.imm false, ())))) m := by
  dsimp only [inferNameEq] at h
  refine wp_join_group (fun (eqN, ()) m' => k eqN m') (fun _ ⟨eqN, ⟨⟩⟩ m' hk => hblk eqN m' hk) ?_
  intro J hJ; by_cases hab : a = b
  · rw [ite_eq_left hab] at h; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at h; sym => fsteps; ftactic =>
      cstep1 hsub h r; by_cases hr : r ≠ 0#32
      · simp only [hr] at h; sym => fsteps
      · simp only [hr, decide_false] at h; cnot hr; sym => fsteps

public section

/-! ## 8. `namespace lean` FrameCalc WP Proofs (`5` fns) -/

theorem lean__tc_infer_lambda_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferLambdaSpec Γc xs m Q X →
      Func.wp Γ lean__tc_infer_lambda.body xs m Q X := by
  dsimp [lean__tc_infer_lambda]; rintro ⟨rt, tc, e0, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_lambda_body; dsimp only [leanTcInferLambdaSpec, inferLctxSave] at h
  rcases h with ⟨st, R0, hm0, sh, R1, hm1, sn, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm0 hm1 hm2; cstep0 hsub h; rcases h with ⟨n0, hn0⟩
    refine wp_while_record_mem (ts := t4) (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
      (fun s => (s.2.2.1, s.2.2.2.1, s.2.2.2.2, s.2.1, ())) (fun s => s.1)
      (fun s ml => leanTcInferLambdaLoop Γc rt tc st sh sn io Q s.1 s.2.1 s.2.2.1 s.2.2.2.1
        s.2.2.2.2 ml)
      (fun L hL => hL (n0, e0, 0#64, 0#64, 0#64) _ hn0) ?_
    rintro L ⟨n, e, fd, fs, fc⟩ ml hInv ih; dsimp only [Blocks.get]
    cases n with | zero => exact hInv.elim | succ n =>
    dsimp only [leanTcInferLambdaLoop] at hInv
    cstep1 hsub hInv tag; by_cases htag : tag = 6#32
    · rw [ite_eq_left htag] at hInv; subst htag; sym => fsteps; ftactic =>
        cstep1 hsub hInv dom; cstep1 hsub hInv dRaw
        refine wp_adopt_expr hsub hInv ?_ ?_
        · intro ec _ he; refine wp_try_err ?_
          cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ he => he
        · intro _ _ hInv; refine wp_try_ok ?_
          let Pchk (m3 : Mem 64) : Prop :=
            cGet Γc e 0#32 (fun bn => cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ()) (fun bi =>
            cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
              (rt, tc + 8#64, st + 24#64, bn, dRaw, bi, ()) (fun fvRaw =>
                mAdoptExpr Γc tc fvRaw
                  (fun ec => cDec Γc rt dRaw (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                    (inferLctxRestore Γc rt tc sh sn (fun m'' => Q (false, 0#64, ec, ()) m''))))
                  (fun fv => inferObjVecPush Γc rt fd fs fc fv
                    (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                      cDec Γc rt dRaw (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                        (inferLctxRestore Γc rt tc sh sn
                          (fun m'' => Q (false, 0#64, ec, ()) m''))))))
                    (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                      cDec Γc rt dRaw
                        (leanTcInferLambdaLoop Γc rt tc st sh sn io Q n eb d' s' c')))))))) m3
          refine wp_join_group (fun () m3 => Pchk m3) ?_ ?_
          · rintro _ ⟨⟩ m3 hck; dsimp only [Blocks.get, Pchk] at hck ⊢
            sym => fsteps; ftactic =>
              cstep1 hsub hck bn; cstep1 hsub hck bi; cstep1 hsub hck fvRaw
              refine wp_adopt_expr hsub hck ?_ ?_
              · intro ec _ he; refine wp_try_err ?_
                cdec hsub he; cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ he => he
              · intro _ _ hck; refine wp_try_ok ?_
                let Ppush (x : Tup Val inferT3i) (m4 : Mem 64) : Prop :=
                  if x.2.2.2.1 = 0#32 then
                    mTcFailOom Γc tc (fun ec => cDec Γc rt dRaw
                      (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, x.1, x.2.1, ())
                        (inferLctxRestore Γc rt tc sh sn
                          (fun m'' => Q (false, 0#64, ec, ()) m'')))) m4
                  else cGet Γc e 2#32 (fun eb => cDec Γc rt dRaw
                    (leanTcInferLambdaLoop Γc rt tc st sh sn io Q n eb x.1 x.2.1 x.2.2.1)) m4
                refine wp_join_group Ppush ?_ ?_
                · rintro _ ⟨d', s', c', okP, ⟨⟩⟩ m4 hp; dsimp only [Blocks.get, Ppush] at hp ⊢
                  by_cases hok : okP = 0#32
                  · rw [ite_eq_left hok] at hp; subst hok; sym => fsteps; ftactic =>
                      refine wp_tc_fail hsub hp fun ec _ hp => ?_
                      cdec hsub hp; cstep0 hsub hp; exact wp_lctx_restore hsub hp fun _ _ hp => hp
                  · rw [ite_eq_right hok] at hp; sym => fsteps; ftactic =>
                      cstep1 hsub hp eb; cdec hsub hp
                      exact ih (n, eb, d', s', c') _ (Nat.lt_succ_self n) hp
                · intro Jp hJp
                  refine wp_join_group (fun (x : Tup Val inferT3i) m4 =>
                    cDec Γc rt 1#64 (Ppush x) m4)
                    (fun _ x _ hx => by cdec hsub hx; exact hJp x _ hx) ?_
                  intro Jd hJd
                  exact wp_obj_vec_push_owned hsub hck
                    (fun d' s' c' _ hf => hJd (d', s', c', 0#32, ()) _ hf)
                    (fun d' s' c' _ ho => hJd (d', s', c', 1#32, ()) _ ho)
          · intro Jc hJc; cases io
            · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                cstepE hsub hInv okDt dt errDt; cases okDt
                · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
                  cdec hsub hInv; cstep0 hsub hInv
                  exact wp_lctx_restore hsub hInv fun _ _ h => h
                simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
                dsimp only [inferEnsureSortCall] at hInv; cstep1 hsub hInv rawDs
                refine wp_adopt_tc_res hsub hInv ?_ ?_
                · intro ec _ he; refine wp_try_err ?_
                  cdec hsub he; cdec hsub he; cstep0 hsub he
                  exact wp_lctx_restore hsub he fun _ _ h => h
                · intro _ _ ho; refine wp_try_ok ?_
                  cdec hsub ho; cdec hsub ho; exact hJc () _ ho
            · simp only [Bool.true_eq_false, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
                exact hInv
    · rw [ite_eq_right htag] at hInv; sym => fsteps; ftactic =>
        cstep1 hsub hInv bRaw; refine wp_adopt_expr hsub hInv ?_ ?_
        · intro ec _ he; refine wp_try_err ?_
          cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
        · intro _ _ hInv; refine wp_try_ok ?_
          cstepE hsub hInv okR0 r0 errR0; cases okR0
          · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
            cdec hsub hInv; cstep0 hsub hInv; exact wp_lctx_restore hsub hInv fun _ _ h => h
          simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
          cstep1 hsub hInv r1Raw; refine wp_adopt_expr hsub hInv ?_ ?_
          · intro ec _ he; refine wp_try_err ?_
            cdec hsub he; cdec hsub he; cstep0 hsub he
            exact wp_lctx_restore hsub he fun _ _ h => h
          · intro _ _ hInv; refine wp_try_ok ?_
            refine wp_lctx_mk_pi hsub hInv ?_ ?_
            · intro ec _ he
              cdec hsub he; cdec hsub he; cdec hsub he; cstep0 hsub he
              exact wp_lctx_restore hsub he fun _ _ h => h
            · intro res _ _ ho
              cdec hsub ho; cdec hsub ho; cdec hsub ho; cstep0 hsub ho
              exact wp_lctx_restore hsub ho fun _ _ h => h

theorem lean__tc_infer_pi_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferPiSpec Γc xs m Q X → Func.wp Γ lean__tc_infer_pi.body xs m Q X := by
  dsimp [lean__tc_infer_pi]; rintro ⟨rt, tc, e0, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_pi_body; dsimp only [leanTcInferPiSpec, inferLctxSave] at h
  rcases h with ⟨st, R0, hm0, sh, R1, hm1, sn, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm0 hm1 hm2; cstep0 hsub h; rcases h with ⟨n0, hn0⟩
    refine wp_while_record_mem (ts := inferT7)
      (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
      (fun s => (s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2, s.2.1, ()))
      (fun s => s.1)
      (fun s ml => leanTcInferPiLoop Γc rt tc st sh sn io Q s.1 s.2.1 s.2.2.1 s.2.2.2.1
        s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2 ml)
      (fun L hL => hL (n0, e0, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64) _ hn0) ?_
    rintro L ⟨n, e, fd, fs, fc, ud, usz, uc⟩ ml hInv ih; dsimp only [Blocks.get]
    cases n with | zero => exact hInv.elim | succ n =>
    dsimp only [leanTcInferPiLoop] at hInv
    cstep1 hsub hInv tag; by_cases htag : tag = 7#32
    · rw [ite_eq_left htag] at hInv; subst htag; sym => fsteps; ftactic =>
        cstep1 hsub hInv dom; cstep1 hsub hInv dRaw
        refine wp_adopt_expr hsub hInv ?_ ?_
        · intro ec _ he; refine wp_try_err ?_
          cstep0 hsub he; cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
        · intro _ _ hInv; refine wp_try_ok ?_
          cstepE hsub hInv okDt dt errDt; cases okDt
          · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
            cdec hsub hInv; cstep0 hsub hInv; cstep0 hsub hInv
            exact wp_lctx_restore hsub hInv fun _ _ h => h
          simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
          dsimp only [inferEnsureSortCall] at hInv; cstep1 hsub hInv rawT1
          refine wp_adopt_tc_res hsub hInv ?_ ?_
          · intro ec _ he; refine wp_try_err ?_
            cdec hsub he; cdec hsub he; cstep0 hsub he; cstep0 hsub he
            exact wp_lctx_restore hsub he fun _ _ h => h
          · intro _ _ hInv; refine wp_try_ok ?_
            cstep1 hsub hInv u; cstep0 hsub hInv
            let Pu (x : Tup Val inferT3i) (m3 : Mem 64) : Prop :=
              if x.2.2.2.1 = 0#32 then
                mTcFailOom Γc tc (fun ec => cDec Γc rt rawT1 (cDec Γc rt dt (cDec Γc rt dRaw
                  (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, x.1, x.2.1, ())
                    (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                      (inferLctxRestore Γc rt tc sh sn
                        (fun m'' => Q (false, 0#64, ec, ()) m''))))))) m3
              else cGet Γc e 0#32 (fun bn => cCall1 Γc "lk_expr_binder_info" t1 i32 (e, ())
                (fun bi => cCall1 Γc "lk_lctx_mk_cdecl_fresh" inferT5i i64
                  (rt, tc + 8#64, st + 24#64, bn, dRaw, bi, ()) (fun fvRaw =>
                    mAdoptExpr Γc tc fvRaw
                      (fun ec => cDec Γc rt rawT1 (cDec Γc rt dt (cDec Γc rt dRaw
                        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, x.1, x.2.1, ())
                          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                            (inferLctxRestore Γc rt tc sh sn
                              (fun m'' => Q (false, 0#64, ec, ()) m'')))))))
                      (fun fv => inferObjVecPush Γc rt fd fs fc fv
                        (fun fd' fs' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                          cDec Γc rt rawT1 (cDec Γc rt dt (cDec Γc rt dRaw
                            (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, x.1, x.2.1, ())
                              (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd', fs', ())
                                (inferLctxRestore Γc rt tc sh sn
                                  (fun m'' => Q (false, 0#64, ec, ()) m'')))))))))
                        (fun fd' fs' fc' => cDec Γc rt 1#64 (cGet Γc e 2#32 (fun eb =>
                          cDec Γc rt rawT1 (cDec Γc rt dt (cDec Γc rt dRaw
                            (leanTcInferPiLoop Γc rt tc st sh sn io Q n
                              eb fd' fs' fc' x.1 x.2.1 x.2.2.1)))))))))) m3
            refine wp_join_group Pu ?_ ?_
            · rintro _ ⟨ud', us', uc', okU, ⟨⟩⟩ m3 hu; dsimp only [Blocks.get, Pu] at hu ⊢
              by_cases hokU : okU = 0#32
              · rw [ite_eq_left hokU] at hu; subst hokU; sym => fsteps; ftactic =>
                  refine wp_tc_fail hsub hu fun ec _ hu => ?_
                  cdec hsub hu; cdec hsub hu; cdec hsub hu; cstep0 hsub hu; cstep0 hsub hu
                  exact wp_lctx_restore hsub hu fun _ _ h => h
              rw [ite_eq_right hokU] at hu; sym => fsteps; ftactic =>
                cstep1 hsub hu bn; cstep1 hsub hu bi; cstep1 hsub hu fvRaw
                refine wp_adopt_expr hsub hu ?_ ?_
                · intro ec _ he; refine wp_try_err ?_
                  cdec hsub he; cdec hsub he; cdec hsub he; cstep0 hsub he; cstep0 hsub he
                  exact wp_lctx_restore hsub he fun _ _ h => h
                · intro _ _ hu; refine wp_try_ok ?_
                  let Pfv (x : Tup Val inferT3i) (m4 : Mem 64) : Prop :=
                    if x.2.2.2.1 = 0#32 then
                      mTcFailOom Γc tc (fun ec => cDec Γc rt rawT1 (cDec Γc rt dt (cDec Γc rt dRaw
                        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud', us', ())
                          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, x.1, x.2.1, ())
                            (inferLctxRestore Γc rt tc sh sn
                              (fun m'' => Q (false, 0#64, ec, ()) m''))))))) m4
                    else cGet Γc e 2#32 (fun eb => cDec Γc rt rawT1 (cDec Γc rt dt
                      (cDec Γc rt dRaw (leanTcInferPiLoop Γc rt tc st sh sn io Q n
                        eb x.1 x.2.1 x.2.2.1 ud' us' uc')))) m4
                  refine wp_join_group Pfv ?_ ?_
                  · rintro _ ⟨fd', fs', fc', okF, ⟨⟩⟩ m4 hf; dsimp only [Blocks.get, Pfv] at hf ⊢
                    by_cases hokF : okF = 0#32
                    · rw [ite_eq_left hokF] at hf; subst hokF; sym => fsteps; ftactic =>
                        refine wp_tc_fail hsub hf fun ec _ hf => ?_
                        cdec hsub hf; cdec hsub hf; cdec hsub hf; cstep0 hsub hf; cstep0 hsub hf
                        exact wp_lctx_restore hsub hf fun _ _ h => h
                    · rw [ite_eq_right hokF] at hf; sym => fsteps; ftactic =>
                        cstep1 hsub hf eb; cdec hsub hf; cdec hsub hf; cdec hsub hf
                        exact ih (n, eb, fd', fs', fc', ud', us', uc') _ (Nat.lt_succ_self n) hf
                  · intro Jf hJf
                    refine wp_join_group (fun (x : Tup Val inferT3i) m4 =>
                      cDec Γc rt 1#64 (Pfv x) m4)
                      (fun _ x _ hx => by cdec hsub hx; exact hJf x _ hx) ?_
                    intro Jd hJd
                    exact wp_obj_vec_push_owned hsub hu
                      (fun fd' fs' fc' _ hf => hJd (fd', fs', fc', 0#32, ()) _ hf)
                      (fun fd' fs' fc' _ ho => hJd (fd', fs', fc', 1#32, ()) _ ho)
            · intro Ju hJu
              exact wp_obj_vec_push_owned hsub hInv
                (fun ud' us' uc' _ hf => hJu (ud', us', uc', 0#32, ()) _ hf)
                (fun ud' us' uc' _ ho => hJu (ud', us', uc', 1#32, ()) _ ho)
    · rw [ite_eq_right htag] at hInv; sym => fsteps; ftactic =>
        cstep1 hsub hInv bRaw; refine wp_adopt_expr hsub hInv ?_ ?_
        · intro ec _ he; refine wp_try_err ?_
          cstep0 hsub he; cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
        · intro _ _ hInv; refine wp_try_ok ?_
          cstepE hsub hInv okBt bt errBt; cases okBt
          · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
            cdec hsub hInv; cstep0 hsub hInv; cstep0 hsub hInv
            exact wp_lctx_restore hsub hInv fun _ _ h => h
          simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
          dsimp only [inferEnsureSortCall] at hInv; cstep1 hsub hInv rawS
          refine wp_adopt_tc_res hsub hInv ?_ ?_
          · intro ec _ he; refine wp_try_err ?_
            cdec hsub he; cdec hsub he; cstep0 hsub he; cstep0 hsub he
            exact wp_lctx_restore hsub he fun _ _ h => h
          · intro _ _ hInv; refine wp_try_ok ?_
            cstep1 hsub hInv sl; cstep0 hsub hInv; rcases hInv with ⟨k0, hk0⟩
            let cleanTail (rl : BitVec 64) (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
              cDec Γc rt rl (cDec Γc rt rawS (cDec Γc rt bt (cDec Γc rt bRaw
                (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                  (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                    (inferLctxRestore Γc rt tc sh sn (fun m'' => Q res m''))))))) m'
            refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
              (fun s => (s.2.2, s.2.1, ())) (fun s => s.1)
              (fun s mi => leanTcInferPiImaxLoop Γc rt tc st ud
                (fun rLvl => cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, rLvl, ()) (fun resRaw =>
                  mAdoptExpr Γc tc resRaw
                    (fun ec => cleanTail 1#64 (false, 0#64, ec, ()))
                    (fun res => cleanTail 1#64 (true, res, 0#32, ()))))
                (fun rLvl ec => cleanTail rLvl (false, 0#64, ec, ())) s.1 s.2.1 s.2.2 mi)
              (fun L2 hL2 => hL2 (k0, fs, sl) _ hk0) ?_
            rintro L2 ⟨k, i, rLvl⟩ mi hIm ih2; dsimp only [Blocks.get]
            cases k with | zero => exact hIm.elim | succ k =>
            dsimp only [leanTcInferPiImaxLoop] at hIm; cases hgt : (0#64 : BitVec 64).ult i
            · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hIm; sym => fsteps; ftactic =>
                cstep1 hsub hIm resRaw; refine wp_adopt_expr hsub hIm ?_ ?_
                · intro ec _ he
                  cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he
                  cstep0 hsub he; cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
                · intro _ _ ho
                  cdec hsub ho; cdec hsub ho; cdec hsub ho; cdec hsub ho
                  cstep0 hsub ho; cstep0 hsub ho; exact wp_lctx_restore hsub ho fun _ _ h => h
            · simp only [hgt, ↓reduceIte] at hIm
              rcases hIm with ⟨pool, Rp, hmp, ui, Rui, hmui, hIm⟩; sym => fsteps; ftactic =>
                clear hmp hmui; cstep1 hsub hIm nxtRaw; refine wp_adopt_expr hsub hIm ?_ ?_
                · intro ec _ he; refine wp_try_err ?_
                  cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he
                  cstep0 hsub he; cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
                · intro _ _ ho; refine wp_try_ok ?_
                  refine wp_move_assign hsub ho fun _ ho => ?_
                  exact ih2 (k, i - 1#64, nxtRaw) _ (Nat.lt_succ_self k) ho

theorem lean__tc_infer_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferAppSpec Γc xs m Q X → Func.wp Γ lean__tc_infer_app.body xs m Q X := by
  dsimp [lean__tc_infer_app]; rintro ⟨rt, tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_app_body; dsimp only [leanTcInferAppSpec] at h
  cases io
  · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
      cstep1 hsub h fn; cstepE hsub h ok0 ft0 err0; cases ok0
      · simp only [↓reduceIte] at h; refine wp_try_err ?_; exact h
      simp only [Bool.true_eq_false, ↓reduceIte] at h; refine wp_try_ok ?_
      dsimp only [inferEnsurePiCall] at h; cstep1 hsub h rawPi
      refine wp_adopt_tc_res hsub h ?_ ?_
      · intro ec _ he; refine wp_try_err ?_; cdec hsub he; exact he
      · intro _ _ h; refine wp_try_ok ?_
        cstep1 hsub h arg; cstepE hsub h okA aType errA; cases okA
        · simp only [↓reduceIte] at h; refine wp_try_err ?_
          cdec hsub h; cdec hsub h; exact h
        simp only [Bool.true_eq_false, ↓reduceIte] at h; refine wp_try_ok ?_
        cstep1 hsub h dType
        let dec3 (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
          cDec Γc rt aType (cDec Γc rt rawPi (cDec Γc rt ft0 (fun m'' => Q res m''))) m'
        refine wp_join_group (fun (eq, ()) m3 =>
          if eq = false then
            mTcFail Γc tc 10#32 e aType 0#64 (fun ec => dec3 (false, 0#64, ec, ())) m3
          else cGet Γc rawPi 2#32 (fun fb =>
            cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, fb, arg, ()) (fun resRaw =>
              mAdoptExpr Γc tc resRaw (fun ec => dec3 (false, 0#64, ec, ()))
                (fun res => dec3 (true, res, 0#32, ())))) m3) ?_ ?_
        · rintro _ ⟨eq, ⟨⟩⟩ m3 heq; cases eq
          · simp only [↓reduceIte] at heq; sym => fsteps; ftactic =>
              refine wp_tc_fail hsub heq fun ec _ heq => ?_
              cdec hsub heq; cdec hsub heq; cdec hsub heq; exact heq
          · simp only [Bool.true_eq_false, ↓reduceIte] at heq; sym => fsteps; ftactic =>
              cstep1 hsub heq fb; cstep1 hsub heq resRaw; refine wp_adopt_expr hsub heq ?_ ?_
              · intro ec _ he; cdec hsub he; cdec hsub he; cdec hsub he; exact he
              · intro _ _ ho; cdec hsub ho; cdec hsub ho; cdec hsub ho; exact ho
        · intro Jeq hJeq; cstep1 hsub h er; by_cases her : er ≠ 0#32
          · rw [ite_eq_left her] at h; rcases h with ⟨prevEr, Rer, hmer, h⟩
            sym => fsteps_nogrp; ftactic =>
              refine wp_is_def_eq_call hsub (h _ (by framecalc)) ?_ ?_
              · intro ec _ he; clear hmer; rcases he with ⟨o32, R32, hm32, he⟩
                sym => fsteps; ftactic =>
                  refine wp_cCall hsub (he _ (by framecalc)) ?_; clear he hm32
                  rintro _ _ he; cdec hsub he; cdec hsub he; exact he
              · intro b _ ho; clear hmer; rcases ho with ⟨o32, R32, hm32, ho⟩
                sym => fsteps; ftactic => apply ho; framecalc
          · rw [ite_eq_right her] at h; cnot her; sym => fsteps_nogrp; ftactic =>
              refine wp_is_def_eq_call hsub h ?_ ?_
              · intro ec _ he; sym => fsteps; ftactic =>
                  cdec hsub he; cdec hsub he; cdec hsub he; exact he
              · intro b _ ho; sym => fsteps; ftactic => exact ho
  · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps_nogrp; ftactic =>
      refine wp_collect_app_args hsub h ?_
      intro data nargs _ fRaw _ hf; by_cases hf0 : fRaw = 0#64
      · rw [ite_eq_left hf0] at hf; subst hf0; sym => fsteps; ftactic =>
          refine wp_tc_fail hsub hf fun ec _ hf => ?_; cstep0 hsub hf; exact hf
      rw [ite_eq_right hf0] at hf; sym => fsteps; ftactic =>
        cstepE hsub hf okF fType0 errF; cases okF
        · simp only [↓reduceIte] at hf; refine wp_try_err ?_; cstep0 hsub hf; exact hf
        simp only [Bool.true_eq_false, ↓reduceIte] at hf; rcases hf with ⟨n0, hn0⟩
        refine wp_try_ok ?_
        refine wp_while_record_mem (ts := t3) (α := Nat × BitVec 64 × BitVec 64 × BitVec 64)
          (fun s => (s.2.2.2, s.2.2.1, s.2.1, ())) (fun s => s.1)
          (fun s ml => leanTcInferAppLoop Γc rt tc e data nargs Q s.1 s.2.1 s.2.2.1 s.2.2.2 ml)
          (fun L hL => hL (n0, 0#64, 0#64, fType0) _ hn0) ?_
        rintro L ⟨n, i, j, fType⟩ ml hInv ih; dsimp only [Blocks.get]
        cases n with | zero => exact hInv.elim | succ n =>
        dsimp only [leanTcInferAppLoop] at hInv; cases hlt : i.ult nargs
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
            cstep1 hsub hInv resRaw; refine wp_adopt_expr hsub hInv ?_ ?_
            · intro ec _ he; cdec hsub he; cstep0 hsub he; exact he
            · intro _ _ ho; cdec hsub ho; cstep0 hsub ho; exact ho
        · simp only [hlt, ↓reduceIte] at hInv; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun (x : Tup Val t2) m2 =>
              leanTcInferAppLoop Γc rt tc e data nargs Q n (i + 1#64) x.2.1 x.1 m2)
              (fun _ x _ hx => by
                sym => fsteps; ftactic =>
                  exact ih (n, i + 1#64, x.2.1, x.1) _ (Nat.lt_succ_self n) hx) ?_
            intro Jnx hJnx; cstep1 hsub hInv tag; by_cases ht7 : tag = 7#32
            · rw [ite_eq_left ht7] at hInv; subst ht7; sym => fsteps; ftactic =>
                cstep1 hsub hInv b; cstep0 hsub hInv; cdec hsub hInv; exact hJnx (b, j, ()) _ hInv
            · rw [ite_eq_right ht7] at hInv; sym => fsteps; ftactic =>
                cstep1 hsub hInv instRaw; refine wp_adopt_expr hsub hInv ?_ ?_
                · intro ec _ he; refine wp_try_err ?_
                  cdec hsub he; cstep0 hsub he; exact he
                · intro _ _ hInv; refine wp_try_ok ?_
                  refine wp_move_assign hsub hInv fun _ hInv => ?_
                  dsimp only [inferEnsurePiCall] at hInv; cstep1 hsub hInv rawPi
                  refine wp_adopt_tc_res hsub hInv ?_ ?_
                  · intro ec _ he; refine wp_try_err ?_
                    cdec hsub he; cstep0 hsub he; exact he
                  · intro _ _ hInv; refine wp_try_ok ?_
                    refine wp_move_assign hsub hInv fun _ hInv => ?_
                    cstep1 hsub hInv b; cstep0 hsub hInv; cdec hsub hInv
                    exact hJnx (b, i, ()) _ hInv

theorem lean__tc_infer_let_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferLetSpec Γc xs m Q X → Func.wp Γ lean__tc_infer_let.body xs m Q X := by
  dsimp [lean__tc_infer_let]; rintro ⟨rt, tc, e0, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_let_body; dsimp only [leanTcInferLetSpec, inferLctxSave] at h
  rcases h with ⟨st, R0, hm0, sh, R1, hm1, sn, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm0 hm1 hm2; cstep0 hsub h; rcases h with ⟨n0, hn0⟩
    refine wp_while_record_mem (ts := t4) (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
      (fun s => (s.2.2.1, s.2.2.2.1, s.2.2.2.2, s.2.1, ())) (fun s => s.1)
      (fun s ml => leanTcInferLetLoop Γc rt tc st sh sn io Q s.1 s.2.1 s.2.2.1 s.2.2.2.1
        s.2.2.2.2 ml)
      (fun L hL => hL (n0, e0, 0#64, 0#64, 0#64) _ hn0) ?_
    rintro L ⟨n, e, fd, fs, fc⟩ ml hInv ih; dsimp only [Blocks.get]
    cases n with | zero => exact hInv.elim | succ n =>
    dsimp only [leanTcInferLetLoop] at hInv
    cstep1 hsub hInv tag; by_cases htag : tag = 8#32
    · rw [ite_eq_left htag] at hInv; subst htag; sym => fsteps; ftactic =>
        cstep1 hsub hInv lTy; cstep1 hsub hInv tyRaw
        refine wp_adopt_expr hsub hInv ?_ ?_
        · intro ec _ he; refine wp_try_err ?_
          cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
        · intro _ _ hInv; refine wp_try_ok ?_
          cstep1 hsub hInv lVal; cstep1 hsub hInv valRaw
          refine wp_adopt_expr hsub hInv ?_ ?_
          · intro ec _ he; refine wp_try_err ?_
            cdec hsub he; cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
          · intro _ _ hInv; refine wp_try_ok ?_
            let Pchk (m3 : Mem 64) : Prop :=
              cGet Γc e 0#32 (fun ln => cCall1 Γc "lk_lctx_mk_ldecl_fresh" inferT6 i64
                (rt, tc + 8#64, st + 24#64, ln, tyRaw, valRaw, ()) (fun fvRaw =>
                  mAdoptExpr Γc tc fvRaw
                    (fun ec => cDec Γc rt valRaw (cDec Γc rt tyRaw
                      (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                        (inferLctxRestore Γc rt tc sh sn
                          (fun m'' => Q (false, 0#64, ec, ()) m'')))))
                    (fun fv => inferObjVecPush Γc rt fd fs fc fv
                      (fun d' s' _ => cDec Γc rt 1#64 (mTcFailOom Γc tc (fun ec =>
                        cDec Γc rt valRaw (cDec Γc rt tyRaw
                          (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                            (inferLctxRestore Γc rt tc sh sn
                              (fun m'' => Q (false, 0#64, ec, ()) m'')))))))
                      (fun d' s' c' => cDec Γc rt 1#64 (cGet Γc e 3#32 (fun eb =>
                        cDec Γc rt valRaw (cDec Γc rt tyRaw
                          (leanTcInferLetLoop Γc rt tc st sh sn io Q n eb d' s' c')))))))) m3
            refine wp_join_group (fun () m3 => Pchk m3) ?_ ?_
            · rintro _ ⟨⟩ m3 hck; dsimp only [Blocks.get, Pchk] at hck ⊢
              sym => fsteps; ftactic =>
                cstep1 hsub hck ln; cstep1 hsub hck fvRaw
                refine wp_adopt_expr hsub hck ?_ ?_
                · intro ec _ he; refine wp_try_err ?_
                  cdec hsub he; cdec hsub he; cstep0 hsub he
                  exact wp_lctx_restore hsub he fun _ _ h => h
                · intro _ _ hck; refine wp_try_ok ?_
                  let Ppush (x : Tup Val inferT3i) (m4 : Mem 64) : Prop :=
                    if x.2.2.2.1 = 0#32 then
                      mTcFailOom Γc tc (fun ec => cDec Γc rt valRaw (cDec Γc rt tyRaw
                        (cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, x.1, x.2.1, ())
                          (inferLctxRestore Γc rt tc sh sn
                            (fun m'' => Q (false, 0#64, ec, ()) m''))))) m4
                    else cGet Γc e 3#32 (fun eb => cDec Γc rt valRaw (cDec Γc rt tyRaw
                      (leanTcInferLetLoop Γc rt tc st sh sn io Q n eb x.1 x.2.1 x.2.2.1))) m4
                  refine wp_join_group Ppush ?_ ?_
                  · rintro _ ⟨d', s', c', okP, ⟨⟩⟩ m4 hp; dsimp only [Blocks.get, Ppush] at hp ⊢
                    by_cases hok : okP = 0#32
                    · rw [ite_eq_left hok] at hp; subst hok; sym => fsteps; ftactic =>
                        refine wp_tc_fail hsub hp fun ec _ hp => ?_
                        cdec hsub hp; cdec hsub hp; cstep0 hsub hp
                        exact wp_lctx_restore hsub hp fun _ _ h => h
                    · rw [ite_eq_right hok] at hp; sym => fsteps; ftactic =>
                        cstep1 hsub hp eb; cdec hsub hp; cdec hsub hp
                        exact ih (n, eb, d', s', c') _ (Nat.lt_succ_self n) hp
                  · intro Jp hJp
                    refine wp_join_group (fun (x : Tup Val inferT3i) m4 =>
                      cDec Γc rt 1#64 (Ppush x) m4)
                      (fun _ x _ hx => by cdec hsub hx; exact hJp x _ hx) ?_
                    intro Jd hJd
                    exact wp_obj_vec_push_owned hsub hck
                      (fun d' s' c' _ hf => hJd (d', s', c', 0#32, ()) _ hf)
                      (fun d' s' c' _ ho => hJd (d', s', c', 1#32, ()) _ ho)
            · intro Jc hJc; cases io
              · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                  cstepE hsub hInv okTt tt errTt; cases okTt
                  · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
                    cdec hsub hInv; cdec hsub hInv; cstep0 hsub hInv
                    exact wp_lctx_restore hsub hInv fun _ _ h => h
                  simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
                  dsimp only [inferEnsureSortCall] at hInv; cstep1 hsub hInv rawTs
                  refine wp_adopt_tc_res hsub hInv ?_ ?_
                  · intro ec _ he; refine wp_try_err ?_
                    cdec hsub he; cdec hsub he; cdec hsub he; cstep0 hsub he
                    exact wp_lctx_restore hsub he fun _ _ h => h
                  · intro _ _ hInv; refine wp_try_ok ?_
                    cstepE hsub hInv okVt vt errVt; cases okVt
                    · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
                      cdec hsub hInv; cdec hsub hInv; cdec hsub hInv; cdec hsub hInv
                      cstep0 hsub hInv; exact wp_lctx_restore hsub hInv fun _ _ h => h
                    simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
                    refine wp_is_def_eq_call hsub hInv ?_ ?_
                    · intro ec _ he; sym => fsteps; ftactic =>
                        cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he
                        cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
                    · intro eq _ ho; cases eq
                      · simp only [↓reduceIte] at ho; sym => fsteps; ftactic =>
                          cstep1 hsub ho ln; refine wp_tc_fail hsub ho fun ec _ ho => ?_
                          cdec hsub ho; cdec hsub ho; cdec hsub ho; cdec hsub ho; cdec hsub ho
                          cstep0 hsub ho; exact wp_lctx_restore hsub ho fun _ _ h => h
                      · simp only [Bool.true_eq_false, ↓reduceIte] at ho; sym => fsteps; ftactic =>
                          cdec hsub ho; cdec hsub ho; cdec hsub ho; exact hJc () _ ho
              · simp only [Bool.true_eq_false, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
                  exact hInv
    · rw [ite_eq_right htag] at hInv; sym => fsteps; ftactic =>
        cstep1 hsub hInv bRaw; refine wp_adopt_expr hsub hInv ?_ ?_
        · intro ec _ he; refine wp_try_err ?_
          cstep0 hsub he; exact wp_lctx_restore hsub he fun _ _ h => h
        · intro _ _ hInv; refine wp_try_ok ?_
          cstepE hsub hInv okR0 r0 errR0; cases okR0
          · simp only [↓reduceIte] at hInv; refine wp_try_err ?_
            cdec hsub hInv; cstep0 hsub hInv; exact wp_lctx_restore hsub hInv fun _ _ h => h
          simp only [Bool.true_eq_false, ↓reduceIte] at hInv; refine wp_try_ok ?_
          cstep1 hsub hInv r1Raw; refine wp_adopt_expr hsub hInv ?_ ?_
          · intro ec _ he; refine wp_try_err ?_
            cdec hsub he; cdec hsub he; cstep0 hsub he
            exact wp_lctx_restore hsub he fun _ _ h => h
          · intro _ _ hInv; refine wp_try_ok ?_
            refine wp_lctx_mk_pi hsub hInv ?_ ?_
            · intro ec _ he
              cdec hsub he; cdec hsub he; cdec hsub he; cstep0 hsub he
              exact wp_lctx_restore hsub he fun _ _ h => h
            · intro res _ _ ho
              cdec hsub ho; cdec hsub ho; cdec hsub ho; cstep0 hsub ho
              exact wp_lctx_restore hsub ho fun _ _ h => h

theorem lean__tc_infer_proj_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferProjSpec Γc xs m Q X → Func.wp Γ lean__tc_infer_proj.body xs m Q X := by
  dsimp [lean__tc_infer_proj]; rintro ⟨rt, tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_proj_body; dsimp only [leanTcInferProjSpec] at h
  rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h sname; cstep1 hsub h idxNat; cstep1 hsub h pe
    cstepE hsub h ok0 ty0 err0; cases ok0
    · simp only [↓reduceIte] at h; refine wp_try_err ?_; exact h
    simp only [Bool.true_eq_false, ↓reduceIte] at h; refine wp_try_ok ?_
    dsimp only [inferWhnfCall] at h; cstep1 hsub h rawTy; refine wp_adopt_tc_res hsub h ?_ ?_
    · intro ec _ he; refine wp_try_err ?_; cdec hsub he; exact he
    · intro _ _ h; refine wp_try_ok ?_
      cstep1 hsub h idx; by_cases hbad : idx = 0xFFFFFFFFFFFFFFFF#64
      · rw [ite_eq_left hbad] at h; subst hbad; sym => fsteps; ftactic =>
          refine wp_tc_fail hsub h fun ec _ h => ?_; cdec hsub h; cdec hsub h; exact h
      rw [ite_eq_right hbad] at h; sym => fsteps_nogrp; ftactic =>
        refine wp_collect_app_args hsub h ?_
        intro data sz _ ind _ hp; dsimp only [leanTcInferProjAfterArgs] at hp
        by_cases hind0 : ind = 0#64
        · rw [ite_eq_left hind0] at hp; subst hind0; sym => fsteps; ftactic =>
            refine wp_tc_fail hsub hp fun ec _ hp => ?_
            cstep0 hsub hp; cdec hsub hp; cdec hsub hp; exact hp
        rw [ite_eq_right hind0] at hp; sym => fsteps; ftactic =>
          cstep1 hsub hp it; by_cases hit : it ≠ 4#32
          · rw [ite_eq_left hit] at hp; sym => fsteps; ftactic =>
              refine wp_tc_fail hsub hp fun ec _ hp => ?_
              cstep0 hsub hp; cdec hsub hp; cdec hsub hp; exact hp
          rw [ite_eq_right hit] at hp; cnot hit; sym => fsteps; ftactic =>
            cstep1 hsub hp indNm; refine wp_name_eq hsub hp fun eqN _ heq => ?_
            cases eqN
            · simp only [↓reduceIte] at heq; sym => fsteps; ftactic =>
                refine wp_tc_fail hsub heq fun ec _ heq => ?_
                cstep0 hsub heq; cdec hsub heq; cdec hsub heq; exact heq
            simp only [Bool.true_eq_false, ↓reduceIte] at heq; sym => fsteps_nogrp; ftactic =>
              refine wp_tc_find_cinfo hsub heq fun iInfo _ hii => ?_
              by_cases hii0 : iInfo = 0#64
              · rw [ite_eq_left hii0] at hii; subst hii0; sym => fsteps; ftactic =>
                  refine wp_tc_fail hsub hii fun ec _ hii => ?_
                  cstep0 hsub hii; cdec hsub hii; cdec hsub hii; exact hii
              rw [ite_eq_right hii0] at hii; sym => fsteps; ftactic =>
                cstep1 hsub hii isi; by_cases hisi : isi = 0#32
                · rw [ite_eq_left hisi] at hii; subst hisi; sym => fsteps; ftactic =>
                    refine wp_tc_fail hsub hii fun ec _ hii => ?_
                    cstep0 hsub hii; cdec hsub hii; cdec hsub hii; exact hii
                rw [ite_eq_right hisi] at hii; sym => fsteps; ftactic =>
                  cstep1 hsub hii iVal; cstep1 hsub hii hpr; by_cases hhpr : hpr = 0#32
                  · rw [ite_eq_left hhpr] at hii; subst hhpr; sym => fsteps; ftactic =>
                      refine wp_tc_fail hsub hii fun ec _ hii => ?_
                      cstep0 hsub hii; cdec hsub hii; cdec hsub hii; exact hii
                  rw [ite_eq_right hhpr] at hii; sym => fsteps; ftactic =>
                    cstep1 hsub hii npRaw; by_cases hnp : (npRaw &&& 1#64) = 0#64
                    · rw [ite_eq_left hnp] at hii; sym => fsteps; ftactic =>
                        refine wp_tc_fail hsub hii fun ec _ hii => ?_
                        cstep0 hsub hii; cdec hsub hii; cdec hsub hii; exact hii
                    rw [ite_eq_right hnp] at hii; by_cases hsz : sz ≠ npRaw >>> 1#64
                    · rw [ite_eq_left hsz] at hii; sym => fsteps; ftactic =>
                        refine wp_tc_fail hsub hii fun ec _ hii => ?_
                        cstep0 hsub hii; cdec hsub hii; cdec hsub hii; exact hii
                    rw [ite_eq_right hsz] at hii; cnot hsz; sym => fsteps; ftactic =>
                      cstep1 hsub hii ctors; sym => fsteps_nogrp; ftactic =>
                        let nparams := npRaw >>> 1#64
                        let clean (res : Tup Val tExpE) (m' : Mem 64) : Prop :=
                          cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                            (cDec Γc rt rawTy (cDec Γc rt ty0 (fun m'' => Q res m''))) m'
                        let invProj (m' : Mem 64) : Prop :=
                          mTcFail Γc tc 11#32 e 0#64 sname
                            (fun ec => clean (false, 0#64, ec, ())) m'
                        refine wp_join_group (fun (okC, ()) m8 =>
                          if okC = false then invProj m8
                          else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun ctorNm =>
                            inferTcFindCinfo Γc tc ctorNm (fun cInfo m9 =>
                              if cInfo = 0#64 then mTcFail Γc tc 1#32 e 0#64 ctorNm
                                (fun ec => clean (false, 0#64, ec, ())) m9
                              else cCall1 Γc "lk_cinfo_lparams" t1 i64 (cInfo, ()) (fun clp =>
                                cCall1 Γc "lk_list_length" t1 i64 (clp, ()) (fun nclp =>
                                cGet Γc ind 1#32 (fun indLvls1 =>
                                cCall1 Γc "lk_list_length" t1 i64 (indLvls1, ()) (fun nil m10 =>
                                  if nclp ≠ nil then invProj m10
                                  else cCall1 Γc "lk_cinfo_type" t1 i64 (cInfo, ()) (fun cTy =>
                                    cCall1 Γc "lk_cinfo_lparams" t1 i64 (cInfo, ()) (fun clp2 =>
                                    cGet Γc ind 1#32 (fun indLvls2 =>
                                    cCall1 Γc "lk_expr_instantiate_lparams" t5 i64
                                      (rt, pool, cTy, clp2, indLvls2, ()) (fun rRaw =>
                                        mAdoptExpr Γc tc rRaw
                                          (fun ec => clean (false, 0#64, ec, ()))
                                          (fun r m11 => ∃ n : Nat, leanTcInferProjParamsLoop Γc rt
                                            tc e sname pe data nparams idx
                                            (fun r' res => cDec Γc rt r' (clean res))
                                            n 0#64 r m11))))) m10)))) m9)) m8) ?_ ?_
                        · rintro _ ⟨okC, ⟨⟩⟩ m8 hct; cases okC
                          · simp only [↓reduceIte] at hct; sym => fsteps; ftactic =>
                              refine wp_tc_fail hsub hct fun ec _ hct => ?_
                              cstep0 hsub hct; cdec hsub hct; cdec hsub hct; exact hct
                          simp only [Bool.true_eq_false, ↓reduceIte] at hct
                          sym => fsteps; ftactic =>
                            cstep1 hsub hct ctorNm
                            refine wp_tc_find_cinfo hsub hct fun cInfo _ hci => ?_
                            by_cases hci0 : cInfo = 0#64
                            · rw [ite_eq_left hci0] at hci; subst hci0; sym => fsteps; ftactic =>
                                refine wp_tc_fail hsub hci fun ec _ hci => ?_
                                cstep0 hsub hci; cdec hsub hci; cdec hsub hci; exact hci
                            rw [ite_eq_right hci0] at hci; sym => fsteps; ftactic =>
                              cstep1 hsub hci clp; cstep1 hsub hci nclp
                              cstep1 hsub hci indLvls1; cstep1 hsub hci nil
                              by_cases hlp : nclp ≠ nil
                              · rw [ite_eq_left hlp] at hci; sym => fsteps; ftactic =>
                                  refine wp_tc_fail hsub hci fun ec _ hci => ?_
                                  cstep0 hsub hci; cdec hsub hci; cdec hsub hci; exact hci
                              rw [ite_eq_right hlp] at hci; cnot hlp; sym => fsteps; ftactic =>
                                cstep1 hsub hci cTy; cstep1 hsub hci clp2
                                cstep1 hsub hci indLvls2; cstep1 hsub hci rRaw
                                refine wp_adopt_expr hsub hci ?_ ?_
                                · intro ec _ he; refine wp_try_err ?_
                                  cstep0 hsub he; cdec hsub he; cdec hsub he; exact he
                                · intro _ _ ⟨n0, hn0⟩; refine wp_try_ok ?_
                                  refine wp_while_record_mem (ts := t2)
                                    (α := Nat × BitVec 64 × BitVec 64)
                                    (fun s => (s.2.2, s.2.1, ())) (fun s => s.1)
                                    (fun s ml => leanTcInferProjParamsLoop Γc rt tc e sname pe data
                                      nparams idx (fun r' res => cDec Γc rt r' (clean res))
                                      s.1 s.2.1 s.2.2 ml)
                                    (fun L1 hL1 => hL1 (n0, 0#64, rRaw) _ hn0) ?_
                                  rintro L1 ⟨n, i, r⟩ ml hP ih1; dsimp only [Blocks.get]
                                  cases n with | zero => exact hP.elim | succ n =>
                                  dsimp only [leanTcInferProjParamsLoop] at hP
                                  cases hlt1 : i.ult nparams
                                  · simp only [hlt1, Bool.false_eq_true, ↓reduceIte] at hP
                                    rcases hP with ⟨k0, hk0⟩; sym => fsteps_nogrp; ftactic =>
                                      refine wp_while_record_mem (ts := t2)
                                        (α := Nat × BitVec 64 × BitVec 64)
                                        (fun s => (s.2.2, s.2.1, ())) (fun s => s.1)
                                        (fun s m2 => leanTcInferProjFieldsLoop Γc rt tc e sname pe
                                          idx (fun r' res => cDec Γc rt r' (clean res))
                                          s.1 s.2.1 s.2.2 m2)
                                        (fun L2 hL2 => hL2 (k0, 0#64, r) _ hk0) ?_
                                      rintro L2 ⟨k, j, r2⟩ m2 hF ih2; dsimp only [Blocks.get]
                                      cases k with | zero => exact hF.elim | succ k =>
                                      dsimp only [leanTcInferProjFieldsLoop] at hF
                                      cases hlt2 : j.ult idx
                                      · simp only [hlt2, Bool.false_eq_true, ↓reduceIte] at hF
                                        sym => fsteps; ftactic =>
                                          dsimp only [inferWhnfCall] at hF; cstep1 hsub hF rawW
                                          refine wp_adopt_tc_res hsub hF ?_ ?_
                                          · intro ec _ he; refine wp_try_err ?_
                                            cdec hsub he; cstep0 hsub he; cdec hsub he; cdec hsub he
                                            exact he
                                          · intro _ _ ho; refine wp_try_ok ?_
                                            refine wp_move_assign hsub ho fun _ ho => ?_
                                            cstep1 hsub ho wt; by_cases hwt : wt ≠ 7#32
                                            · rw [ite_eq_left hwt] at ho; sym => fsteps; ftactic =>
                                                refine wp_tc_fail hsub ho fun ec _ ho => ?_
                                                cdec hsub ho; cstep0 hsub ho; cdec hsub ho
                                                cdec hsub ho; exact ho
                                            · rw [ite_eq_right hwt] at ho; cnot hwt
                                              sym => fsteps; ftactic =>
                                                cstep1 hsub ho dom; cstep0 hsub ho; cdec hsub ho
                                                cstep0 hsub ho; cdec hsub ho; cdec hsub ho; exact ho
                                      · simp only [hlt2, ↓reduceIte] at hF
                                        sym => fsteps; ftactic =>
                                          dsimp only [inferWhnfCall] at hF; cstep1 hsub hF rawW
                                          refine wp_adopt_tc_res hsub hF ?_ ?_
                                          · intro ec _ he; refine wp_try_err ?_
                                            cdec hsub he; cstep0 hsub he; cdec hsub he; cdec hsub he
                                            exact he
                                          · intro _ _ ho; refine wp_try_ok ?_
                                            refine wp_move_assign hsub ho fun _ ho => ?_
                                            cstep1 hsub ho wt; by_cases hwt : wt ≠ 7#32
                                            · rw [ite_eq_left hwt] at ho; sym => fsteps; ftactic =>
                                                refine wp_tc_fail hsub ho fun ec _ ho => ?_
                                                cdec hsub ho; cstep0 hsub ho; cdec hsub ho
                                                cdec hsub ho; exact ho
                                            rw [ite_eq_right hwt] at ho; cnot hwt
                                            sym => fsteps; ftactic =>
                                              cstep1 hsub ho body
                                              refine wp_join_group (fun (r3, ()) m3 =>
                                                leanTcInferProjFieldsLoop Γc rt tc e sname pe idx
                                                  (fun r' res => cDec Γc rt r' (clean res))
                                                  k (j + 1#64) r3 m3)
                                                (fun _ x _ hx => by
                                                  sym => fsteps; ftactic =>
                                                    exact ih2 (k, j + 1#64, x.1) _
                                                      (Nat.lt_succ_self k) hx) ?_
                                              intro Jf2 hJf2; cstep1 hsub ho hlb
                                              by_cases hlb0 : hlb ≠ 0#32
                                              · rw [ite_eq_left hlb0] at ho
                                                sym => fsteps; ftactic =>
                                                  cstep0 hsub ho; cstep1 hsub ho bi; cstep0 hsub ho
                                                  cstep1 hsub ho prRaw
                                                  refine wp_adopt_expr hsub ho ?_ ?_
                                                  · intro ec _ he; refine wp_try_err ?_
                                                    cdec hsub he; cstep0 hsub he; cdec hsub he
                                                    cdec hsub he; exact he
                                                  · intro _ _ ho; refine wp_try_ok ?_
                                                    cstep1 hsub ho nxtRaw
                                                    refine wp_adopt_expr hsub ho ?_ ?_
                                                    · intro ec _ he; refine wp_try_err ?_
                                                      cdec hsub he; cdec hsub he; cstep0 hsub he
                                                      cdec hsub he; cdec hsub he; exact he
                                                    · intro _ _ ho; refine wp_try_ok ?_
                                                      refine wp_move_assign hsub ho fun _ ho => ?_
                                                      cdec hsub ho; exact hJf2 (nxtRaw, ()) _ ho
                                              · rw [ite_eq_right hlb0] at ho; cnot hlb0
                                                sym => fsteps; ftactic =>
                                                  cstep0 hsub ho; cdec hsub ho
                                                  exact hJf2 (body, ()) _ ho
                                  · simp only [hlt1, ↓reduceIte] at hP; sym => fsteps; ftactic =>
                                      dsimp only [inferWhnfCall] at hP; cstep1 hsub hP rawW
                                      refine wp_adopt_tc_res hsub hP ?_ ?_
                                      · intro ec _ he; refine wp_try_err ?_
                                        cdec hsub he; cstep0 hsub he; cdec hsub he; cdec hsub he
                                        exact he
                                      · intro _ _ ho; refine wp_try_ok ?_
                                        refine wp_move_assign hsub ho fun _ ho => ?_
                                        cstep1 hsub ho wt; by_cases hwt : wt ≠ 7#32
                                        · rw [ite_eq_left hwt] at ho; sym => fsteps; ftactic =>
                                            refine wp_tc_fail hsub ho fun ec _ ho => ?_
                                            cdec hsub ho; cstep0 hsub ho; cdec hsub ho
                                            cdec hsub ho; exact ho
                                        rw [ite_eq_right hwt] at ho; cnot hwt
                                        sym => fsteps; ftactic =>
                                          cstep1 hsub ho body; rcases ho with ⟨ai, Rai, hmai, ho⟩
                                          sym => fsteps; ftactic =>
                                            clear hmai; cstep1 hsub ho nxtRaw
                                            refine wp_adopt_expr hsub ho ?_ ?_
                                            · intro ec _ he; refine wp_try_err ?_
                                              cdec hsub he; cstep0 hsub he; cdec hsub he
                                              cdec hsub he; exact he
                                            · intro _ _ ho; refine wp_try_ok ?_
                                              refine wp_move_assign hsub ho fun _ ho => ?_
                                              sym => fsteps; ftactic =>
                                                exact ih1 (n, i + 1#64, nxtRaw) _
                                                  (Nat.lt_succ_self n) ho
                        · intro Jct hJct; by_cases hcn : ctors = 0#64
                          · rw [ite_eq_left (Or.inl hcn)] at hii; subst hcn
                            sym => fsteps; ftactic => exact hii
                          by_cases hsc : (ctors &&& 1#64) ≠ 0#64
                          · rw [ite_eq_left (Or.inr hsc)] at hii
                            sym => fsteps; ftactic => exact hii
                          rw [ite_eq_right (fun hc => hc.elim hcn hsc)] at hii
                          have hsc0 : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not hsc
                          sym => fsteps; ftactic => exact hii

/-! ## 9. Thin `extern "C"` Wrapper WP Proofs (`5` fns) -/

theorem lk_tc_infer_lambda_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferLambdaSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_lambda.body xs m Q X := by
  dsimp [lk_tc_infer_lambda]; rintro ⟨tc, e0, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_lambda_body; dsimp only [lkTcInferLambdaSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0', Re, hme, h⟩
      by_cases he0 : e0' = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0' = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_pi_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferPiSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_pi.body xs m Q X := by
  dsimp [lk_tc_infer_pi]; rintro ⟨tc, e0, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_pi_body; dsimp only [lkTcInferPiSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0', Re, hme, h⟩
      by_cases he0 : e0' = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0' = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferAppSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_app.body xs m Q X := by
  dsimp [lk_tc_infer_app]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_app_body; dsimp only [lkTcInferAppSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0', Re, hme, h⟩
      by_cases he0 : e0' = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0' = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_let_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferLetSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_let.body xs m Q X := by
  dsimp [lk_tc_infer_let]; rintro ⟨tc, e0, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_let_body; dsimp only [lkTcInferLetSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0', Re, hme, h⟩
      by_cases he0 : e0' = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0' = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_proj_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferProjSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_proj.body xs m Q X := by
  dsimp [lk_tc_infer_proj]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_proj_body; dsimp only [lkTcInferProjSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0', Re, hme, h⟩
      by_cases he0 : e0' = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0' = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

/-! ## 10. Composable Step-Env & Combined `22/22` `Infer.lean` Step-WP Certificates -/

/-- All `10` remaining `Infer.lean` functions certified in this module. -/
@[expose] def lkTcInferRemFns : List Fn :=
  [ lean__tc_infer_lambda, lean__tc_infer_pi, lean__tc_infer_app, lean__tc_infer_let
  , lean__tc_infer_proj, lk_tc_infer_lambda, lk_tc_infer_pi, lk_tc_infer_app, lk_tc_infer_let
  , lk_tc_infer_proj ]

/-- One-step specification environment for the `10` remaining `Infer.lean` functions. -/
@[expose] def lkTcInferRemStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_infer_lambda", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferLambdaSpec Γc xs m Q X
  | "lean__tc_infer_pi", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferPiSpec Γc xs m Q X
  | "lean__tc_infer_app", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferAppSpec Γc xs m Q X
  | "lean__tc_infer_let", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferLetSpec Γc xs m Q X
  | "lean__tc_infer_proj", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferProjSpec Γc xs m Q X
  | "lk_tc_infer_lambda", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferLambdaSpec Γc xs m Q X
  | "lk_tc_infer_pi", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferPiSpec Γc xs m Q X
  | "lk_tc_infer_app", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferAppSpec Γc xs m Q X
  | "lk_tc_infer_let", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferLetSpec Γc xs m Q X
  | "lk_tc_infer_proj", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferProjSpec Γc xs m Q X
  | _, _, _ => False

/-- Combined one-step specification environment for ALL `22/22` functions of `Infer.lean`. -/
@[expose] def lkTcInferAllStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_infer_fvar", [.bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      leanTcInferFvarSpec Γc xs m Q X
  | "lean__tc_infer_lit", [.bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      leanTcInferLitSpec Γc xs m Q X
  | "lean__tc_infer_constant", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => leanTcInferConstantSpec Γc xs m Q X
  | "lean__tc_infer_lambda", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferLambdaSpec Γc xs m Q X
  | "lean__tc_infer_pi", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferPiSpec Γc xs m Q X
  | "lean__tc_infer_app", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferAppSpec Γc xs m Q X
  | "lean__tc_infer_let", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferLetSpec Γc xs m Q X
  | "lean__tc_infer_proj", [.bits 64, .bits 64, .bits 64, .bool], [.bool, .bits 64, .bits 32] =>
      leanTcInferProjSpec Γc xs m Q X
  | "lean__tc_infer_type_core", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => leanTcInferTypeCoreSpec Γc xs m Q X
  | "lean__tc_infer", [.bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      leanTcInferSpec Γc xs m Q X
  | "lean__tc_check", [.bits 64, .bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      leanTcCheckSpec Γc xs m Q X
  | "lk_tc_infer_fvar", [.bits 64, .bits 64], [.bits 64] => lkTcInferFvarSpec Γc xs m Q X
  | "lk_tc_infer_lit", [.bits 64, .bits 64], [.bits 64] => lkTcInferLitSpec Γc xs m Q X
  | "lk_tc_infer_constant", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferConstantSpec Γc xs m Q X
  | "lk_tc_infer_lambda", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferLambdaSpec Γc xs m Q X
  | "lk_tc_infer_pi", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferPiSpec Γc xs m Q X
  | "lk_tc_infer_app", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferAppSpec Γc xs m Q X
  | "lk_tc_infer_let", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferLetSpec Γc xs m Q X
  | "lk_tc_infer_proj", [.bits 64, .bits 64, .bits 32], [.bits 64] => lkTcInferProjSpec Γc xs m Q X
  | "lk_tc_infer_type_core", [.bits 64, .bits 64, .bits 32], [.bits 64] =>
      lkTcInferTypeCoreSpec Γc xs m Q X
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] => lkTcInferSpec Γc xs m Q X
  | "lk_tc_check", [.bits 64, .bits 64, .bits 64], [.bits 64] => lkTcCheckSpec Γc xs m Q X
  | _, _, _ => False

private theorem inferStep_cons {Γ S : Env} {f : Fn} {fs : List Fn}
    (hf : ∀ xs m Q X, S f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hfs : ∀ g ∈ fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ g ∈ f :: fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X :=
  fun _ hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs _)

theorem lkTcInferRem_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcInferRemFns, ∀ xs m Q X,
      lkTcInferRemStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  let c := @inferStep_cons Γ (lkTcInferRemStepEnv Γc)
  exact c (lean__tc_infer_lambda_wp Γ Γc hsub) <| c (lean__tc_infer_pi_wp Γ Γc hsub) <|
    c (lean__tc_infer_app_wp Γ Γc hsub) <| c (lean__tc_infer_let_wp Γ Γc hsub) <|
    c (lean__tc_infer_proj_wp Γ Γc hsub) <| c (lk_tc_infer_lambda_wp Γ Γc hsub) <|
    c (lk_tc_infer_pi_wp Γ Γc hsub) <| c (lk_tc_infer_app_wp Γ Γc hsub) <|
    c (lk_tc_infer_let_wp Γ Γc hsub) <| c (lk_tc_infer_proj_wp Γ Γc hsub) fun _ h => by cases h

theorem lkTcInferAll_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcInfer_fns, ∀ xs m Q X,
      lkTcInferAllStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  dsimp [lkTcInfer_fns, lkTcInferSrc_fns]
  let c := @inferStep_cons Γ (lkTcInferAllStepEnv Γc)
  exact c (lean__tc_infer_fvar_wp Γ Γc hsub) <| c (lean__tc_infer_lit_wp Γ Γc hsub) <|
    c (lean__tc_infer_constant_wp Γ Γc hsub) <| c (lean__tc_infer_lambda_wp Γ Γc hsub) <|
    c (lean__tc_infer_pi_wp Γ Γc hsub) <| c (lean__tc_infer_app_wp Γ Γc hsub) <|
    c (lean__tc_infer_let_wp Γ Γc hsub) <| c (lean__tc_infer_proj_wp Γ Γc hsub) <|
    c (lean__tc_infer_type_core_wp Γ Γc hsub) <| c (lean__tc_infer_wp Γ Γc hsub) <|
    c (lean__tc_check_wp Γ Γc hsub) <| c (lk_tc_infer_fvar_wp Γ Γc hsub) <|
    c (lk_tc_infer_lit_wp Γ Γc hsub) <| c (lk_tc_infer_constant_wp Γ Γc hsub) <|
    c (lk_tc_infer_lambda_wp Γ Γc hsub) <| c (lk_tc_infer_pi_wp Γ Γc hsub) <|
    c (lk_tc_infer_app_wp Γ Γc hsub) <| c (lk_tc_infer_let_wp Γ Γc hsub) <|
    c (lk_tc_infer_proj_wp Γ Γc hsub) <| c (lk_tc_infer_type_core_wp Γ Γc hsub) <|
    c (lk_tc_infer_wp Γ Γc hsub) <| c (lk_tc_check_wp Γ Γc hsub) fun _ h => by cases h

/-! ## 11. Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`nv_*`) & `#assert_std3` -/

/-- Environment extension linking one compiled `Fn` body into callee environment `Γ`. -/
@[expose] def inferEnvWithImpl (Γ : Env) (fn : Fn) : Env := fun f as bs xs m Q X =>
  if h : f = fn.name ∧ as = fn.as ∧ bs = fn.rs then
    Func.wp Γ fn.body (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
  else Γ f as bs xs m Q X

@[expose] def nvInferTc : BitVec 64 := 0x2000#64
@[expose] def nvInferSt : BitVec 64 := 0x2080#64
@[expose] def nvInferBuf : BitVec 64 := 0x2098#64
@[expose] def nvInferRt : BitVec 64 := 0x2100#64
@[expose] def nvInferPool : BitVec 64 := 0x2200#64
@[expose] def nvInferEnv : BitVec 64 := 0x2300#64
@[expose] def nvInferLam2 : BitVec 64 := 0x3002#64
@[expose] def nvInferLam1 : BitVec 64 := 0x3001#64
@[expose] def nvInferBody : BitVec 64 := 0x3000#64
@[expose] def nvInferDom : BitVec 64 := 0x3010#64
@[expose] def nvInferFv0 : BitVec 64 := 0x3020#64
@[expose] def nvInferFv1 : BitVec 64 := 0x3021#64
@[expose] def nvInferResPi : BitVec 64 := 0x5000#64
@[expose] def nvInferProjBad : BitVec 64 := 0x4000#64
@[expose] def nvInferSName : BitVec 64 := 0x4010#64
@[expose] def nvInferPe : BitVec 64 := 0x4020#64
@[expose] def nvInferIndC : BitVec 64 := 0x4030#64
@[expose] def nvInferIInfo : BitVec 64 := 0x4040#64
@[expose] def nvInferIVal : BitVec 64 := 0x4050#64
@[expose] def nvInferCtors : BitVec 64 := 0x4060#64
@[expose] def nvInferCtorNm : BitVec 64 := 0x4070#64
@[expose] def nvInferCInfo : BitVec 64 := 0x4080#64
@[expose] def nvInferLps1 : BitVec 64 := 0x4090#64
@[expose] def nvInferLps2 : BitVec 64 := 0x40A0#64
@[expose] def nvInferAppE : BitVec 64 := 0x4200#64
@[expose] def nvInferAppFn : BitVec 64 := 0x4210#64
@[expose] def nvInferAppArg : BitVec 64 := 0x4220#64
@[expose] def nvInferPiTy : BitVec 64 := 0x4230#64
@[expose] def nvInferArgTy : BitVec 64 := 0x4240#64
@[expose] def nvInferResApp : BitVec 64 := 0x5100#64

/-- Concrete 168-byte heap image at `nvInferTc = 0x2000` containing `LkTypeChecker` (`128` B),
`LkTcState.{rt, pool, env}` (`24` B at `0x2080`), and 2-slot `u64` vector buffer (`16` B at
`nvInferBuf = 0x2098`). -/
@[expose] def nvInferMemBytes (err er : BitVec 32) (b0 b1 : BitVec 64) : List UInt8 :=
  Int.toBytes 8 nvInferSt.toInt ++ Int.toBytes 8 (1#64 : BitVec 64).toInt ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++ List.replicate 12 0 ++
  Int.toBytes 4 er.toInt ++ List.replicate 32 0 ++ Int.toBytes 4 err.toInt ++
  List.replicate 52 0 ++ Int.toBytes 8 nvInferRt.toInt ++ Int.toBytes 8 nvInferPool.toInt ++
  Int.toBytes 8 nvInferEnv.toInt ++ Int.toBytes 8 b0.toInt ++ Int.toBytes 8 b1.toInt

@[expose] def nvInferPad : Mem 64 → Prop :=
  bytes (nvInferTc + 24#64) (List.replicate 12 0) ⋆
  bytes (nvInferTc + 40#64) (List.replicate 32 0) ⋆
  bytes (nvInferTc + 76#64) (List.replicate 52 0)

@[expose] def nvInferMemInv (err er : BitVec 32) (b0 b1 : BitVec 64) (m : Mem 64) : Prop :=
  (cell64 nvInferTc nvInferSt ⋆ cell64 (nvInferTc + 8#64) 1#64 ⋆
   cell64 (nvInferTc + 16#64) 0#64 ⋆ cell (t := i32) (nvInferTc + 36#64) er ⋆
   cell (t := i32) (nvInferTc + 72#64) err ⋆ cell64 nvInferSt nvInferRt ⋆
   cell64 (nvInferSt + 8#64) nvInferPool ⋆ cell64 (nvInferSt + 16#64) nvInferEnv ⋆
   cell64 nvInferBuf b0 ⋆ cell64 (nvInferBuf + 8#64) b1 ⋆ nvInferPad) m

private theorem infer_eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

/-- Constructive proof that `nvInferMemInv` holds on the explicit byte image
`(nvInferMemBytes err er b0 b1).At nvInferTc` (zero abstract `Mem 64` hypotheses!). -/
theorem nv_infer_mem_inv (err er : BitVec 32) (b0 b1 : BitVec 64) :
    nvInferMemInv err er b0 b1 ((nvInferMemBytes err er b0 b1).At nvInferTc) := by
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  have hc64 : ∀ a v, Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := fun _ _ => rfl
  have hc32 : ∀ a v, Eq ((Int.toBytes 4 v.toInt).At a) = cell (t := i32) a v := fun _ _ => by
    unfold cell; rfl
  have hb : ∀ a bs, Eq (bs.At a) = bytes a bs := fun _ _ => rfl
  have h0 : Eq ((nvInferMemBytes err er b0 b1).At nvInferTc) =
      (cell64 nvInferTc nvInferSt ⋆ (cell64 (nvInferTc + 8#64) 1#64 ⋆
       (cell64 (nvInferTc + 16#64) 0#64 ⋆ (bytes (nvInferTc + 24#64) (List.replicate 12 0) ⋆
       (cell (t := i32) (nvInferTc + 36#64) er ⋆
       (bytes (nvInferTc + 40#64) (List.replicate 32 0) ⋆
       (cell (t := i32) (nvInferTc + 72#64) err ⋆
       (bytes (nvInferTc + 76#64) (List.replicate 52 0) ⋆
       (cell64 nvInferSt nvInferRt ⋆ (cell64 (nvInferSt + 8#64) nvInferPool ⋆
       (cell64 (nvInferSt + 16#64) nvInferEnv ⋆ (cell64 nvInferBuf b0 ⋆
        cell64 (nvInferBuf + 8#64) b1)))))))))))) := by
    unfold nvInferMemBytes; simp only [List.append_assoc]
    refine infer_eq_sep_append (by simp [h8, h4]) (hc64 _ _) ?_; simp only [h8]
    refine infer_eq_sep_append (by simp [h8, h4]) (hc64 _ _) ?_
    simp only [h8, show nvInferTc + 8#64 + 8#64 = nvInferTc + 16#64 by decide]
    refine infer_eq_sep_append (by simp [h8, h4]) (hc64 _ _) ?_
    simp only [h8, show nvInferTc + 16#64 + 8#64 = nvInferTc + 24#64 by decide]
    refine infer_eq_sep_append (by simp [h8, h4]) (hb _ _) ?_
    simp only [List.length_replicate, show nvInferTc + 24#64 + 12#64 = nvInferTc + 36#64 by decide]
    refine infer_eq_sep_append (by simp [h8, h4]) (hc32 _ _) ?_
    simp only [h4, show nvInferTc + 36#64 + 4#64 = nvInferTc + 40#64 by decide]
    refine infer_eq_sep_append (by simp [h8, h4]) (hb _ _) ?_
    simp only [List.length_replicate, show nvInferTc + 40#64 + 32#64 = nvInferTc + 72#64 by decide]
    refine infer_eq_sep_append (by simp [h8, h4]) (hc32 _ _) ?_
    simp only [h4, show nvInferTc + 72#64 + 4#64 = nvInferTc + 76#64 by decide]
    refine infer_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvInferTc + 76#64 + 52#64 = nvInferSt by decide]
    refine infer_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine infer_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvInferSt + 8#64 + 8#64 = nvInferSt + 16#64 by decide]
    refine infer_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvInferSt + 16#64 + 8#64 = nvInferBuf by decide]
    refine infer_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]; exact hc64 _ _
  have hm := mem_at_cast h0; unfold nvInferMemInv nvInferPad; fperm hm

@[expose] def nvInferTag (e : BitVec 64) : BitVec 32 :=
  if e = nvInferLam2 ∨ e = nvInferLam1 then 6#32 else if e = nvInferIndC then 4#32 else 3#32

@[expose] def nvInferGet (e : BitVec 64) (i : BitVec 32) : BitVec 64 :=
  if e = nvInferLam2 ∧ i = 2#32 then nvInferLam1
  else if e = nvInferLam1 ∧ i = 2#32 then nvInferBody
  else if e = nvInferLam2 ∧ i = 0#32 then 1#64
  else if e = nvInferLam1 ∧ i = 0#32 then 3#64
  else if e = nvInferProjBad ∧ i = 0#32 then nvInferSName
  else if e = nvInferProjBad ∧ i = 1#32 then 1#64
  else if e = nvInferProjBad ∧ i = 2#32 then nvInferPe
  else if e = nvInferIndC ∧ i = 0#32 then nvInferSName
  else if e = nvInferIndC ∧ i = 1#32 then nvInferLps2
  else if e = nvInferAppE ∧ i = 0#32 then nvInferAppFn
  else if e = nvInferAppE ∧ i = 1#32 then nvInferAppArg
  else nvInferDom

@[expose] def nvInferCoreTy (e : BitVec 64) : BitVec 64 :=
  if e = nvInferPe then nvInferIndC
  else if e = nvInferAppFn then nvInferPiTy
  else if e = nvInferAppArg then nvInferArgTy else nvInferBody

@[expose] def nvInferFind (nm : BitVec 64) : BitVec 64 :=
  if nm = nvInferSName then nvInferIInfo else if nm = nvInferCtorNm then nvInferCInfo else 0#64

/-- Concrete callee environment exercising 2-iteration `infer_lambda`, `P1-03` lparams mismatch in
`infer_proj` (mutating concrete `tc->diag.err := 11#32`!), and `ScopedEagerReduce` (`eager_reduce
= 1#32` checked live during `lk_tc_is_def_eq`!) in `infer_app`. -/
@[expose] def nvInferΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] =>
      inferWr32 (xs.1 + 72#64) xs.2.1 (Q ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] => Q (nvInferTag xs.1, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] => Q (nvInferGet xs.1 xs.2.1, ()) m
  | "lk_expr_binder_info", [.bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_instantiate_rev", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (xs.2.1, ()) m
  | "lk_expr_instantiate1", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvInferResApp, ()) m
  | "lk_lctx_mk_cdecl_fresh",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      Q (if xs.2.2.2.1 = 1#64 then nvInferFv0 else nvInferFv1, ()) m
  | "lk_tc_vec_next_cap", [.bits 64, .bits 64], [.bits 64] => Q (2#64, ()) m
  | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvInferBuf, ()) m
  | "lk_tc_obj_vec_free", [.bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_tc_u64_vec_free", [.bits 64, .bits 64], [] => Q () m
  | "lk_expr_cheap_beta_reduce", [.bits 64, .bits 64], [.bits 64] => Q (xs.2.1, ()) m
  | "lk_lctx_mk_pi", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
      Q (if xs.2.2.1 = 2#64 ∧ xs.2.2.2.1 = nvInferBuf then nvInferResPi else 0#64, ()) m
  | "lean__tc_infer_type_core", [.bits 64, .bits 64, .bits 64, .bool],
      [.bool, .bits 64, .bits 32] => Q (true, nvInferCoreTy xs.2.2.1, 0#32, ()) m
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] => Q (xs.2.1, ()) m
  | "lk_tc_ensure_pi_core", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvInferPiTy, ()) m
  | "lk_tc_is_eager_reduce", [.bits 64], [.bits 32] =>
      Q (if xs.1 = nvInferAppArg then 1#32 else 0#32, ()) m
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      mRd32 (xs.1 + 36#64) (fun er => Q (if er = 1#32 then 1#32 else 0#32, ())) m
  | "lk_tc_to_proj_idx", [.bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_get_app_num_args", [.bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_env_find_rt", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (nvInferFind xs.2.2.2.1, ()) m
  | "lk_cinfo_is_induct", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_cinfo_val", [.bits 64], [.bits 64] => Q (nvInferIVal, ()) m
  | "lk_induct_val_has_projections", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_induct_val_nparams", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_induct_val_ctors", [.bits 64], [.bits 64] => Q (nvInferCtors, ()) m
  | "lk_list_head", [.bits 64], [.bits 64] => Q (nvInferCtorNm, ()) m
  | "lk_cinfo_lparams", [.bits 64], [.bits 64] => Q (nvInferLps1, ()) m
  | "lk_list_length", [.bits 64], [.bits 64] =>
      Q (if xs.1 = nvInferLps1 then 1#64 else 2#64, ()) m
  | _, _, _ => False

end

private theorem nv_retE {f : Sym} {as : List Ty} {xs : Tup Val as} {k : Post tExpE} {m : Mem 64}
    (v : BitVec 64)
    (heq : nvInferΓ f as tExpE xs m k (fun _ _ _ _ => False) = k (true, v, 0#32, ()) m)
    (h : k (true, v, 0#32, ()) m) : cCall nvInferΓ f as tExpE xs k m := cCall_intro (heq ▸ h)

private theorem nv_v64 {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k : Post [i64]} {m : Mem 64} (v : BitVec 64)
    (heq : nvInferΓ f as [i64] xs m k (fun _ _ _ _ => False) = k (v, ()) m)
    (h : k (v, ()) m) : cCall nvInferΓ f as [i64] xs k m := cCall_intro (heq ▸ h)

private theorem nv_v32 {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k : Post [i32]} {m : Mem 64} (v : BitVec 32)
    (heq : nvInferΓ f as [i32] xs m k (fun _ _ _ _ => False) = k (v, ()) m)
    (h : k (v, ()) m) : cCall nvInferΓ f as [i32] xs k m := cCall_intro (heq ▸ h)

private theorem nv_u {f : Sym} {as : List Ty} {xs : Tup Val as} {k : Post []} {m : Mem 64}
    (heq : nvInferΓ f as [] xs m k (fun _ _ _ _ => False) = k () m) (h : k () m) :
    cCall nvInferΓ f as [] xs k m := cCall_intro (heq ▸ h)

private theorem nv_d {rt o : BitVec 64} {k : Mem 64 → Prop} {m : Mem 64} (h : k m) :
    cDec nvInferΓ rt o k m := cCall_intro h

local macro "nv64" v:term : tactic => `(tactic| (apply nv_v64 $v; (focus rfl); try dsimp only))
local macro "nv32" v:term : tactic => `(tactic| (apply nv_v32 $v; (focus rfl); try dsimp only))
local macro "nvE" v:term : tactic => `(tactic| (apply nv_retE $v; (focus rfl); try dsimp only))
local macro "nvu" : tactic => `(tactic| (apply nv_u; (focus rfl); try dsimp only))

public section

/-- **Concrete Non-Vacuity Witness 1 (`nv_infer_lambda_multi_iter`):** executes BOTH compiled
`lk_tc_infer_lambda.body` and `lean__tc_infer_lambda.body` on concrete byte image
`(nvInferMemBytes 0 0 0 0).At nvInferTc` across a **2-binder nested lambda** (`nvInferLam2` →
`nvInferLam1` → `nvInferBody`), exercising **2 loop iterations**, concrete `ScopedObjVec` writes
(`nvInferBuf[0] := nvInferFv0`, `nvInferBuf[1] := nvInferFv1`), `ScopedLctxCtx` save/restore, and
returning concrete `nvInferResPi`! -/
theorem nv_infer_lambda_multi_iter (X : XPost) :
    Func.wp (inferEnvWithImpl nvInferΓ lean__tc_infer_lambda) lk_tc_infer_lambda.body
      (nvInferTc, nvInferLam2, 1#32, ()) ((nvInferMemBytes 0#32 0#32 0#64 0#64).At nvInferTc)
      (fun (r, ()) m' =>
        r = nvInferResPi ∧ nvInferMemInv 0#32 0#32 nvInferFv0 nvInferFv1 m') X := by
  have hmem := nv_infer_mem_inv 0#32 0#32 0#64 0#64
  generalize ((nvInferMemBytes 0#32 0#32 0#64 0#64).At nvInferTc) = m0 at hmem ⊢
  apply lk_tc_infer_lambda_wp _ _ (fun _ _ _ _ _ _ _ hp => hp)
  dsimp only [lkTcInferLambdaSpec, cWrapExpE, mTcRt]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferRt, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  refine cCall_intro ?_; rw [inferEnvWithImpl, dite_eq_left ⟨rfl, rfl, rfl⟩]
  apply lean__tc_infer_lambda_wp nvInferΓ nvInferΓ (fun _ _ _ _ _ _ _ hp => hp)
  dsimp only [leanTcInferLambdaSpec, inferLctxSave]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    1#64, _, by unfold nvInferMemInv at hmem; fperm hmem,
    0#64, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  nvu; refine ⟨3, ?_⟩
  -- Iteration 1 (`nvInferLam2`: cap 0 -> 2, writes `nvInferFv0` at `nvInferBuf + 0`)
  dsimp only [leanTcInferLambdaLoop]; nv32 6#32; rw [ite_eq_left rfl]
  nv64 nvInferDom; nv64 nvInferDom; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferDom ≠ 0#64)]
  rw [ite_eq_right (by decide : decide (1#32 ≠ 0#32) ≠ false)]
  nv64 1#64; nv32 0#32; nv64 nvInferFv0; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferFv0 ≠ 0#64)]
  dsimp only [inferObjVecPush]; rw [ite_eq_left rfl]
  rw [ite_eq_right (by decide : (0#64 + 1#64).ule 0#64 ≠ true)]
  nv64 2#64; rw [ite_eq_right (by decide : (2#64 : BitVec 64) ≠ 0#64)]
  nv64 nvInferBuf; rw [ite_eq_right (by decide : nvInferBuf ≠ 0#64)]
  rw [show nvInferBuf + 0#64 * 8#64 = nvInferBuf by decide]
  refine ⟨0#64, _, by unfold nvInferMemInv at hmem; fperm hmem, fun m1 hm1 => ?_⟩
  apply nv_d; nv64 nvInferLam1; apply nv_d
  -- Iteration 2 (`nvInferLam1`: sz 1 != cap 2, writes `nvInferFv1` at `nvInferBuf + 8`)
  nv32 6#32; rw [ite_eq_left rfl]
  nv64 nvInferDom; nv64 nvInferDom; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferDom ≠ 0#64)]
  rw [ite_eq_right (by decide : decide (1#32 ≠ 0#32) ≠ false)]
  nv64 3#64; nv32 0#32; nv64 nvInferFv1; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferFv1 ≠ 0#64)]
  dsimp only [inferObjVecPush]; rw [ite_eq_right (by decide : (0#64 + 1#64 : BitVec 64) ≠ 2#64)]
  rw [show nvInferBuf + (0#64 + 1#64) * 8#64 = nvInferBuf + 8#64 by decide]
  refine ⟨0#64, _, by fperm hm1, fun m2 hm2 => ?_⟩
  apply nv_d; nv64 nvInferBody; apply nv_d
  -- Loop exit (`nvInferBody`: tag 3 != 6, `lk_lctx_mk_pi(2, nvInferBuf) -> nvInferResPi`)
  nv32 3#32
  rw [ite_eq_right (by decide : (3#32 : BitVec 32) ≠ 6#32)]
  nv64 nvInferBody; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferBody ≠ 0#64)]
  nvE nvInferBody; rw [ite_eq_right (by decide : true ≠ false)]
  nv64 nvInferBody; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferBody ≠ 0#64)]
  dsimp only [inferLctxMkPi]; nv64 nvInferResPi
  rw [ite_eq_right (by decide : nvInferResPi ≠ 0#64)]
  apply nv_d; apply nv_d; apply nv_d; nvu
  refine ⟨1#64, 0#64, _, by fperm hm2, fun m3 hm3 => nv_d ?_⟩
  rw [ite_eq_right (by decide : true ≠ false)]
  refine cCall_intro ?_; rw [inferEnvWithImpl, dite_eq_right (by decide)]
  exact ⟨rfl, by unfold nvInferMemInv; fperm hm3⟩

/-- **Concrete Non-Vacuity Witness 2 (`nv_infer_proj_p1_03_lparams_err`):** executes BOTH compiled
`lk_tc_infer_proj.body` and `lean__tc_infer_proj.body` on concrete byte image
`(nvInferMemBytes 0 0 0 0).At nvInferTc`, reaching `WT27` `P1-03`'s lparams arity check
(`c_info.lparams().length() = 1 ≠ 2 = ind.const_levels().length()`), mutating concrete
`tc->diag.err := 11#32` (`LK_ERR_INVALID_PROJ`), and returning `0#64`! -/
theorem nv_infer_proj_p1_03_lparams_err (X : XPost) :
    Func.wp (inferEnvWithImpl nvInferΓ lean__tc_infer_proj) lk_tc_infer_proj.body
      (nvInferTc, nvInferProjBad, 1#32, ()) ((nvInferMemBytes 0#32 0#32 0#64 0#64).At nvInferTc)
      (fun (r, ()) m' => r = 0#64 ∧ nvInferMemInv 11#32 0#32 0#64 0#64 m') X := by
  have hmem := nv_infer_mem_inv 0#32 0#32 0#64 0#64
  generalize ((nvInferMemBytes 0#32 0#32 0#64 0#64).At nvInferTc) = m0 at hmem ⊢
  apply lk_tc_infer_proj_wp _ _ (fun _ _ _ _ _ _ _ hp => hp)
  dsimp only [lkTcInferProjSpec, cWrapExpE, mTcRt]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferRt, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  refine cCall_intro ?_; rw [inferEnvWithImpl, dite_eq_left ⟨rfl, rfl, rfl⟩]
  apply lean__tc_infer_proj_wp nvInferΓ nvInferΓ (fun _ _ _ _ _ _ _ hp => hp)
  dsimp only [leanTcInferProjSpec, mTcStPool]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferPool, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  nv64 nvInferSName; nv64 1#64; nv64 nvInferPe; nvE nvInferIndC
  rw [ite_eq_right (by decide : true ≠ false)]
  dsimp only [inferWhnfCall, mAdoptTcRes]; nv64 nvInferIndC
  refine ⟨0#32, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  dsimp only; rw [ite_eq_right (by decide : ¬(0#32 : BitVec 32) ≠ 0#32)]
  rw [ite_eq_right (by decide : nvInferIndC ≠ 0#64)]
  nv64 0#64; rw [ite_eq_right (by decide : (0#64 : BitVec 64) ≠ 0xFFFFFFFFFFFFFFFF#64)]
  dsimp only [collectAppArgsSpec]; nv64 0#64; rw [ite_eq_left rfl]
  dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_right (by decide : nvInferIndC ≠ 0#64)]
  nv32 4#32; rw [ite_eq_right (by decide : ¬(4#32 : BitVec 32) ≠ 4#32)]
  nv64 nvInferSName; dsimp only [inferNameEq]
  rw [ite_eq_left rfl, ite_eq_right (by decide : true ≠ false)]; dsimp only [inferTcFindCinfo]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferEnv, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  dsimp only; rw [ite_eq_left (by decide : nvInferEnv ≠ 0#64)]
  refine ⟨nvInferRt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferPool, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  nv64 nvInferIInfo; rw [ite_eq_right (by decide : nvInferIInfo ≠ 0#64)]
  nv32 1#32; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  nv64 nvInferIVal; nv32 1#32; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  nv64 1#64; rw [ite_eq_right (by decide : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64)]
  rw [ite_eq_right (by decide : ¬(0#64 : BitVec 64) ≠ 1#64 >>> 1#64)]
  nv64 nvInferCtors
  rw [ite_eq_right (by decide : ¬(nvInferCtors = 0#64 ∨ (nvInferCtors &&& 1#64) ≠ 0#64))]
  nv64 nvInferCtorNm; dsimp only [inferTcFindCinfo]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferEnv, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  dsimp only; rw [ite_eq_left (by decide : nvInferEnv ≠ 0#64)]
  refine ⟨nvInferRt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferPool, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  nv64 nvInferCInfo; rw [ite_eq_right (by decide : nvInferCInfo ≠ 0#64)]
  -- P1-03 check: `c_info.lparams().length() = 1#64 ≠ 2#64 = ind.const_levels().length()`!
  nv64 nvInferLps1; nv64 1#64; nv64 nvInferLps2; nv64 2#64
  rw [ite_eq_left (by decide : (1#64 : BitVec 64) ≠ 2#64)]; dsimp only [mTcFail]
  refine cCall_intro ?_; change inferWr32 (nvInferTc + 72#64) 11#32 _ m0
  refine ⟨0#32, _, by unfold nvInferMemInv at hmem; fperm hmem, fun m1 hm1 => ?_⟩
  refine ⟨11#32, _, by fperm hm1, ?_⟩
  dsimp only; rw [ite_eq_left (by decide : (11#32 : BitVec 32) ≠ 0#32)]
  nvu; apply nv_d; apply nv_d; rw [ite_eq_left rfl]; dsimp only [mTcEnsureErr]
  refine ⟨11#32, _, by fperm hm1, ?_⟩
  dsimp only; rw [ite_eq_right (by decide : ¬((11#32 : BitVec 32) = 0#32 ∧ 11#32 ≠ 0#32))]
  exact ⟨rfl, by unfold nvInferMemInv; fperm hm1⟩

/-- **Concrete Non-Vacuity Witness 3 (`nv_infer_app_eager_reduce`):** executes BOTH compiled
`lk_tc_infer_app.body` and `lean__tc_infer_app.body` with `infer_only = 0#32` on concrete byte image
`(nvInferMemBytes 0 0 0 0).At nvInferTc`, exercising `ScopedEagerReduce` live write
`tc->eager_reduce : 0#32 → 1#32 → 0#32` (observed by `lk_tc_is_def_eq`!), and returning concrete
`nvInferResApp`! -/
theorem nv_infer_app_eager_reduce (X : XPost) :
    Func.wp (inferEnvWithImpl nvInferΓ lean__tc_infer_app) lk_tc_infer_app.body
      (nvInferTc, nvInferAppE, 0#32, ()) ((nvInferMemBytes 0#32 0#32 0#64 0#64).At nvInferTc)
      (fun (r, ()) m' => r = nvInferResApp ∧ nvInferMemInv 0#32 0#32 0#64 0#64 m') X := by
  have hmem := nv_infer_mem_inv 0#32 0#32 0#64 0#64
  generalize ((nvInferMemBytes 0#32 0#32 0#64 0#64).At nvInferTc) = m0 at hmem ⊢
  apply lk_tc_infer_app_wp _ _ (fun _ _ _ _ _ _ _ hp => hp)
  dsimp only [lkTcInferAppSpec, cWrapExpE, mTcRt]
  refine ⟨nvInferSt, _, by unfold nvInferMemInv at hmem; fperm hmem,
    nvInferRt, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  refine cCall_intro ?_; rw [inferEnvWithImpl, dite_eq_left ⟨rfl, rfl, rfl⟩]
  apply lean__tc_infer_app_wp nvInferΓ nvInferΓ (fun _ _ _ _ _ _ _ hp => hp)
  dsimp only [leanTcInferAppSpec]
  rw [ite_eq_left (by decide : decide ((0#32 : BitVec 32) ≠ 0#32) = false)]
  nv64 nvInferAppFn; nvE nvInferPiTy; rw [ite_eq_right (by decide : true ≠ false)]
  dsimp only [inferEnsurePiCall, mAdoptTcRes]; nv64 nvInferPiTy
  refine ⟨0#32, _, by unfold nvInferMemInv at hmem; fperm hmem, ?_⟩
  dsimp only; rw [ite_eq_right (by decide : ¬(0#32 : BitVec 32) ≠ 0#32)]
  rw [ite_eq_right (by decide : nvInferPiTy ≠ 0#64)]
  nv64 nvInferAppArg; nvE nvInferArgTy; rw [ite_eq_right (by decide : true ≠ false)]
  nv64 nvInferDom; nv32 1#32; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨0#32, _, by unfold nvInferMemInv at hmem; fperm hmem, fun m1 hm1 => ?_⟩
  dsimp only [inferIsDefEqCall]; refine cCall_intro ?_
  change mRd32 (nvInferTc + 36#64) _ m1
  refine ⟨1#32, _, by fperm hm1, ?_⟩; dsimp only; rw [ite_eq_left rfl]
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32)]
  refine ⟨1#32, _, by fperm hm1, fun m2 hm2 => ?_⟩
  dsimp only; rw [ite_eq_right (by decide : decide ((1#32 : BitVec 32) = 1#32) ≠ false)]
  nv64 nvInferDom; nv64 nvInferResApp; dsimp only [mAdoptExpr]
  rw [ite_eq_right (by decide : nvInferResApp ≠ 0#64)]
  apply nv_d; apply nv_d; apply nv_d; rw [ite_eq_right (by decide : true ≠ false)]
  refine cCall_intro ?_; rw [inferEnvWithImpl, dite_eq_right (by decide)]
  exact ⟨rfl, by unfold nvInferMemInv; fperm hm2⟩

end

private theorem lkTcInferWp_std3_bundle : True := by
  let _ := @lean__tc_infer_lambda_wp; let _ := @lk_tc_infer_lambda_wp
  let _ := @lean__tc_infer_pi_wp; let _ := @lk_tc_infer_pi_wp
  let _ := @lean__tc_infer_app_wp; let _ := @lk_tc_infer_app_wp
  let _ := @lean__tc_infer_let_wp; let _ := @lk_tc_infer_let_wp
  let _ := @lean__tc_infer_proj_wp; let _ := @lk_tc_infer_proj_wp
  let _ := @lkTcInferRem_step_wp; let _ := @lkTcInferAll_step_wp
  let _ := @nv_infer_mem_inv; let _ := @nv_infer_lambda_multi_iter
  let _ := @nv_infer_proj_p1_03_lparams_err; let _ := @nv_infer_app_eager_reduce
  trivial

#assert_std3 lkTcInferWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
