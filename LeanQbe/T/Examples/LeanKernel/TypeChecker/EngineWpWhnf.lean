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
# Remaining `Whnf.lean` `c0++1` FrameCalc WP Proofs (`10` fns → `30/30 = 100%` of `Whnf.lean`)

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `C191`-clean) FrameCalc V2.10 `Func.wp Γ` verification closing ALL remaining
`10` functions of `TypeChecker/Whnf.lean` (`7` `namespace lean` implementations + `3` pinned
`extern "C"` C-ABI wrappers):
1. `lean__tc_reduce_proj_core` + `lk_tc_reduce_proj_core`
2. `lean__tc_whnf_core_cached` + `lk_tc_whnf_core_cached` (including multi-lambda β-reduction loop)
3. `lean__tc_reduce_bin_nat_op`, `lean__tc_reduce_pow`, `lean__tc_reduce_shiftLeft`,
   `lean__tc_reduce_bin_nat_pred`, `lean__tc_reduce_nat` + `lk_tc_reduce_nat`
4. Composable `lkTcWhnfRemStepEnv` (`10` fns) & `lkTcWhnfAllStepEnv` (`30/30` fns of `Whnf.lean`),
   concrete finite-`Mem 64` non-vacuity witnesses (`nv_*`), and `#assert_std3` bundle.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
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
    throwError "TypeChecker.EngineWpWhnf leaked forbidden imports: {bad.toList}"

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOE" hsub:ident hs:ident ok:ident hv:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $hv, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

local macro "crexit" hs:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _, hkr⟩ := $hs; sym => fsteps; ftactic => apply hkr; framecalc))

public section

/-! ## 1. Reusable `Whnf` CPS Combinators (`c0++1` `ScopedU64Vec`, `tc_get_cinfo`, `bname::eq`) -/

abbrev t2i3 : List Ty := [i64, i64, i32, i32, i32]
abbrev tBinNat : List Ty := [i64, i64, i32, i64, .bool]
abbrev tBinPred : List Ty := [i64, i64, i32, i64]

/-- `lean::tc_find_cinfo(tc, nm)`: `0#64` if `tc->st->env == nullptr`, else `lk_env_find_rt`. -/
@[expose] def whnfTcFindCinfo (Γc : Env) (tc nm : BitVec 64)
    (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 (st + 16#64) (fun env m0 =>
    if env ≠ 0#64 then
      mRd64 st (fun rt2 => mRd64 (st + 8#64) (fun pool2 =>
        cCall1 Γc "lk_env_find_rt" t4 i64 (rt2, pool2, env, nm, ()) k)) m0
    else k 0#64 m0)) m

/-- `lean::tc_get_cinfo(tc, nm)`: `tc_find_cinfo` + `LK_ERR_UNKNOWN_CONSTANT (1)` on null. -/
@[expose] def whnfTcGetCinfo (Γc : Env) (tc nm : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  whnfTcFindCinfo Γc tc nm (fun ci m1 =>
    if ci = 0#64 then mTcFail Γc tc 1#32 0#64 0#64 nm onErr m1 else onOk ci m1) m

/-- `bname::eq(pool, other)` (`a == b || lk_name_eq(pool, a, b) != 0`). -/
@[expose] def whnfNameEq (Γc : Env) (pool a b : BitVec 64)
    (k : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if a = b then k true m
  else cCall1 Γc "lk_name_eq" t3 i32 (pool, a, b, ()) (fun r => k (decide (r ≠ 0#32))) m

/-- `ScopedU64Vec::collect_app_rev_args(e)` on fresh empty vector (`m_mh = &__lk_rt->mh`). -/
@[expose] def whnfCollectAppRevArgs (Γc : Env) (mh e : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (e, ()) (fun n m1 =>
    if n = 0#64 then k 0#64 0#64 e m1
    else
      cCall1 Γc "lk_tc_u64_vec_alloc" t3 i64 (mh, 0#64, n, ()) (fun raw m2 =>
        if raw = 0#64 then k 0#64 0#64 0#64 m2
        else
          cCall1 Γc "lk_tc_u64_vec_fill_rev" t3 i64 (e, raw, n, ())
            (fun hd m3 => k raw n hd m3) m2) m1) m

/-! ## 2. `reduce_proj_core` CPS Spec (`2` fns) -/

/-- Continuation of `lean__tc_reduce_proj_core` after optional string-literal normalization. -/
@[expose] def leanTcReduceProjCoreBody (Γc : Env) (rt tc sname idx ownC cur : BitVec 64)
    (Q : Post tExpOE) (m0 : Mem 64) : Prop :=
  collectAppArgsSpec Γc rt cur (fun data sz mk m1 =>
    let cleanup (res : Tup Val tExpOE) (m2 : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt ownC (fun m' => Q res m')) m2
    if mk = 0#64 then mTcFailOom Γc tc (fun ec => cleanup (false, false, 0#64, ec, ())) m1
    else cTag Γc mk (fun mt m2 =>
      if mt ≠ 4#32 then cleanup (true, false, 0#64, 0#32, ()) m2
      else cGet Γc mk 0#32 (fun mkNm =>
        whnfTcGetCinfo Γc tc mkNm (fun ec => cleanup (false, false, 0#64, ec, ())) (fun ci =>
          cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (ci, ()) (fun isc m3 =>
            if isc = 0#32 then cleanup (true, false, 0#64, 0#32, ()) m3
            else cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun cval =>
              cCall1 Γc "lk_ctor_val_induct" t1 i64 (cval, ()) (fun indNm =>
                mTcStPool tc (fun _ pool =>
                  whnfNameEq Γc pool indNm sname (fun eqN m4 =>
                    if eqN = false then cleanup (true, false, 0#64, 0#32, ()) m4
                    else cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cval, ()) (fun npObj =>
                      cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npObj, ()) (fun np m5 =>
                        if idx.ult sz = true ∧ np.ult (sz - idx) = true then
                          mRd64 (data + (np + idx) * 8#64) (fun arg =>
                            cInc Γc arg (cleanup (true, true, arg, 0#32, ()))) m5
                        else cleanup (true, false, 0#64, 0#32, ()) m5)) m4)))) m3))) m2) m1) m0

@[expose] def leanTcReduceProjCoreSpec (Γc : Env) : Spec t5 tExpOE :=
  fun (rt, tc, c, sname, idx, ()) m Q _ =>
    cTag Γc c (fun ct m1 =>
      if ct = 9#32 then
        cGet Γc c 0#32 (fun lit =>
          cTag Γc lit (fun lt m2 =>
            if lt = 1#32 then
              cCall1 Γc "lk_str_lit_to_ctor" t2 i64 (rt, c, ()) (fun scRaw =>
                mAdoptExpr Γc tc scRaw
                  (fun ec => cDec Γc rt 1#64 (fun m' => Q (false, false, 0#64, ec, ()) m'))
                  (fun sc =>
                    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, sc, ())
                      (fun (okW, wc, errW, ()) m3 =>
                        if okW = false then
                          cDec Γc rt sc (cDec Γc rt 1#64
                            (fun m' => Q (false, false, 0#64, errW, ()) m')) m3
                        else
                          cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt sc
                            (leanTcReduceProjCoreBody Γc rt tc sname idx wc wc Q))) m3))) m2
            else leanTcReduceProjCoreBody Γc rt tc sname idx 1#64 c Q m2)) m1
      else leanTcReduceProjCoreBody Γc rt tc sname idx 1#64 c Q m1) m

@[expose] def lkTcReduceProjCoreSpec (Γc : Env) : Spec t4 [i64] :=
  fun (tc, c, sname, idx, ()) =>
    cWrapExpOE Γc "lean__tc_reduce_proj_core" t5 tc (fun rt => (rt, tc, c, sname, idx, ()))

/-! ## 3. `whnf_core_cached` CPS Spec (`2` fns) -/

/-- Fuel-bounded multi-lambda stripping loop inside `lean__tc_whnf_core_cached` (`APP` β-case):
`while (cur_f.binding_body().is_lambda() && m < num_args) { cur_f = cur_f.binding_body(); m++; }`.
-/
@[expose] def leanTcWhnfBetaLoop (Γc : Env) (numArgs : BitVec 64)
    (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, curF, mCnt, m =>
    cGet Γc curF 2#32 (fun body =>
      cTag Γc body (fun bt m1 =>
        if bt = 6#32 ∧ mCnt.ult numArgs = true then
          cGet Γc curF 2#32 (fun body2 =>
            leanTcWhnfBetaLoop Γc numArgs k n body2 (mCnt + 1#64)) m1
        else k curF mCnt m1)) m

/-- Post-branch cache-insert & `ScopedRecDepth` exit continuation of `lean__tc_whnf_core_cached`. -/
@[expose] def leanTcWhnfCoreCacheStore (Γc : Env) (rt tc st pool e : BitVec 64)
    (cr cp cache : Bool) (r : BitVec 64) (Q : Post tExpE) (m : Mem 64) : Prop :=
  if cache = true ∧ cr = false ∧ cp = false then
    cCall1 Γc "lk_expr_map_insert" t5 i32 (rt, pool, st + 88#64, e, r, ()) (fun ins m1 =>
      if ins = 2#32 then
        mTcFailOom Γc tc (fun ec =>
          cDec Γc rt r (scopedRecDepthExit tc (fun m' => Q (false, 0#64, ec, ()) m'))) m1
      else scopedRecDepthExit tc (fun m' => Q (true, r, 0#32, ()) m') m1) m
  else scopedRecDepthExit tc (fun m' => Q (true, r, 0#32, ()) m') m

/-- β-reduction post-loop continuation of `lean__tc_whnf_core_cached` (`APP` lambda head). -/
@[expose] def leanTcWhnfBetaCont (Γc : Env) (rt tc st pool e data sz f : BitVec 64)
    (cr cp cache : Bool) (Q : Post tExpE) (curF mCnt : BitVec 64) (m4 : Mem 64) : Prop :=
  let freeErr (ec : BitVec 32) (m2 : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt 1#64
      (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m2
  cGet Γc curF 2#32 (fun body =>
    cCall1 Γc "lk_expr_instantiate" t4 i64
      (rt, body, mCnt, data + (sz - mCnt) * 8#64, ()) (fun instRaw =>
        mAdoptExpr Γc tc instRaw (fun ec => cDec Γc rt f (freeErr ec)) (fun inst =>
          cCall1 Γc "lk_apply_rev_args" t4 i64 (rt, inst, data, sz - mCnt, ()) (fun appRaw =>
            mAdoptExpr Γc tc appRaw (fun ec => cDec Γc rt 1#64 (cDec Γc rt f (freeErr ec)))
              (fun appE =>
                cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE
                  (rt, tc, appE, cr, cp, false, ()) (fun (okB, rB, errB, ()) m5 =>
                    if okB = false then
                      cDec Γc rt appE (cDec Γc rt 1#64 (cDec Γc rt f (freeErr errB))) m5
                    else
                      cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt appE (cDec Γc rt 1#64
                        (cDec Γc rt f (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                          (leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache rB Q))))))
                        m5)))))) m4

/-- Non-lambda head continuation of `lean__tc_whnf_core_cached` (`APP` after `same` check). -/
@[expose] def leanTcWhnfSameCont (Γc : Env) (rt tc st pool e data sz f : BitVec 64)
    (cr cp cache : Bool) (Q : Post tExpE) (same : BitVec 32) (m4 : Mem 64) : Prop :=
  let freeErr (ec : BitVec 32) (m2 : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt 1#64
      (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m2
  if same = 2#32 then mTcFailOom Γc tc (fun ec => cDec Γc rt f (freeErr ec)) m4
  else if same ≠ 0#32 then
    cCall1 Γc "lk_tc_reduce_recursor" t2ii i64
      (tc, e, if cr then 1#32 else 0#32, if cp then 1#32 else 0#32, ()) (fun rawRr =>
        mAdoptTcOptRes Γc rt tc rawRr (fun ec => cDec Γc rt f (freeErr ec))
          (cInc Γc e (cDec Γc rt f (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
            (cDec Γc rt 1#64 (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m'))))))
          (fun rr =>
            cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, rr, cr, cp, false, ())
              (fun res => cDec Γc rt rr (cDec Γc rt f
                (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                  (cDec Γc rt 1#64 (scopedRecDepthExit tc (fun m' => Q res m')))))))) m4
  else
    cCall1 Γc "lk_apply_rev_args" t4 i64 (rt, f, data, sz, ()) (fun appRaw =>
      mAdoptExpr Γc tc appRaw (fun ec => cDec Γc rt 1#64 (freeErr ec)) (fun appE =>
        cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, appE, cr, cp, false, ())
          (fun (okA, rA, errA, ()) m5 =>
            if okA = false then cDec Γc rt appE (cDec Γc rt 1#64 (freeErr errA)) m5
            else cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt appE (cDec Γc rt 1#64
              (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                (leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache rA Q))))) m5))) m4

/-- Post-`collect_app_rev_args` body of `lean__tc_whnf_core_cached` (`APP` branch). -/
@[expose] def leanTcWhnfAppAfterVec (Γc : Env) (rt tc st pool e : BitVec 64) (cr cp cache : Bool)
    (Q : Post tExpE) (data sz f0 : BitVec 64) (m1 : Mem 64) : Prop :=
  let freeErr (ec : BitVec 32) (m2 : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt 1#64
      (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m2
  if f0 = 0#64 then mTcFailOom Γc tc freeErr m1
  else cCall Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, f0, cr, cp, ())
    (fun (okF, f, errF, ()) m2 =>
      if okF = false then freeErr errF m2
      else cTag Γc f (fun ft m3 =>
        if ft = 6#32 then
          ∃ n : Nat, leanTcWhnfBetaLoop Γc sz
            (leanTcWhnfBetaCont Γc rt tc st pool e data sz f cr cp cache Q) n f 1#64 m3
        else if f = f0 then
          leanTcWhnfSameCont Γc rt tc st pool e data sz f cr cp cache Q 1#32 m3
        else cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, f, f0, ())
          (leanTcWhnfSameCont Γc rt tc st pool e data sz f cr cp cache Q) m3) m2) m1

/-- `APP` branch of `lean__tc_whnf_core_cached` (β-reduction, recursor reduction, & head rebuild).
-/
@[expose] def leanTcWhnfCoreApp (Γc : Env) (rt tc st pool e : BitVec 64) (cr cp cache : Bool)
    (Q : Post tExpE) (m0 : Mem 64) : Prop :=
  whnfCollectAppRevArgs Γc rt e (leanTcWhnfAppAfterVec Γc rt tc st pool e cr cp cache Q) m0

/-- Post-cache-check tag dispatch (`FVAR`, `PROJ`, `APP`, `LET`) of `lean__tc_whnf_core_cached`. -/
@[expose] def leanTcWhnfCoreDisp (Γc : Env) (rt tc st pool e : BitVec 64) (tag : BitVec 32)
    (cr cp cache : Bool) (Q : Post tExpE) (m2 : Mem 64) : Prop :=
  let onErrR (ec : BitVec 32) (m' : Mem 64) : Prop :=
    cDec Γc rt 1#64 (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')) m'
  if tag = 1#32 then
    cCall Γc "lean__tc_whnf_fvar" t3bb tExpE (rt, tc, e, cr, cp, ())
      (fun res => scopedRecDepthExit tc (fun m' => Q res m')) m2
  else if tag = 11#32 then
    cCall Γc "lean__tc_reduce_proj" t3bb tExpOE (rt, tc, e, cr, cp, ())
      (fun (okP, hasP, mp, errP, ()) m3 =>
        if okP = false then onErrR errP m3
        else if hasP = true then
          cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, mp, cr, cp, false, ())
            (fun (okW, rw, errW, ()) m4 =>
              if okW = false then cDec Γc rt mp (onErrR errW) m4
              else cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt mp
                (leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache rw Q))) m4) m3
        else cInc Γc e (cDec Γc rt 1#64
          (leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache e Q)) m3) m2
  else if tag = 5#32 then
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m2
  else
    cGet Γc e 3#32 (fun lb =>
    cGet Γc e 2#32 (fun lv =>
    cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, lb, lv, ()) (fun instRaw =>
      mAdoptExpr Γc tc instRaw onErrR (fun inst =>
        cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, inst, cr, cp, false, ())
          (fun (okL, rl, errL, ()) m3 =>
            if okL = false then cDec Γc rt inst (onErrR errL) m3
            else cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt inst
              (leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache rl Q))) m3))))) m2

/-- Post-easy-tag body of `lean__tc_whnf_core_cached` (cache lookup, `FVAR`, `PROJ`, `APP`, `LET`).
-/
@[expose] def leanTcWhnfCoreAfterEasy (Γc : Env) (rt tc e : BitVec 64) (tag : BitVec 32)
    (cr cp cache : Bool) (Q : Post tExpE) (m0 : Mem 64) : Prop :=
  let onErr (ec : BitVec 32) (m' : Mem 64) : Prop :=
    scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m'
  mTcStPool tc (fun st pool m1 =>
    if cache = true then
      cCall0 Γc "lk_tc_sync_env" t1 (tc, ()) (
      cCall1 Γc "lk_expr_map_find" t4 i64 (rt, pool, st + 88#64, e, ()) (fun hit m2 =>
        if hit = 2#64 then mTcFailOom Γc tc onErr m2
        else if hit ≠ 0#64 then
          cInc Γc hit (scopedRecDepthExit tc (fun m' => Q (true, hit, 0#32, ()) m')) m2
        else leanTcWhnfCoreDisp Γc rt tc st pool e tag cr cp cache Q m2)) m1
    else leanTcWhnfCoreDisp Γc rt tc st pool e tag cr cp cache Q m1) m0

@[expose] def leanTcWhnfCoreCachedSpec (Γc : Env) : Spec t3bbb tExpE :=
  fun (rt, tc, e, cr, cp, cache, ()) m Q _ =>
    scopedRecDepthEnter Γc tc
      (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m')) (fun m0 =>
        cTag Γc e (fun tag m1 =>
          if tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
             tag = 6#32 ∨ tag = 9#32 then
            cInc Γc e (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m1
          else if tag = 10#32 then
            cGet Γc e 1#32 (fun inner =>
              cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE
                (rt, tc, inner, cr, cp, cache, ())
                (fun res => scopedRecDepthExit tc (fun m' => Q res m'))) m1
          else if tag = 1#32 then
            cCall1 Γc "lk_lctx_is_let_fvar" t2 i32 (tc + 8#64, e, ()) (fun il m2 =>
              if il = 0#32 then
                cInc Γc e (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m2
              else leanTcWhnfCoreAfterEasy Γc rt tc e tag cr cp cache Q m2) m1
          else leanTcWhnfCoreAfterEasy Γc rt tc e tag cr cp cache Q m1) m0) m

@[expose] def lkTcWhnfCoreCachedSpec (Γc : Env) : Spec t2i3 [i64] :=
  fun (tc, e, cr, cp, cache, ()) =>
    cWrapExpE Γc "lean__tc_whnf_core_cached" t3bbb tc
      (fun rt => (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), decide (cache ≠ 0#32), ()))

/-! ## 4. `Nat` Reduction Helpers (`reduce_bin_nat_op`, `reduce_pow`, `reduce_shiftLeft`,
`reduce_bin_nat_pred`, `reduce_nat`, `lk_tc_reduce_nat`: `6` fns) -/

@[expose] def leanTcReduceBinNatOpSpec (Γc : Env) : Spec tBinNat tExpOE :=
  fun (rt, tc, op, e, checkSize, ()) m Q _ =>
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun v1 m2 =>
        if v1 = 0#64 then cDec Γc rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a2, ()) (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun v2 m4 =>
              if v2 = 0#64 then
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else mTcStPool tc (fun _ pool =>
                cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                  (rt, pool, op, v1, v2, ()) (fun rRaw =>
                    mAdoptExpr Γc tc rRaw
                      (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                        (fun m' => Q (false, false, 0#64, ec, ()) m')))
                      (fun res m5 =>
                        let retOk (m6 : Mem 64) : Prop :=
                          cDec Γc rt arg2 (cDec Γc rt arg1
                            (fun m' => Q (true, true, res, 0#32, ()) m')) m6
                        if checkSize = true then
                          cGet Γc res 0#32 (fun lit => cGet Γc lit 0#32 (fun rnat =>
                            cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (rnat, ()) (fun nb =>
                              cCall1 Γc "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun okS m6 =>
                                if okS = 0#32 then
                                  mRd32 (tc + 72#64) (fun ec =>
                                    cDec Γc rt res (cDec Γc rt arg2 (cDec Γc rt arg1
                                      (fun m' => Q (false, false, 0#64, ec, ()) m')))) m6
                                else retOk m6)))) m5
                        else retOk m5))) m4) m3)) m2) m1))) m

@[expose] def leanTcReducePowSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, tc, e, ()) m Q _ =>
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun base m2 =>
        if base = 0#64 then cDec Γc rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a2, ()) (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun exp m4 =>
              if exp = 0#64 then
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else cCall1 Γc "lk_tc_get_count_arg" t2 i64 (tc, exp, ()) (fun k m5 =>
                let doPow (m6 : Mem 64) : Prop :=
                  mTcStPool tc (fun _ pool =>
                    cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                      (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
                        mAdoptExpr Γc tc rRaw
                          (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                            (fun m' => Q (false, false, 0#64, ec, ()) m')))
                          (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                            (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6
                if k = 0xFFFFFFFFFFFFFFFF#64 then
                  mRd32 (tc + 72#64) (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                    (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
                else if base ≠ 1#64 ∧ base ≠ 3#64 ∧ k ≠ 0#64 then
                  cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (base, ()) (fun bsz =>
                    mRd64 (tc + 112#64) (fun maxSz m6 =>
                      if (maxSz / k).ult bsz = true then
                        mTcFail Γc tc 16#32 0#64 0#64 0#64 (fun ec =>
                          cDec Γc rt arg2 (cDec Γc rt arg1
                            (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
                      else doPow m6)) m5
                else doPow m5) m4) m3)) m2) m1))) m

@[expose] def leanTcReduceShiftLeftSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, tc, e, ()) m Q _ =>
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun v m2 =>
        if v = 0#64 then cDec Γc rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a2, ()) (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun sh m4 =>
              let doShl (m5 : Mem 64) : Prop :=
                mTcStPool tc (fun _ pool =>
                  cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                    (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
                      mAdoptExpr Γc tc rRaw
                        (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                          (fun m' => Q (false, false, 0#64, ec, ()) m')))
                        (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                          (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5
              if sh = 0#64 then
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else if v ≠ 1#64 then
                cCall1 Γc "lk_tc_get_count_arg" t2 i64 (tc, sh, ()) (fun k m5 =>
                  if k = 0xFFFFFFFFFFFFFFFF#64 then
                    mRd32 (tc + 72#64) (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                      (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
                  else cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (v, ()) (fun bsz =>
                    mRd64 (tc + 112#64) (fun maxSz m6 =>
                      let extra := (k >>> 3#64) + 1#64
                      if maxSz.ult bsz = true ∨ (maxSz - bsz).ult extra = true then
                        mTcFail Γc tc 16#32 0#64 0#64 0#64 (fun ec =>
                          cDec Γc rt arg2 (cDec Γc rt arg1
                            (fun m' => Q (false, false, 0#64, ec, ()) m'))) m6
                      else doShl m6)) m5) m4
              else doShl m4) m3)) m2) m1))) m

@[expose] def leanTcReduceBinNatPredSpec (Γc : Env) : Spec tBinPred tExpOE :=
  fun (rt, tc, op, e, ()) m Q _ =>
    cGet Γc e 0#32 (fun ef => cGet Γc ef 1#32 (fun a1 =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a1, ()) (fun (ok1, arg1, err1, ()) m1 =>
      if ok1 = false then Q (false, false, 0#64, err1, ()) m1
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg1, ()) (fun v1 m2 =>
        if v1 = 0#64 then cDec Γc rt arg1 (fun m' => Q (true, false, 0#64, 0#32, ()) m') m2
        else cGet Γc e 1#32 (fun a2 =>
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a2, ()) (fun (ok2, arg2, err2, ()) m3 =>
            if ok2 = false then
              cDec Γc rt arg1 (fun m' => Q (false, false, 0#64, err2, ()) m') m3
            else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg2, ()) (fun v2 m4 =>
              if v2 = 0#64 then
                cDec Γc rt arg2 (cDec Γc rt arg1
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
              else mTcStPool tc (fun _ pool =>
                cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                  (rt, pool, op, v1, v2, ()) (fun rRaw =>
                    mAdoptExpr Γc tc rRaw
                      (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                        (fun m' => Q (false, false, 0#64, ec, ()) m')))
                      (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                        (fun m' => Q (true, true, res, 0#32, ()) m'))))) m4) m3)) m2) m1))) m

/-- Effective `ScopedNatDepth` frame limit decoded from bit-packed `tc->diag.pad`:
`cap_k10 = (nd >>> 20) &&& 0x3FF`; `0` uses default `24576`, else `cap_k10 <<< 10` (`≤ 1047552`). -/
@[expose] def scopedNatDepthLim (nd : BitVec 32) : BitVec 32 :=
  let cap := (nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32
  if cap = 0#32 then 24576#32 else cap <<< (10#32 : BitVec 32)

/-- `ScopedNatDepth` entry (checks `diag.err` at `+72` and `(diag.pad & 0xFFFFF) < lim` at `+76`,
incrementing `diag.pad` without charging `tc->rec_depth` or `tc->fuel`). -/
@[expose] def scopedNatDepthEnter (Γc : Env) (tc : BitVec 64)
    (onFail onOk : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd32 (tc + 72#64) (fun err m0 =>
    if err ≠ 0#32 then onFail m0
    else ∃ (nd : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (tc + 76#64) nd ⋆ R) m0 ∧
      if (nd &&& 0xFFFFF#32).ult (scopedNatDepthLim nd) = false then
        cCall0 Γc "lk_tc_set_err" [i64, i32, i64, i64, i64]
          (tc, 14#32, 0#64, 0#64, 0#64, ()) onFail m0
      else ∀ m1, (cell (t := i32) (tc + 76#64) (nd + 1#32) ⋆ R) m1 → onOk m1) m

/-- `ScopedNatDepth` destructor (`tc->diag.pad -= 1`). -/
@[expose] def scopedNatDepthExit (tc : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (nd : BitVec 32) (R : Mem 64 → Prop),
    (cell (t := i32) (tc + 76#64) nd ⋆ R) m ∧
    ∀ m', (cell (t := i32) (tc + 76#64) (nd - 1#32) ⋆ R) m' → k m'

/-- Body of `lean__tc_reduce_nat` (`Nat.succ` branch) inside `ScopedNatDepth`. -/
@[expose] def leanTcReduceNatSuccBody (Γc : Env) (rt tc e : BitVec 64) (Q : Post tExpOE)
    (m : Mem 64) : Prop :=
  let qExit (res : Tup Val tExpOE) : Mem 64 → Prop := scopedNatDepthExit tc (fun m' => Q res m')
  cGet Γc e 1#32 (fun a =>
    cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, a, ()) (fun (okA, arg, errA, ()) m5 =>
      if okA = false then qExit (false, false, 0#64, errA, ()) m5
      else cCall1 Γc "lk_expr_to_nat_val" t1 i64 (arg, ()) (fun v0 m6 =>
        if v0 = 0#64 then cDec Γc rt arg (qExit (true, false, 0#64, 0#32, ())) m6
        else mTcStPool tc (fun _ pool =>
          cCall1 Γc "lk_nat_succ" t3 i64 (rt, pool, v0, ()) (fun v1Raw =>
            mAdoptExpr Γc tc v1Raw
              (fun ec => cDec Γc rt arg (qExit (false, false, 0#64, ec, ())))
              (fun v1 =>
                cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (v1, ()) (fun nb =>
                  cCall1 Γc "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun okS m7 =>
                    if okS = 0#32 then
                      mRd32 (tc + 72#64) (fun ec => cDec Γc rt v1 (cDec Γc rt arg
                        (qExit (false, false, 0#64, ec, ())))) m7
                    else cCall1 Γc "lk_lit_mk_nat" t2 i64 (rt, v1, ()) (fun litRaw =>
                      mAdoptExpr Γc tc litRaw
                        (fun ec => cDec Γc rt 1#64 (cDec Γc rt arg
                          (qExit (false, false, 0#64, ec, ()))))
                        (fun lit =>
                          cCall1 Γc "lk_expr_mk_lit" t2 i64 (rt, lit, ()) (fun reRaw =>
                            mAdoptExpr Γc tc reRaw
                              (fun ec => cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt arg
                                (qExit (false, false, 0#64, ec, ())))))
                              (fun re => cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt arg
                                (qExit (true, true, re, 0#32, ())))))))) m7))))) m6) m5)) m

/-- Body of `lean__tc_reduce_nat` (binary `Nat.*` branch) inside `ScopedNatDepth`. -/
@[expose] def leanTcReduceNatBinBody (Γc : Env) (rt tc e : BitVec 64) (op : BitVec 32)
    (Q : Post tExpOE) (m : Mem 64) : Prop :=
  let qExit (res : Tup Val tExpOE) : Mem 64 → Prop := scopedNatDepthExit tc (fun m' => Q res m')
  if op = 2#32 ∨ op = 3#32 ∨ op = 4#32 then
    cCall Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (rt, tc, op, e, true, ()) qExit m
  else if op = 8#32 then
    cCall Γc "lean__tc_reduce_pow" t3 tExpOE (rt, tc, e, ()) qExit m
  else if op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨ op = 12#32 ∨
          op = 13#32 ∨ op = 15#32 then
    cCall Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (rt, tc, op, e, false, ()) qExit m
  else if op = 9#32 ∨ op = 10#32 then
    cCall Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (rt, tc, op, e, ()) qExit m
  else if op = 14#32 then
    cCall Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (rt, tc, e, ()) qExit m
  else qExit (true, false, 0#64, 0#32, ()) m

@[expose] def leanTcReduceNatSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, tc, e, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (e, ()) (fun nargs m1 =>
      if nargs = 1#64 then
        cGet Γc e 0#32 (fun f => cTag Γc f (fun ft m2 =>
          if ft ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m2
          else cGet Γc f 1#32 (fun lvls m3 =>
            if (lvls &&& 1#64) = 0#64 then Q (true, false, 0#64, 0#32, ()) m3
            else cGet Γc f 0#32 (fun fnm =>
              cCall1 Γc "lk_name_is_nat_op" t1 i32 (fnm, ()) (fun op m4 =>
                if op ≠ 1#32 then Q (true, false, 0#64, 0#32, ()) m4
                else scopedNatDepthEnter Γc tc
                  (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, false, 0#64, ec, ()) m'))
                  (leanTcReduceNatSuccBody Γc rt tc e Q) m4)) m3) m2)) m1
      else if nargs = 2#64 then
        cGet Γc e 0#32 (fun ef => cGet Γc ef 0#32 (fun f =>
          cTag Γc f (fun ft m2 =>
            if ft ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m2
            else cGet Γc f 1#32 (fun lvls m3 =>
              if (lvls &&& 1#64) = 0#64 then Q (true, false, 0#64, 0#32, ()) m3
              else cGet Γc f 0#32 (fun fnm =>
                cCall1 Γc "lk_name_is_nat_op" t1 i32 (fnm, ()) (fun op m4 =>
                  if op = 0#32 ∨ op = 1#32 then Q (true, false, 0#64, 0#32, ()) m4
                  else scopedNatDepthEnter Γc tc
                    (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, false, 0#64, ec, ()) m'))
                    (leanTcReduceNatBinBody Γc rt tc e op Q) m4)) m3) m2))) m1
      else Q (true, false, 0#64, 0#32, ()) m1) m

@[expose] def lkTcReduceNatSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpOE Γc "lean__tc_reduce_nat" t3 tc (fun rt => (rt, tc, e, ()))

/-! ## 5. FrameCalc WP Proofs (`10` fns) -/

theorem lean__tc_reduce_bin_nat_op_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceBinNatOpSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_bin_nat_op.body xs m Q X := by
  dsimp [lean__tc_reduce_bin_nat_op]; rintro ⟨rt, tc, op, e, cs, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_bin_nat_op_body; dsimp only [leanTcReduceBinNatOpSpec] at h
  cstep1 hsub h ef; cstep1 hsub h a1; cstepE hsub h ok1 arg1 err1; cases ok1
  · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
    cstep1 hsub h v1; by_cases hv1 : v1 = 0#64
    · rw [ite_eq_left hv1] at h; subst hv1; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
    rw [ite_eq_right hv1] at h; sym => fsteps; ftactic =>
      cstep1 hsub h a2; cstepE hsub h ok2 arg2 err2; cases ok2
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
        cstep1 hsub h v2; by_cases hv2 : v2 = 0#64
        · rw [ite_eq_left hv2] at h; subst hv2; sym => fsteps; ftactic =>
            cdec hsub h; cdec hsub h; sym => fsteps
        rw [ite_eq_right hv2] at h; rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩
        sym => fsteps; ftactic =>
          clear hm1 hm2; cstep1 hsub h rRaw; dsimp only [mAdoptExpr] at h
          by_cases hr0 : rRaw = 0#64
          · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
              cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
              · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
          rw [ite_eq_right hr0] at h; cases cs
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            sym => fsteps; ftactic => cdec hsub h; cdec hsub h; sym => fsteps
          · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
              cstep1 hsub h lit; cstep1 hsub h rnat; cstep1 hsub h nb; cstep1 hsub h okS
              by_cases hokS : okS = 0#32
              · rw [ite_eq_left hokS] at h; subst hokS; rcases h with ⟨ec, Rec, hmec, h⟩
                sym => fsteps; ftactic =>
                  clear hmec; cdec hsub h; cdec hsub h; cdec hsub h; sym => fsteps
              · rw [ite_eq_right hokS] at h; sym => fsteps; ftactic =>
                  cdec hsub h; cdec hsub h; sym => fsteps

theorem lean__tc_reduce_bin_nat_pred_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceBinNatPredSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_bin_nat_pred.body xs m Q X := by
  dsimp [lean__tc_reduce_bin_nat_pred]; rintro ⟨rt, tc, op, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_bin_nat_pred_body; dsimp only [leanTcReduceBinNatPredSpec] at h
  cstep1 hsub h ef; cstep1 hsub h a1; cstepE hsub h ok1 arg1 err1; cases ok1
  · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
    cstep1 hsub h v1; by_cases hv1 : v1 = 0#64
    · rw [ite_eq_left hv1] at h; subst hv1; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
    rw [ite_eq_right hv1] at h; sym => fsteps; ftactic =>
      cstep1 hsub h a2; cstepE hsub h ok2 arg2 err2; cases ok2
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
        cstep1 hsub h v2; by_cases hv2 : v2 = 0#64
        · rw [ite_eq_left hv2] at h; subst hv2; sym => fsteps; ftactic =>
            cdec hsub h; cdec hsub h; sym => fsteps
        rw [ite_eq_right hv2] at h; rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩
        sym => fsteps; ftactic =>
          clear hm1 hm2; cstep1 hsub h rRaw; dsimp only [mAdoptExpr] at h
          by_cases hr0 : rRaw = 0#64
          · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
              cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
              · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
          · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic =>
              cdec hsub h; cdec hsub h; sym => fsteps

theorem lean__tc_reduce_pow_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReducePowSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_pow.body xs m Q X := by
  dsimp [lean__tc_reduce_pow]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_pow_body; dsimp only [leanTcReducePowSpec] at h
  cstep1 hsub h ef; cstep1 hsub h a1; cstepE hsub h ok1 arg1 err1; cases ok1
  · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
    cstep1 hsub h base; by_cases hb0 : base = 0#64
    · rw [ite_eq_left hb0] at h; subst hb0; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
    rw [ite_eq_right hb0] at h; sym => fsteps; ftactic =>
      cstep1 hsub h a2; cstepE hsub h ok2 arg2 err2; cases ok2
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
        cstep1 hsub h exp; by_cases he0 : exp = 0#64
        · rw [ite_eq_left he0] at h; subst he0; sym => fsteps; ftactic =>
            cdec hsub h; cdec hsub h; sym => fsteps
        rw [ite_eq_right he0] at h; sym => fsteps; ftactic =>
          cstep1 hsub h k; by_cases hk : k = 0xFFFFFFFFFFFFFFFF#64
          · rw [ite_eq_left hk] at h; subst hk; rcases h with ⟨ec, Rec, hmec, h⟩
            sym => fsteps; ftactic => clear hmec; cdec hsub h; cdec hsub h; sym => fsteps
          rw [ite_eq_right hk] at h; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun () m6 =>
              mTcStPool tc (fun _ pool =>
                cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                  (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
                    mAdoptExpr Γc tc rRaw
                      (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                        (fun m' => Q (false, false, 0#64, ec, ()) m')))
                      (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                        (fun m' => Q (true, true, res, 0#32, ()) m'))))) m6) ?_ ?_
            · rintro _ ⟨⟩ m6 hp; rcases hp with ⟨st, R1, hm1, pool, R2, hm2, hp⟩
              sym => fsteps; ftactic =>
                clear hm1 hm2; cstep1 hsub hp rRaw; dsimp only [mAdoptExpr] at hp
                by_cases hr0 : rRaw = 0#64
                · rw [ite_eq_left hr0] at hp; subst hr0; sym => fsteps; ftactic =>
                    cstep0 hsub hp; rcases hp with ⟨e2, Re2, hme2, hp⟩; by_cases he2 : e2 ≠ 0#32
                    · rw [ite_eq_left he2] at hp; sym => fsteps; ftactic =>
                        clear hme2; cdec hsub hp; cdec hsub hp; sym => fsteps
                    · rw [ite_eq_right he2] at hp; cnot he2; sym => fsteps; ftactic =>
                        clear hme2; cdec hsub hp; cdec hsub hp; sym => fsteps
                · rw [ite_eq_right hr0] at hp; sym => fsteps; ftactic =>
                    cdec hsub hp; cdec hsub hp; sym => fsteps
            · intro J hJ; by_cases hb1 : base ≠ 1#64
              · by_cases hb3 : base ≠ 3#64
                · by_cases hk0 : k ≠ 0#64
                  · rw [ite_eq_left ⟨hb1, hb3, hk0⟩] at h; sym => fsteps; ftactic =>
                      cstep1 hsub h bsz; rcases h with ⟨maxSz, Rm, hmm, h⟩
                      cases hult : (maxSz / k).ult bsz
                      · simp only [hult, Bool.false_eq_true, ↓reduceIte] at h
                        sym => fsteps; ftactic => clear hmm; exact h
                      · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
                          clear hmm; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
                          by_cases he2 : e2 ≠ 0#32
                          · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                              clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
                          · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                              clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
                  · rw [ite_eq_right (fun hc => hk0 hc.2.2)] at h; cnot hk0
                    sym => fsteps; ftactic => exact h
                · rw [ite_eq_right (fun hc => hb3 hc.2.1)] at h; cnot hb3
                  sym => fsteps; ftactic => exact h
              · rw [ite_eq_right (fun hc => hb1 hc.1)] at h; cnot hb1
                sym => fsteps; ftactic => exact h

theorem lean__tc_reduce_shiftLeft_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceShiftLeftSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_shiftLeft.body xs m Q X := by
  dsimp [lean__tc_reduce_shiftLeft]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_shiftLeft_body; dsimp only [leanTcReduceShiftLeftSpec] at h
  cstep1 hsub h ef; cstep1 hsub h a1; cstepE hsub h ok1 arg1 err1; cases ok1
  · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
    cstep1 hsub h v; by_cases hv0 : v = 0#64
    · rw [ite_eq_left hv0] at h; subst hv0; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
    rw [ite_eq_right hv0] at h; sym => fsteps; ftactic =>
      cstep1 hsub h a2; cstepE hsub h ok2 arg2 err2; cases ok2
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
        cstep1 hsub h sh; by_cases hsh0 : sh = 0#64
        · rw [ite_eq_left hsh0] at h; subst hsh0; sym => fsteps; ftactic =>
            cdec hsub h; cdec hsub h; sym => fsteps
        rw [ite_eq_right hsh0] at h; sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun () m5 =>
            mTcStPool tc (fun _ pool =>
              cCall1 Γc "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
                  mAdoptExpr Γc tc rRaw
                    (fun ec => cDec Γc rt arg2 (cDec Γc rt arg1
                      (fun m' => Q (false, false, 0#64, ec, ()) m')))
                    (fun res => cDec Γc rt arg2 (cDec Γc rt arg1
                      (fun m' => Q (true, true, res, 0#32, ()) m'))))) m5) ?_ ?_
          · rintro _ ⟨⟩ m5 hs; rcases hs with ⟨st, R1, hm1, pool, R2, hm2, hs⟩
            sym => fsteps; ftactic =>
              clear hm1 hm2; cstep1 hsub hs rRaw; dsimp only [mAdoptExpr] at hs
              by_cases hr0 : rRaw = 0#64
              · rw [ite_eq_left hr0] at hs; subst hr0; sym => fsteps; ftactic =>
                  cstep0 hsub hs; rcases hs with ⟨e2, Re2, hme2, hs⟩; by_cases he2 : e2 ≠ 0#32
                  · rw [ite_eq_left he2] at hs; sym => fsteps; ftactic =>
                      clear hme2; cdec hsub hs; cdec hsub hs; sym => fsteps
                  · rw [ite_eq_right he2] at hs; cnot he2; sym => fsteps; ftactic =>
                      clear hme2; cdec hsub hs; cdec hsub hs; sym => fsteps
              · rw [ite_eq_right hr0] at hs; sym => fsteps; ftactic =>
                  cdec hsub hs; cdec hsub hs; sym => fsteps
          · intro J hJ; by_cases hv1 : v ≠ 1#64
            · rw [ite_eq_left hv1] at h; sym => fsteps; ftactic =>
                cstep1 hsub h k; by_cases hk : k = 0xFFFFFFFFFFFFFFFF#64
                · rw [ite_eq_left hk] at h; subst hk; rcases h with ⟨ec, Rec, hmec, h⟩
                  sym => fsteps; ftactic => clear hmec; cdec hsub h; cdec hsub h; sym => fsteps
                rw [ite_eq_right hk] at h; sym => fsteps; ftactic =>
                  cstep1 hsub h bsz; rcases h with ⟨maxSz, Rm, hmm, h⟩
                  cases h1 : maxSz.ult bsz
                  · cases h2 : (maxSz - bsz).ult ((k >>> 3#64) + 1#64)
                    · simp only [h1, h2, Bool.false_eq_true, or_self, ↓reduceIte] at h
                      sym => fsteps; ftactic => clear hmm; exact h
                    · simp only [h2, or_true, ↓reduceIte] at h; sym => fsteps; ftactic =>
                        clear hmm; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
                        by_cases he2 : e2 ≠ 0#32
                        · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                            clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
                        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                            clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
                  · simp only [h1, true_or, ↓reduceIte] at h; sym => fsteps; ftactic =>
                      clear hmm; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
                      by_cases he2 : e2 ≠ 0#32
                      · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                          clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
                      · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                          clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
            · rw [ite_eq_right hv1] at h; cnot hv1; sym => fsteps; ftactic => exact h

theorem lean__tc_reduce_nat_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceNatSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_nat.body xs m Q X := by
  dsimp [lean__tc_reduce_nat]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_nat_body; dsimp only [leanTcReduceNatSpec] at h
  cstep1 hsub h nargs; by_cases hn1 : nargs = 1#64
  · rw [ite_eq_left hn1] at h; subst hn1; sym => fsteps; ftactic =>
      cstep1 hsub h f; cstep1 hsub h ft; by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft] at h; sym => fsteps
      rw [ite_eq_right hft] at h; cnot hft; sym => fsteps; ftactic =>
        cstep1 hsub h lvls; by_cases hnil : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hnil] at h; sym => fsteps
        rw [ite_eq_right hnil] at h; sym => fsteps; ftactic =>
          cstep1 hsub h fnm; cstep1 hsub h op; by_cases hop : op ≠ 1#32
          · rw [ite_eq_left hop] at h; sym => fsteps
          rw [ite_eq_right hop] at h; cnot hop; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun p m4g =>
              tc = p.1 ∧ (if p.2.1 = 0#32 then
                mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, false, 0#64, ec, ()) m') m4g
              else leanTcReduceNatSuccBody Γc rt tc e Q m4g)) ?_ ?_
            · rintro _ ⟨_, ok, pad, ⟨⟩⟩ m4g ⟨rfl, hg⟩; dsimp only [Blocks.get] at hg ⊢
              by_cases hok0 : ok = 0#32
              · rw [ite_eq_left hok0] at hg; subst hok0; rcases hg with ⟨e1, Re1, hme1, hg⟩
                by_cases he1 : e1 ≠ 0#32
                · rw [ite_eq_left he1] at hg; sym => fsteps
                · rw [ite_eq_right he1] at hg; cnot he1; sym => fsteps; ftactic =>
                    clear hme1; cstep0 hsub hg; rcases hg with ⟨e2, Re2, hme2, hg⟩
                    by_cases he2 : e2 ≠ 0#32
                    · rw [ite_eq_left he2] at hg; sym => fsteps
                    · rw [ite_eq_right he2] at hg; cnot he2; sym => fsteps
              rw [ite_eq_right hok0] at hg; dsimp only [leanTcReduceNatSuccBody] at hg
              sym => fsteps; ftactic =>
                cstep1 hsub hg a; cstepE hsub hg okA arg errA; cases okA
                · simp only [↓reduceIte] at hg; sym => fsteps; ftactic => crexit hg
                simp only [Bool.true_eq_false, ↓reduceIte] at hg; sym => fsteps; ftactic =>
                  cstep1 hsub hg v0; by_cases hv0 : v0 = 0#64
                  · rw [ite_eq_left hv0] at hg; subst hv0; sym => fsteps; ftactic =>
                      cdec hsub hg; crexit hg
                  rw [ite_eq_right hv0] at hg; rcases hg with ⟨st, R1, hm1, pool, R2, hm2, hg⟩
                  sym => fsteps; ftactic =>
                    clear hm1 hm2; cstep1 hsub hg v1Raw; dsimp only [mAdoptExpr] at hg
                    by_cases hv1 : v1Raw = 0#64
                    · rw [ite_eq_left hv1] at hg; subst hv1; sym => fsteps; ftactic =>
                        cstep0 hsub hg; rcases hg with ⟨e2, Re2, hme2, hg⟩
                        by_cases he2 : e2 ≠ 0#32
                        · rw [ite_eq_left he2] at hg; sym => fsteps; ftactic =>
                            clear hme2; cdec hsub hg; crexit hg
                        · rw [ite_eq_right he2] at hg; cnot he2; sym => fsteps; ftactic =>
                            clear hme2; cdec hsub hg; crexit hg
                    rw [ite_eq_right hv1] at hg; sym => fsteps; ftactic =>
                      cstep1 hsub hg nb; cstep1 hsub hg okS; by_cases hokS : okS = 0#32
                      · rw [ite_eq_left hokS] at hg; subst hokS
                        rcases hg with ⟨ec, Rec, hmec, hg⟩
                        sym => fsteps; ftactic => clear hmec; cdec hsub hg; cdec hsub hg; crexit hg
                      rw [ite_eq_right hokS] at hg; sym => fsteps; ftactic =>
                        cstep1 hsub hg litRaw; dsimp only [mAdoptExpr] at hg
                        by_cases hl0 : litRaw = 0#64
                        · rw [ite_eq_left hl0] at hg; subst hl0; sym => fsteps; ftactic =>
                            cstep0 hsub hg; rcases hg with ⟨e2, Re2, hme2, hg⟩
                            by_cases he2 : e2 ≠ 0#32
                            · rw [ite_eq_left he2] at hg; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hg; cdec hsub hg; crexit hg
                            · rw [ite_eq_right he2] at hg; cnot he2; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hg; cdec hsub hg; crexit hg
                        rw [ite_eq_right hl0] at hg; sym => fsteps; ftactic =>
                          cstep1 hsub hg reRaw; dsimp only [mAdoptExpr] at hg
                          by_cases hr0 : reRaw = 0#64
                          · rw [ite_eq_left hr0] at hg; subst hr0; sym => fsteps; ftactic =>
                              cstep0 hsub hg; rcases hg with ⟨e2, Re2, hme2, hg⟩
                              by_cases he2 : e2 ≠ 0#32
                              · rw [ite_eq_left he2] at hg; sym => fsteps; ftactic =>
                                  clear hme2; cdec hsub hg; cdec hsub hg; cdec hsub hg; crexit hg
                              · rw [ite_eq_right he2] at hg; cnot he2; sym => fsteps; ftactic =>
                                  clear hme2; cdec hsub hg; cdec hsub hg; cdec hsub hg; crexit hg
                          · rw [ite_eq_right hr0] at hg; sym => fsteps; ftactic =>
                              cdec hsub hg; cdec hsub hg; cdec hsub hg; crexit hg
            · intro Jg hJg; dsimp only [scopedNatDepthEnter, scopedNatDepthLim] at h
              rcases h with ⟨err, Re, hme, h⟩
              by_cases herr : err ≠ 0#32
              · rw [ite_eq_left herr] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩
              rw [ite_eq_right herr] at h; cnot herr
              rcases h with ⟨nd, Rr, hmr, h⟩
              by_cases hcap : ((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32) = 0#32
              · simp only [hcap, ↓reduceIte] at h
                cases hult : (nd &&& 0xFFFFF#32).ult 24576#32
                · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
                    clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
                · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
                  sym => fsteps; ftactic => clear hme; refine ⟨rfl, h _ (by framecalc)⟩
              · simp only [hcap, ↓reduceIte] at h
                cases hult : (nd &&& 0xFFFFF#32).ult
                    (((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32) <<< (10#32 : BitVec 32))
                · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
                    clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
                · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
                  sym => fsteps; ftactic => clear hme; refine ⟨rfl, h _ (by framecalc)⟩
  rw [ite_eq_right hn1] at h; by_cases hn2 : nargs = 2#64
  · rw [ite_eq_left hn2] at h; subst hn2; sym => fsteps; ftactic =>
      cstep1 hsub h ef; cstep1 hsub h f; cstep1 hsub h ft; by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft] at h; sym => fsteps
      rw [ite_eq_right hft] at h; cnot hft; sym => fsteps; ftactic =>
        cstep1 hsub h lvls; by_cases hnil : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hnil] at h; sym => fsteps
        rw [ite_eq_right hnil] at h; sym => fsteps; ftactic =>
          cstep1 hsub h fnm; cstep1 hsub h op
          by_cases h01 : op = 0#32 ∨ op = 1#32
          · rw [ite_eq_left h01] at h
            rcases h01 with rfl | rfl <;> (sym => fsteps)
          rw [ite_eq_right h01] at h
          have h0 : op ≠ 0#32 := fun x => h01 (Or.inl x)
          have h1 : op ≠ 1#32 := fun x => h01 (Or.inr x)
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun p m4g =>
              tc = p.1 ∧ (if p.2.1 = 0#32 then
                mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, false, 0#64, ec, ()) m') m4g
              else leanTcReduceNatBinBody Γc rt tc e op Q m4g)) ?_ ?_
            · rintro _ ⟨_, ok, pad, ⟨⟩⟩ m4g ⟨rfl, hg⟩; dsimp only [Blocks.get] at hg ⊢
              by_cases hok0 : ok = 0#32
              · rw [ite_eq_left hok0] at hg; subst hok0; rcases hg with ⟨e1, Re1, hme1, hg⟩
                by_cases he1 : e1 ≠ 0#32
                · rw [ite_eq_left he1] at hg; sym => fsteps
                · rw [ite_eq_right he1] at hg; cnot he1; sym => fsteps; ftactic =>
                    clear hme1; cstep0 hsub hg; rcases hg with ⟨e2, Re2, hme2, hg⟩
                    by_cases he2 : e2 ≠ 0#32
                    · rw [ite_eq_left he2] at hg; sym => fsteps
                    · rw [ite_eq_right he2] at hg; cnot he2; sym => fsteps
              rw [ite_eq_right hok0] at hg; dsimp only [leanTcReduceNatBinBody] at hg
              sym => fsteps_nogrp; ftactic =>
                by_cases ha : op = 2#32 ∨ op = 3#32 ∨ op = 4#32
                · rw [ite_eq_left ha] at hg
                  rcases ha with rfl | rfl | rfl <;>
                    (sym => fsteps; ftactic => cstepOE hsub hg ok' hv v err; crexit hg)
                rw [ite_eq_right ha] at hg
                have h2 : op ≠ 2#32 := fun x => ha (Or.inl x)
                have h3 : op ≠ 3#32 := fun x => ha (Or.inr (Or.inl x))
                have h4 : op ≠ 4#32 := fun x => ha (Or.inr (Or.inr x))
                by_cases h8 : op = 8#32
                · rw [ite_eq_left h8] at hg; subst h8; sym => fsteps; ftactic =>
                    cstepOE hsub hg ok' hv v err; crexit hg
                rw [ite_eq_right h8] at hg
                by_cases hb : op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨ op = 12#32 ∨
                    op = 13#32 ∨ op = 15#32
                · rw [ite_eq_left hb] at hg
                  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (sym => fsteps; ftactic => cstepOE hsub hg ok' hv v err; crexit hg)
                rw [ite_eq_right hb] at hg
                have h7 : op ≠ 7#32 := fun x => hb (Or.inl x)
                have h6 : op ≠ 6#32 := fun x => hb (Or.inr (Or.inl x))
                have h5 : op ≠ 5#32 := fun x => hb (Or.inr (Or.inr (Or.inl x)))
                have h11 : op ≠ 11#32 := fun x => hb (Or.inr (Or.inr (Or.inr (Or.inl x))))
                have h12 : op ≠ 12#32 :=
                  fun x => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))
                have h13 : op ≠ 13#32 :=
                  fun x => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))
                have h15 : op ≠ 15#32 :=
                  fun x => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x))))))
                by_cases hp : op = 9#32 ∨ op = 10#32
                · rw [ite_eq_left hp] at hg
                  rcases hp with rfl | rfl <;>
                    (sym => fsteps; ftactic => cstepOE hsub hg ok' hv v err; crexit hg)
                rw [ite_eq_right hp] at hg
                have h9 : op ≠ 9#32 := fun x => hp (Or.inl x)
                have h10 : op ≠ 10#32 := fun x => hp (Or.inr x)
                by_cases h14 : op = 14#32
                · rw [ite_eq_left h14] at hg; subst h14; sym => fsteps; ftactic =>
                    cstepOE hsub hg ok' hv v err; crexit hg
                rw [ite_eq_right h14] at hg; sym => fsteps; ftactic => crexit hg
            · intro Jg hJg; dsimp only [scopedNatDepthEnter, scopedNatDepthLim] at h
              rcases h with ⟨err, Re, hme, h⟩
              by_cases herr : err ≠ 0#32
              · rw [ite_eq_left herr] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩
              rw [ite_eq_right herr] at h; cnot herr
              rcases h with ⟨nd, Rr, hmr, h⟩
              by_cases hcap : ((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32) = 0#32
              · simp only [hcap, ↓reduceIte] at h
                cases hult : (nd &&& 0xFFFFF#32).ult 24576#32
                · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
                    clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
                · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
                  sym => fsteps; ftactic => clear hme; refine ⟨rfl, h _ (by framecalc)⟩
              · simp only [hcap, ↓reduceIte] at h
                cases hult : (nd &&& 0xFFFFF#32).ult
                    (((nd >>> (20#32 : BitVec 32)) &&& 0x3FF#32) <<< (10#32 : BitVec 32))
                · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
                    clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
                · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
                  sym => fsteps; ftactic => clear hme; refine ⟨rfl, h _ (by framecalc)⟩
  · rw [ite_eq_right hn2] at h; sym => fsteps

theorem lk_tc_reduce_nat_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcReduceNatSpec Γc xs m Q X → Func.wp Γ lk_tc_reduce_nat.body xs m Q X := by
  dsimp [lk_tc_reduce_nat]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_reduce_nat_body; dsimp only [lkTcReduceNatSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lean__tc_reduce_proj_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceProjCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_proj_core.body xs m Q X := by
  dsimp [lean__tc_reduce_proj_core]; rintro ⟨rt, tc, c, sname, idx, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_proj_core_body; dsimp only [leanTcReduceProjCoreSpec] at h
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun (x : Tup Val t2) m0 =>
      leanTcReduceProjCoreBody Γc rt tc sname idx x.1 x.2.1 Q m0) ?_ ?_
    · rintro _ ⟨ownC, cur, ⟨⟩⟩ m0 hb; dsimp only [Blocks.get, leanTcReduceProjCoreBody] at hb ⊢
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (x : Tup Val t4) m1 =>
          let data := x.1; let sz := x.2.1; let mk := x.2.2.2.1
          let cleanup (res : Tup Val tExpOE) (m2 : Mem 64) : Prop :=
            cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
              (cDec Γc rt ownC (fun m' => Q res m')) m2
          if mk = 0#64 then mTcFailOom Γc tc (fun ec => cleanup (false, false, 0#64, ec, ())) m1
          else cTag Γc mk (fun mt m2 =>
            if mt ≠ 4#32 then cleanup (true, false, 0#64, 0#32, ()) m2
            else cGet Γc mk 0#32 (fun mkNm =>
              whnfTcGetCinfo Γc tc mkNm (fun ec => cleanup (false, false, 0#64, ec, ())) (fun ci =>
                cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (ci, ()) (fun isc m3 =>
                  if isc = 0#32 then cleanup (true, false, 0#64, 0#32, ()) m3
                  else cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun cval =>
                    cCall1 Γc "lk_ctor_val_induct" t1 i64 (cval, ()) (fun indNm =>
                      mTcStPool tc (fun _ pool =>
                        whnfNameEq Γc pool indNm sname (fun eqN m4 =>
                          if eqN = false then cleanup (true, false, 0#64, 0#32, ()) m4
                          else cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cval, ()) (fun npObj =>
                            cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npObj, ()) (fun np m5 =>
                              if idx.ult sz = true ∧ np.ult (sz - idx) = true then
                                mRd64 (data + (np + idx) * 8#64) (fun arg =>
                                  cInc Γc arg (cleanup (true, true, arg, 0#32, ()))) m5
                              else cleanup (true, false, 0#64, 0#32, ()) m5)) m4)))) m3))) m2) m1)
          ?_ ?_
        · rintro _ ⟨data, sz, cap, mk, ⟨⟩⟩ m1 hmk; dsimp only [Blocks.get] at hmk ⊢
          by_cases hmk0 : mk = 0#64
          · rw [ite_eq_left hmk0] at hmk; subst hmk0; sym => fsteps; ftactic =>
              cstep0 hsub hmk; rcases hmk with ⟨e2, Re2, hme2, hmk⟩; by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at hmk; sym => fsteps; ftactic =>
                  clear hme2; cstep0 hsub hmk; cdec hsub hmk; sym => fsteps
              · rw [ite_eq_right he2] at hmk; cnot he2; sym => fsteps; ftactic =>
                  clear hme2; cstep0 hsub hmk; cdec hsub hmk; sym => fsteps
          rw [ite_eq_right hmk0] at hmk; sym => fsteps; ftactic =>
            cstep1 hsub hmk mt; by_cases hmt : mt ≠ 4#32
            · rw [ite_eq_left hmt] at hmk; sym => fsteps; ftactic =>
                cstep0 hsub hmk; cdec hsub hmk; sym => fsteps
            rw [ite_eq_right hmt] at hmk; cnot hmt; sym => fsteps; ftactic =>
              cstep1 hsub hmk mkNm; dsimp only [whnfTcGetCinfo, whnfTcFindCinfo] at hmk
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun (x : Tup Val tExpE) m2 =>
                  let ok := x.1; let ci := x.2.1; let ec := x.2.2.1
                  if ok = false then
                    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                      (cDec Γc rt ownC (fun m' => Q (false, false, 0#64, ec, ()) m')) m2
                  else cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (ci, ()) (fun isc m3 =>
                    if isc = 0#32 then
                      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                        (cDec Γc rt ownC (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m3
                    else cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun cval =>
                      cCall1 Γc "lk_ctor_val_induct" t1 i64 (cval, ()) (fun indNm =>
                        mTcStPool tc (fun _ pool =>
                          whnfNameEq Γc pool indNm sname (fun eqN m4 =>
                            if eqN = false then
                              cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                (cDec Γc rt ownC (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
                            else cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cval, ()) (fun npObj =>
                              cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npObj, ()) (fun np m5 =>
                                if idx.ult sz = true ∧ np.ult (sz - idx) = true then
                                  mRd64 (data + (np + idx) * 8#64) (fun arg =>
                                    cInc Γc arg (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                      (cDec Γc rt ownC
                                        (fun m' => Q (true, true, arg, 0#32, ()) m')))) m5
                                else cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                  (cDec Γc rt ownC (fun m' => Q (true, false, 0#64, 0#32, ()) m'))
                                  m5)) m4)))) m3) m2) ?_ ?_
                · rintro _ ⟨ok, ci, ec, ⟨⟩⟩ m2 hci; dsimp only [Blocks.get] at hci ⊢
                  cases ok
                  · simp only [↓reduceIte] at hci; sym => fsteps; ftactic =>
                      cstep0 hsub hci; cdec hsub hci; sym => fsteps
                  simp only [Bool.true_eq_false, ↓reduceIte] at hci; sym => fsteps; ftactic =>
                    cstep1 hsub hci isc; by_cases hisc : isc = 0#32
                    · rw [ite_eq_left hisc] at hci; subst hisc; sym => fsteps; ftactic =>
                        cstep0 hsub hci; cdec hsub hci; sym => fsteps
                    rw [ite_eq_right hisc] at hci; sym => fsteps; ftactic =>
                      cstep1 hsub hci cval; cstep1 hsub hci indNm
                      rcases hci with ⟨st, R1, hm1, pool, R2, hm2, hci⟩
                      dsimp only [whnfNameEq] at hci; sym => fsteps_nogrp; ftactic =>
                        clear hm1 hm2
                        refine wp_join_group (fun (eqN, ()) m4 =>
                          if eqN = false then
                            cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                              (cDec Γc rt ownC (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m4
                          else cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cval, ()) (fun npObj =>
                            cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npObj, ()) (fun np m5 =>
                              if idx.ult sz = true ∧ np.ult (sz - idx) = true then
                                mRd64 (data + (np + idx) * 8#64) (fun arg =>
                                  cInc Γc arg (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                    (cDec Γc rt ownC
                                      (fun m' => Q (true, true, arg, 0#32, ()) m')))) m5
                              else cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                (cDec Γc rt ownC (fun m' => Q (true, false, 0#64, 0#32, ()) m'))
                                m5)) m4) ?_ ?_
                        · rintro _ ⟨eqN, ⟨⟩⟩ m4 heq; cases eqN
                          · simp only [↓reduceIte] at heq; sym => fsteps; ftactic =>
                              cstep0 hsub heq; cdec hsub heq; sym => fsteps
                          simp only [Bool.true_eq_false, ↓reduceIte] at heq
                          sym => fsteps; ftactic =>
                            cstep1 hsub heq npObj; cstep1 hsub heq np
                            cases h1 : idx.ult sz
                            · simp only [h1, Bool.false_eq_true, false_and, ↓reduceIte] at heq
                              sym => fsteps; ftactic =>
                                cstep0 hsub heq; cdec hsub heq; sym => fsteps
                            · cases h2 : np.ult (sz - idx)
                              · simp only [h1, h2, Bool.false_eq_true, and_false, ↓reduceIte] at heq
                                sym => fsteps; ftactic =>
                                  cstep0 hsub heq; cdec hsub heq; sym => fsteps
                              · simp only [h1, h2, and_self, ↓reduceIte] at heq
                                rcases heq with ⟨arg, Rarg, hmarg, heq⟩; sym => fsteps; ftactic =>
                                  clear hmarg; cstep0 hsub heq; cstep0 hsub heq; cdec hsub heq
                                  sym => fsteps
                        · intro Jeq hJeq; by_cases hns : indNm = sname
                          · rw [ite_eq_left hns] at hci; subst hns
                            sym => fsteps; ftactic => exact hci
                          · rw [ite_eq_right hns] at hci; sym => fsteps; ftactic =>
                              cstep1 hsub hci r; by_cases hr : r ≠ 0#32
                              · simp only [hr] at hci; sym => fsteps; ftactic => exact hci
                              · simp only [hr, decide_false] at hci; cnot hr
                                sym => fsteps; ftactic => exact hci
                · intro Jci hJci; rcases hmk with ⟨st2, R3, hm3, env, R4, hm4, hmk⟩
                  by_cases henv : env ≠ 0#64
                  · rw [ite_eq_left henv] at hmk; sym => fsteps; ftactic =>
                      clear hm4; rcases hmk with ⟨rt2, Rrt, hmrt, pool2, R5, hm5, hmk⟩
                      sym => fsteps; ftactic =>
                        clear hm3 hmrt hm5; cstep1 hsub hmk ci; by_cases hci0 : ci = 0#64
                        · rw [ite_eq_left hci0] at hmk; subst hci0; sym => fsteps; ftactic =>
                            cstep0 hsub hmk; rcases hmk with ⟨e2, Re2, hme2, hmk⟩
                            by_cases he2 : e2 ≠ 0#32
                            · rw [ite_eq_left he2] at hmk; sym => fsteps; ftactic =>
                                clear hme2; exact hmk
                            · rw [ite_eq_right he2] at hmk; cnot he2; sym => fsteps; ftactic =>
                                clear hme2; exact hmk
                        · rw [ite_eq_right hci0] at hmk; sym => fsteps; ftactic => exact hmk
                  · rw [ite_eq_right henv] at hmk; cnot henv; rw [ite_eq_left rfl] at hmk
                    sym => fsteps; ftactic =>
                      clear hm3 hm4; cstep0 hsub hmk; rcases hmk with ⟨e2, Re2, hme2, hmk⟩
                      by_cases he2 : e2 ≠ 0#32
                      · rw [ite_eq_left he2] at hmk; sym => fsteps; ftactic =>
                          clear hme2; exact hmk
                      · rw [ite_eq_right he2] at hmk; cnot he2; sym => fsteps; ftactic =>
                          clear hme2; exact hmk
        · intro Jc hJc; cstep1 hsub hb n; by_cases hn : n = 0#64
          · rw [ite_eq_left hn] at hb; subst hn; sym => fsteps; ftactic => exact hb
          · rw [ite_eq_right hn] at hb
            have hgt : (0#64 : BitVec 64).ult n = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
              have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
            sym => fsteps; ftactic =>
              cstep1 hsub hb raw; by_cases hr : raw = 0#64
              · rw [ite_eq_left hr] at hb; subst hr; sym => fsteps; ftactic => exact hb
              · rw [ite_eq_right hr] at hb; sym => fsteps; ftactic =>
                  cstep1 hsub hb hd; exact hJc (raw, n, n, hd, ()) _ hb
    · intro Jm hJm; cstep1 hsub h ct; by_cases hct : ct = 9#32
      · rw [ite_eq_left hct] at h; subst hct; sym => fsteps; ftactic =>
          cstep1 hsub h lit; cstep1 hsub h lt; by_cases hlt : lt = 1#32
          · rw [ite_eq_left hlt] at h; subst hlt; sym => fsteps; ftactic =>
              cstep1 hsub h scRaw; dsimp only [mAdoptExpr] at h; by_cases hsc : scRaw = 0#64
              · rw [ite_eq_left hsc] at h; subst hsc; sym => fsteps; ftactic =>
                  cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
                  · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                      clear hme2; cdec hsub h; sym => fsteps
                  · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                      clear hme2; cdec hsub h; sym => fsteps
              rw [ite_eq_right hsc] at h; sym => fsteps; ftactic =>
                cstepE hsub h okW wc errW; cases okW
                · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
                    cdec hsub h; cdec hsub h; sym => fsteps
                · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
                    cdec hsub h; cdec hsub h; cdec hsub h; exact hJm (wc, wc, ()) _ h
          · rw [ite_eq_right hlt] at h; sym => fsteps; ftactic => exact h
      · rw [ite_eq_right hct] at h; sym => fsteps; ftactic => exact h

theorem lk_tc_reduce_proj_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcReduceProjCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_reduce_proj_core.body xs m Q X := by
  dsimp [lk_tc_reduce_proj_core]; rintro ⟨tc, c, sname, idx, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_reduce_proj_core_body; dsimp only [lkTcReduceProjCoreSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

private theorem wp_recExit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {tc : BitVec 64} {ok : BitVec 32} (hok : ok ≠ 0#32)
    {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64} {P : Mem 64 → Prop}
    (hpre : scopedRecDepthExit tc P m)
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        .let_ (Op.mk (OpCode.cmp CmpOp.ne i32 .bool (by decide)) (Arg.var ok, Arg.imm 0#32, ()))
          fun p =>
          .jnz (Arg.var p.fst)
            (.let_ (Op.mk (OpCode.add i64) (Arg.var tc, Arg.imm 48#64, ())) fun p =>
              .load i64 (Arg.var p.fst) fun ld =>
                .let_ (Op.mk (OpCode.sub i64) (Arg.var ld, Arg.imm 1#64, ())) fun p =>
                  .let_ (Op.mk (OpCode.add i64) (Arg.var tc, Arg.imm 48#64, ())) fun p_1 =>
                    .store (Arg.var p.fst) (Arg.var p_1.fst) (.jump Js.fst ()))
            (.jump Js.fst ())) m := by
  refine wp_join_group (fun () m' => P m') (fun _ _ m' hp => hk m' hp) ?_
  intro J hJ; rcases hpre with ⟨rd, R, hm, hkr⟩
  sym => fsteps; ftactic => apply hkr; framecalc

private theorem wp_recExitRet {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {tc : BitVec 64} {ok : BitVec 32} (hok : ok ≠ 0#32)
    {retArgs : Tup (Arg Val) rs} {r : Tup Val rs} {m : Mem 64}
    (hpre : scopedRecDepthExit tc (fun m' => Q r m') m) (hr : vals retArgs = r) :
    wp Γ Q X
      (.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .ret retArgs) Blocks.nil) fun Js =>
        .let_ (Op.mk (OpCode.cmp CmpOp.ne i32 .bool (by decide)) (Arg.var ok, Arg.imm 0#32, ()))
          fun p =>
          .jnz (Arg.var p.fst)
            (.let_ (Op.mk (OpCode.add i64) (Arg.var tc, Arg.imm 48#64, ())) fun p =>
              .load i64 (Arg.var p.fst) fun ld =>
                .let_ (Op.mk (OpCode.sub i64) (Arg.var ld, Arg.imm 1#64, ())) fun p =>
                  .let_ (Op.mk (OpCode.add i64) (Arg.var tc, Arg.imm 48#64, ())) fun p_1 =>
                    .store (Arg.var p.fst) (Arg.var p_1.fst) (.jump Js.fst ()))
            (.jump Js.fst ())) m :=
  wp_recExit hok hpre (fun _ hq => by change Q (vals retArgs) _; rw [hr]; exact hq)

private theorem wp_tcFailTail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {tc : BitVec 64} {code : BitVec 32} {P : BitVec 32 → Mem 64 → Prop}
    {body : Tup Val [i32] → Expr Val Cont rs} {m : Mem 64}
    (hpre : mRd32 (tc + 72#64) P m)
    (hbody : ∀ err m', P err m' →
      wp Γ Q X (body (if err ≠ 0#32 then err else code, ())) m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun _ => Blocks.cons body Blocks.nil) fun Js =>
        .let_ (Op.mk (OpCode.add i64) (Arg.var tc, Arg.imm 72#64, ())) fun p =>
          .load i32 (Arg.var p.fst) fun ld =>
            .let_ (Op.mk (OpCode.cmp CmpOp.ne i32 .bool (by decide))
              (Arg.var ld, Arg.imm 0#32, ())) fun p =>
              .jnz (Arg.var p.fst)
                (.let_ (Op.mk (OpCode.add i64) (Arg.var tc, Arg.imm 72#64, ())) fun p =>
                  .load i32 (Arg.var p.fst) fun ld => .jump Js.fst (Arg.var ld, ()))
                (.jump Js.fst (Arg.imm code, ()))) m := by
  refine wp_join_group
    (fun (ec, ()) m' => ∃ err, P err m' ∧ ec = if err ≠ 0#32 then err else code)
    (fun _ ⟨ec, ⟨⟩⟩ m' ⟨err, hp, heq⟩ => heq ▸ hbody err m' hp) ?_
  intro J hJ; rcases hpre with ⟨e2, Re2, hme2, h⟩
  by_cases he2 : e2 ≠ 0#32
  · sym => fsteps; ftactic => exact ⟨e2, h, by rw [ite_eq_left he2]⟩
  · cnot he2; sym => fsteps; ftactic => exact ⟨0#32, h, by simp⟩

theorem lean__tc_whnf_core_cached_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcWhnfCoreCachedSpec Γc xs m Q X →
      Func.wp Γ lean__tc_whnf_core_cached.body xs m Q X := by
  dsimp [lean__tc_whnf_core_cached]; rintro ⟨rt, tc, e, cr, cp, cache, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_whnf_core_cached_body; dsimp only [leanTcWhnfCoreCachedSpec] at h
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun p m0 =>
      tc = p.1 ∧ (if p.2.1 = 0#32 then
        mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m') m0
      else cTag Γc e (fun tag m1 =>
        if tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
           tag = 6#32 ∨ tag = 9#32 then
          cInc Γc e (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m1
        else if tag = 10#32 then
          cGet Γc e 1#32 (fun inner =>
            cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE
              (rt, tc, inner, cr, cp, cache, ())
              (fun res => scopedRecDepthExit tc (fun m' => Q res m'))) m1
        else if tag = 1#32 then
          cCall1 Γc "lk_lctx_is_let_fvar" t2 i32 (tc + 8#64, e, ()) (fun il m2 =>
            if il = 0#32 then
              cInc Γc e (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m2
            else leanTcWhnfCoreAfterEasy Γc rt tc e tag cr cp cache Q m2) m1
        else leanTcWhnfCoreAfterEasy Γc rt tc e tag cr cp cache Q m1) m0)) ?_ ?_
    · rintro _ ⟨_, ok, pad, ⟨⟩⟩ m0 ⟨rfl, hg⟩; dsimp only [Blocks.get] at hg ⊢
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at hg; subst hok0; rcases hg with ⟨e1, Re1, hme1, hg⟩
        by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at hg; sym => fsteps
        · rw [ite_eq_right he1] at hg; cnot he1; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub hg; refine wp_tcFailTail hg fun _ _ hg => ?_
            dsimp only at hg; sym => fsteps
      rw [ite_eq_right hok0] at hg; sym => fsteps; ftactic =>
        cstep1 hsub hg tag
        refine wp_join_group (fun () m1 =>
          cInc Γc e (scopedRecDepthExit tc (fun m' => Q (true, e, 0#32, ()) m')) m1)
          (fun _ _ _ hinc => by cstep0 hsub hinc; exact wp_recExitRet hok0 hinc rfl) ?_
        intro Jeasy hJeasy
        by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
            tag = 6#32 ∨ tag = 9#32
        · rw [ite_eq_left heasy] at hg
          rcases heasy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (sym => fsteps; ftactic => exact hg)
        rw [ite_eq_right heasy] at hg
        have h0 : tag ≠ 0#32 := fun x => heasy (Or.inl x)
        have h3 : tag ≠ 3#32 := fun x => heasy (Or.inr (Or.inl x))
        have h2 : tag ≠ 2#32 := fun x => heasy (Or.inr (Or.inr (Or.inl x)))
        have h7 : tag ≠ 7#32 := fun x => heasy (Or.inr (Or.inr (Or.inr (Or.inl x))))
        have h4 : tag ≠ 4#32 := fun x => heasy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))
        have h6 : tag ≠ 6#32 :=
          fun x => heasy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))
        have h9 : tag ≠ 9#32 :=
          fun x => heasy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x))))))
        by_cases h10 : tag = 10#32
        · rw [ite_eq_left h10] at hg; subst h10; sym => fsteps; ftactic =>
            cstep1 hsub hg inner; cstepE hsub hg okR r errR; exact wp_recExitRet hok0 hg rfl
        rw [ite_eq_right h10] at hg; sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun () m2 =>
            leanTcWhnfCoreAfterEasy Γc rt tc e tag cr cp cache Q m2) ?_ ?_
          · rintro _ ⟨⟩ m2 ha; dsimp only [leanTcWhnfCoreAfterEasy] at ha ⊢
            rcases ha with ⟨st, R1, hm1, pool, R2, hm2, ha⟩; sym => fsteps_nogrp; ftactic =>
              clear hm1 hm2
              refine wp_join_group (fun () m2 =>
                leanTcWhnfCoreDisp Γc rt tc st pool e tag cr cp cache Q m2) ?_ ?_
              · rintro _ ⟨⟩ m2 hd; dsimp only [leanTcWhnfCoreDisp] at hd ⊢
                by_cases h1 : tag = 1#32
                · rw [ite_eq_left h1] at hd; subst h1; sym => fsteps; ftactic =>
                    cstepE hsub hd okF rf errF; exact wp_recExitRet hok0 hd rfl
                rw [ite_eq_right h1] at hd; sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun (r, ()) m5 =>
                    leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache r Q m5) ?_ ?_
                  · rintro _ ⟨r, ⟨⟩⟩ m5 hs; dsimp only [leanTcWhnfCoreCacheStore] at hs ⊢
                    refine wp_join_group (fun () m' =>
                      scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m')
                      (fun _ _ _ hs => wp_recExitRet hok0 hs rfl) ?_
                    intro Jcs hJcs; cases cache
                    · simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hs
                      sym => fsteps; ftactic => exact hs
                    cases cr
                    · cases cp
                      · simp only [and_self, ↓reduceIte] at hs; sym => fsteps; ftactic =>
                          cstep1 hsub hs ins; by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2] at hs; subst hi2; sym => fsteps; ftactic =>
                              cstep0 hsub hs; refine wp_tcFailTail hs fun _ _ hs => ?_
                              cdec hsub hs; exact wp_recExitRet hok0 hs rfl
                          · rw [ite_eq_right hi2] at hs; sym => fsteps; ftactic => exact hs
                      · simp only [Bool.true_eq_false, and_false, ↓reduceIte] at hs
                        sym => fsteps; ftactic => exact hs
                    · simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte] at hs
                      sym => fsteps; ftactic => exact hs
                  · intro Jst hJst; by_cases h11 : tag = 11#32
                    · rw [ite_eq_left h11] at hd; subst h11; sym => fsteps; ftactic =>
                        cstepOE hsub hd okP hasP mp errP; cases okP
                        · simp only [↓reduceIte] at hd; sym => fsteps; ftactic =>
                            cdec hsub hd; exact wp_recExitRet hok0 hd rfl
                        simp only [Bool.true_eq_false, ↓reduceIte] at hd; cases hasP
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hd
                          sym => fsteps; ftactic =>
                            cstep0 hsub hd; cdec hsub hd; sym => fsteps; ftactic => exact hd
                        · simp only [↓reduceIte] at hd; sym => fsteps; ftactic =>
                            cstepE hsub hd okW rw errW; cases okW
                            · simp only [↓reduceIte] at hd; sym => fsteps; ftactic =>
                                cdec hsub hd; cdec hsub hd; exact wp_recExitRet hok0 hd rfl
                            · simp only [Bool.true_eq_false, ↓reduceIte] at hd
                              sym => fsteps; ftactic =>
                                cdec hsub hd; cdec hsub hd; cdec hsub hd
                                sym => fsteps; ftactic => exact hd
                    rw [ite_eq_right h11] at hd; sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group (fun (r, ()) m5 =>
                        leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache r Q m5)
                        (fun _ r _ hs => hJst r _ hs) ?_
                      intro Jst2 hJst2; by_cases h5 : tag = 5#32
                      · rw [ite_eq_left h5] at hd; subst h5
                        dsimp only [leanTcWhnfCoreApp, whnfCollectAppRevArgs] at hd
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_join_group (fun (x : Tup Val t4) m1 =>
                            leanTcWhnfAppAfterVec Γc rt tc st pool e cr cp cache Q x.1 x.2.1
                              x.2.2.2.1 m1) ?_ ?_
                          · rintro _ ⟨data, sz, cap, f0, ⟨⟩⟩ m1 ha
                            dsimp only [leanTcWhnfAppAfterVec] at ha ⊢
                            by_cases hf0 : f0 = 0#64
                            · rw [ite_eq_left hf0] at ha; subst hf0; sym => fsteps; ftactic =>
                                cstep0 hsub ha; refine wp_tcFailTail ha fun _ _ ha => ?_
                                cstep0 hsub ha; cdec hsub ha; exact wp_recExitRet hok0 ha rfl
                            rw [ite_eq_right hf0] at ha; sym => fsteps; ftactic =>
                              cstepE hsub ha okF f errF; cases okF
                              · simp only [↓reduceIte] at ha; sym => fsteps; ftactic =>
                                  cstep0 hsub ha; cdec hsub ha; exact wp_recExitRet hok0 ha rfl
                              simp only [Bool.true_eq_false, ↓reduceIte] at ha
                              sym => fsteps; ftactic =>
                                cstep1 hsub ha ft; by_cases hft : ft = 6#32
                                · rw [ite_eq_left hft] at ha; subst hft; rcases ha with ⟨n0, hn0⟩
                                  sym => fsteps_nogrp; ftactic =>
                                    refine wp_while_record_mem (ts := t2)
                                      (α := Nat × BitVec 64 × BitVec 64)
                                      (fun s => (s.2.1, s.2.2, ())) (fun s => s.1)
                                      (fun s ml => leanTcWhnfBetaLoop Γc sz
                                        (leanTcWhnfBetaCont Γc rt tc st pool e data sz f cr cp cache
                                          Q) s.1 s.2.1 s.2.2 ml)
                                      (fun L hL => hL (n0, f, 1#64) _ hn0) ?_
                                    rintro L ⟨n, curF, mCnt⟩ ml hInv ih; dsimp only [Blocks.get]
                                    cases n with | zero => exact hInv.elim | succ n =>
                                    dsimp only [leanTcWhnfBetaLoop] at hInv
                                    refine wp_join_group (fun () m4 =>
                                      leanTcWhnfBetaCont Γc rt tc st pool e data sz f cr cp cache Q
                                        curF mCnt m4) ?_ ?_
                                    · rintro _ ⟨⟩ m4 hx; dsimp only [leanTcWhnfBetaCont] at hx
                                      cstep1 hsub hx body; sym => fsteps; ftactic =>
                                        cstep1 hsub hx instRaw; dsimp only [mAdoptExpr] at hx
                                        by_cases hi0 : instRaw = 0#64
                                        · rw [ite_eq_left hi0] at hx; subst hi0
                                          sym => fsteps; ftactic =>
                                            cstep0 hsub hx
                                            refine wp_tcFailTail hx fun _ _ hx => ?_
                                            sym => fsteps; ftactic =>
                                              cdec hsub hx; cstep0 hsub hx; cdec hsub hx
                                              exact wp_recExitRet hok0 hx rfl
                                        rw [ite_eq_right hi0] at hx; sym => fsteps; ftactic =>
                                          cstep1 hsub hx appRaw; dsimp only [mAdoptExpr] at hx
                                          by_cases ha0 : appRaw = 0#64
                                          · rw [ite_eq_left ha0] at hx; subst ha0
                                            sym => fsteps; ftactic =>
                                              cstep0 hsub hx
                                              refine wp_tcFailTail hx fun _ _ hx => ?_
                                              sym => fsteps; ftactic =>
                                                cdec hsub hx; cdec hsub hx; cstep0 hsub hx
                                                cdec hsub hx; exact wp_recExitRet hok0 hx rfl
                                          rw [ite_eq_right ha0] at hx; sym => fsteps; ftactic =>
                                            cstepE hsub hx okB rB errB; cases okB
                                            · simp only [↓reduceIte] at hx
                                              sym => fsteps; ftactic =>
                                                cdec hsub hx; cdec hsub hx; cdec hsub hx
                                                cstep0 hsub hx; cdec hsub hx
                                                exact wp_recExitRet hok0 hx rfl
                                            · simp only [Bool.true_eq_false, ↓reduceIte] at hx
                                              sym => fsteps; ftactic =>
                                                cdec hsub hx; cdec hsub hx; cdec hsub hx
                                                cdec hsub hx; sym => fsteps; ftactic =>
                                                  cdec hsub hx; cstep0 hsub hx
                                                  sym => fsteps; ftactic => exact hx
                                    · intro Jx hJx; cstep1 hsub hInv body; cstep1 hsub hInv bt
                                      by_cases hbt : bt = 6#32
                                      · cases hlt : mCnt.ult sz
                                        · simp only [hbt, hlt, Bool.false_eq_true, and_false,
                                            ↓reduceIte] at hInv; subst hbt
                                          sym => fsteps; ftactic => exact hInv
                                        · simp only [hbt, hlt, and_self, ↓reduceIte] at hInv
                                          subst hbt; sym => fsteps; ftactic =>
                                            cstep1 hsub hInv body2
                                            exact ih (n, body2, mCnt + 1#64) _ (Nat.lt_succ_self n)
                                              hInv
                                      · rw [ite_eq_right (fun hc => hbt hc.1)] at hInv
                                        sym => fsteps; ftactic => exact hInv
                                rw [ite_eq_right hft] at ha; sym => fsteps_nogrp; ftactic =>
                                  refine wp_join_group (fun (same, ()) m4 =>
                                    leanTcWhnfSameCont Γc rt tc st pool e data sz f cr cp cache Q
                                      same m4) ?_ ?_
                                  · rintro _ ⟨same, ⟨⟩⟩ m4 hs; dsimp only [leanTcWhnfSameCont] at hs
                                    by_cases hs2 : same = 2#32
                                    · rw [ite_eq_left hs2] at hs; subst hs2
                                      sym => fsteps; ftactic =>
                                        cstep0 hsub hs; refine wp_tcFailTail hs fun _ _ hs => ?_
                                        cdec hsub hs; cstep0 hsub hs; cdec hsub hs
                                        exact wp_recExitRet hok0 hs rfl
                                    rw [ite_eq_right hs2] at hs; by_cases hs0 : same ≠ 0#32
                                    · rw [ite_eq_left hs0] at hs
                                      let recCont (cr32 cp32 : BitVec 32) (m' : Mem 64) : Prop :=
                                        cCall1 Γc "lk_tc_reduce_recursor" t2ii i64
                                          (tc, e, cr32, cp32, ()) (fun rawRr =>
                                            mAdoptTcOptRes Γc rt tc rawRr
                                              (fun ec => cDec Γc rt f
                                                (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                                  (cDec Γc rt 1#64 (scopedRecDepthExit tc
                                                    (fun m3 => Q (false, 0#64, ec, ()) m3)))))
                                              (cInc Γc e (cDec Γc rt f
                                                (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                                  (cDec Γc rt 1#64 (scopedRecDepthExit tc
                                                    (fun m3 => Q (true, e, 0#32, ()) m3))))))
                                              (fun rr => cCall Γc "lean__tc_whnf_core_cached" t3bbb
                                                tExpE (rt, tc, rr, cr, cp, false, ()) (fun res =>
                                                  cDec Γc rt rr (cDec Γc rt f
                                                    (cCall0 Γc "lk_tc_u64_vec_free" t2
                                                      (rt, data, ()) (cDec Γc rt 1#64
                                                        (scopedRecDepthExit tc
                                                          (fun m3 => Q res m3)))))))) m'
                                      sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_group (fun (cr32, ()) m' =>
                                          recCont cr32 (if cp then 1#32 else 0#32) m') ?_ ?_
                                        · rintro _ ⟨cr32, ⟨⟩⟩ m' hs
                                          sym => fsteps_nogrp; ftactic =>
                                            refine wp_join_group (fun (cp32, ()) m'' =>
                                              recCont cr32 cp32 m'') ?_ ?_
                                            · rintro _ ⟨cp32, ⟨⟩⟩ m'' hs; dsimp only [recCont] at hs
                                              cstep1 hsub hs rawRr
                                              dsimp only [mAdoptTcOptRes] at hs
                                              rcases hs with ⟨e1, Re1, hme1, hs⟩
                                              by_cases he1 : e1 ≠ 0#32
                                              · rw [ite_eq_left he1] at hs
                                                by_cases hr0 : rawRr ≠ 0#64
                                                · rw [ite_eq_left hr0] at hs
                                                  sym => fsteps; ftactic =>
                                                    clear hme1; cdec hsub hs
                                                    rcases hs with ⟨e2, Re2, hme2, hs⟩
                                                    sym => fsteps; ftactic =>
                                                      clear hme2; cdec hsub hs; cstep0 hsub hs
                                                      cdec hsub hs; exact wp_recExitRet hok0 hs rfl
                                                · rw [ite_eq_right hr0] at hs; cnot hr0
                                                  sym => fsteps; ftactic =>
                                                    clear hme1; cdec hsub hs; cstep0 hsub hs
                                                    cdec hsub hs; exact wp_recExitRet hok0 hs rfl
                                              rw [ite_eq_right he1] at hs; cnot he1
                                              by_cases hr0 : rawRr = 0#64
                                              · rw [ite_eq_left hr0] at hs; subst hr0
                                                sym => fsteps; ftactic =>
                                                  clear hme1; cstep0 hsub hs
                                                  sym => fsteps; ftactic =>
                                                    cdec hsub hs; cstep0 hsub hs; cdec hsub hs
                                                    exact wp_recExitRet hok0 hs rfl
                                              · rw [ite_eq_right hr0] at hs
                                                sym => fsteps; ftactic =>
                                                  clear hme1; cstepE hsub hs okR rR errR
                                                  cdec hsub hs; cdec hsub hs; cstep0 hsub hs
                                                  cdec hsub hs; exact wp_recExitRet hok0 hs rfl
                                            · intro Jcp hJcp; cases cp <;>
                                                (sym => fsteps; ftactic => exact hs)
                                        · intro Jcr hJcr; cases cr <;>
                                            (sym => fsteps; ftactic => exact hs)
                                    rw [ite_eq_right hs0] at hs; cnot hs0; sym => fsteps; ftactic =>
                                      cstep1 hsub hs appRaw; dsimp only [mAdoptExpr] at hs
                                      by_cases ha0 : appRaw = 0#64
                                      · rw [ite_eq_left ha0] at hs; subst ha0
                                        sym => fsteps; ftactic =>
                                          cstep0 hsub hs
                                          refine wp_tcFailTail hs fun _ _ hs => ?_
                                          sym => fsteps; ftactic =>
                                            cdec hsub hs; cstep0 hsub hs; cdec hsub hs
                                            exact wp_recExitRet hok0 hs rfl
                                      rw [ite_eq_right ha0] at hs; sym => fsteps; ftactic =>
                                        cstepE hsub hs okA rA errA; cases okA
                                        · simp only [↓reduceIte] at hs; sym => fsteps; ftactic =>
                                            cdec hsub hs; cdec hsub hs; cstep0 hsub hs; cdec hsub hs
                                            exact wp_recExitRet hok0 hs rfl
                                        · simp only [Bool.true_eq_false, ↓reduceIte] at hs
                                          sym => fsteps; ftactic =>
                                            cdec hsub hs; cdec hsub hs; cdec hsub hs
                                            sym => fsteps; ftactic =>
                                              cdec hsub hs; cstep0 hsub hs
                                              sym => fsteps; ftactic => exact hs
                                  · intro Jsame hJsame; by_cases hfe : f = f0
                                    · rw [ite_eq_left hfe] at ha; subst hfe
                                      sym => fsteps; ftactic => exact ha
                                    · rw [ite_eq_right hfe] at ha; sym => fsteps; ftactic =>
                                        cstep1 hsub ha sm; exact hJsame (sm, ()) _ ha
                          · intro Jc hJc; cstep1 hsub hd n; by_cases hn : n = 0#64
                            · rw [ite_eq_left hn] at hd; subst hn
                              sym => fsteps; ftactic => exact hd
                            · rw [ite_eq_right hn] at hd
                              have hgt : (0#64 : BitVec 64).ult n = true := by
                                simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod,
                                  decide_eq_true_eq]
                                have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
                              sym => fsteps; ftactic =>
                                cstep1 hsub hd raw; by_cases hr : raw = 0#64
                                · rw [ite_eq_left hr] at hd; subst hr
                                  sym => fsteps; ftactic => exact hd
                                · rw [ite_eq_right hr] at hd; sym => fsteps; ftactic =>
                                    cstep1 hsub hd hd0; exact hJc (raw, n, n, hd0, ()) _ hd
                      · rw [ite_eq_right h5] at hd; sym => fsteps; ftactic =>
                          cstep1 hsub hd lb; cstep1 hsub hd lv; cstep1 hsub hd instRaw
                          dsimp only [mAdoptExpr] at hd; by_cases hi0 : instRaw = 0#64
                          · rw [ite_eq_left hi0] at hd; subst hi0; sym => fsteps; ftactic =>
                              cstep0 hsub hd; refine wp_tcFailTail hd fun _ _ hd => ?_
                              sym => fsteps; ftactic =>
                                cdec hsub hd; exact wp_recExitRet hok0 hd rfl
                          rw [ite_eq_right hi0] at hd; sym => fsteps; ftactic =>
                            cstepE hsub hd okL rL errL; cases okL
                            · simp only [↓reduceIte] at hd; sym => fsteps; ftactic =>
                                cdec hsub hd; cdec hsub hd; exact wp_recExitRet hok0 hd rfl
                            · simp only [Bool.true_eq_false, ↓reduceIte] at hd
                              sym => fsteps; ftactic =>
                                cdec hsub hd; cdec hsub hd; cdec hsub hd
                                sym => fsteps; ftactic => exact hd
              · intro Jd hJd; cases cache
                · simp only [Bool.false_eq_true, ↓reduceIte] at ha
                  sym => fsteps; ftactic => exact ha
                · simp only [↓reduceIte] at ha; sym => fsteps; ftactic =>
                    cstep0 hsub ha; sym => fsteps; ftactic =>
                      cstep1 hsub ha hit; by_cases hoom : hit = 2#64
                      · rw [ite_eq_left hoom] at ha; subst hoom; sym => fsteps; ftactic =>
                          cstep0 hsub ha; refine wp_tcFailTail ha fun _ _ ha => ?_
                          exact wp_recExitRet hok0 ha rfl
                      rw [ite_eq_right hoom] at ha; by_cases hhit : hit ≠ 0#64
                      · rw [ite_eq_left hhit] at ha; sym => fsteps; ftactic =>
                          cstep0 hsub ha; exact wp_recExitRet hok0 ha rfl
                      · rw [ite_eq_right hhit] at ha; cnot hhit; sym => fsteps; ftactic => exact ha
          · intro Ja hJa; by_cases h1 : tag = 1#32
            · rw [ite_eq_left h1] at hg; subst h1; sym => fsteps; ftactic =>
                cstep1 hsub hg il; by_cases hil : il = 0#32
                · rw [ite_eq_left hil] at hg; subst hil; sym => fsteps; ftactic =>
                    cstep0 hsub hg; exact wp_recExitRet hok0 hg rfl
                · rw [ite_eq_right hil] at hg; sym => fsteps; ftactic => exact hg
            · rw [ite_eq_right h1] at hg; sym => fsteps; ftactic => exact hg
    · intro Jg hJg; rcases h with ⟨err, Re, hme, h⟩
      by_cases herr : err ≠ 0#32
      · rw [ite_eq_left herr] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩
      rw [ite_eq_right herr] at h; cnot herr
      rcases h with ⟨rd, maxRd, fuel, Rr, hmr, h⟩
      cases hult : rd.ult maxRd
      · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
          clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
      · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h; by_cases hfl0 : fuel = 0#64
        · rw [ite_eq_left hfl0] at h; subst hfl0; sym => fsteps; ftactic =>
            clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
        · rw [ite_eq_right hfl0] at h; sym => fsteps; ftactic =>
            clear hme; refine ⟨rfl, h _ (by framecalc)⟩

theorem lk_tc_whnf_core_cached_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfCoreCachedSpec Γc xs m Q X →
      Func.wp Γ lk_tc_whnf_core_cached.body xs m Q X := by
  dsimp [lk_tc_whnf_core_cached]; rintro ⟨tc, e, cr, cp, cache, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_core_cached_body; dsimp only [lkTcWhnfCoreCachedSpec, cWrapExpE] at h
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
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

/-! ## 6. Composable Step-Environments (`10` Remaining + Full `30/30` `Whnf.lean`) -/

/-- All `10` remaining `Whnf.lean` functions certified in this module (`7` `namespace lean` + `3`
`extern "C"` wrappers). -/
@[expose] def lkTcWhnfRemFns : List Fn :=
  [ lean__tc_reduce_proj_core, lk_tc_reduce_proj_core
  , lean__tc_whnf_core_cached, lk_tc_whnf_core_cached
  , lean__tc_reduce_bin_nat_op, lean__tc_reduce_pow
  , lean__tc_reduce_shiftLeft, lean__tc_reduce_bin_nat_pred
  , lean__tc_reduce_nat, lk_tc_reduce_nat ]

/-- One-step specification environment for the `10` remaining `Whnf.lean` functions over `Γc`,
directly pluggable into Wave 4f `EngineWpFullRec.lean`. -/
@[expose] def lkTcWhnfRemStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_reduce_proj_core", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceProjCoreSpec Γc xs m Q X
  | "lk_tc_reduce_proj_core", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcReduceProjCoreSpec Γc xs m Q X
  | "lean__tc_whnf_core_cached", [.bits 64, .bits 64, .bits 64, .bool, .bool, .bool],
      [.bool, .bits 64, .bits 32] => leanTcWhnfCoreCachedSpec Γc xs m Q X
  | "lk_tc_whnf_core_cached", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfCoreCachedSpec Γc xs m Q X
  | "lean__tc_reduce_bin_nat_op", [.bits 64, .bits 64, .bits 32, .bits 64, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceBinNatOpSpec Γc xs m Q X
  | "lean__tc_reduce_pow", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReducePowSpec Γc xs m Q X
  | "lean__tc_reduce_shiftLeft", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceShiftLeftSpec Γc xs m Q X
  | "lean__tc_reduce_bin_nat_pred", [.bits 64, .bits 64, .bits 32, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceBinNatPredSpec Γc xs m Q X
  | "lean__tc_reduce_nat", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceNatSpec Γc xs m Q X
  | "lk_tc_reduce_nat", [.bits 64, .bits 64], [.bits 64] => lkTcReduceNatSpec Γc xs m Q X
  | _, _, _ => False

/-- Complete `30/30` one-step specification environment for ALL functions in `TypeChecker/Whnf.lean`
(`20` from `EngineWpCore` + `10` from `EngineWpWhnf`). -/
@[expose] def lkTcWhnfAllStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsureSortCoreSpec Γc xs m Q X
  | "lean__tc_ensure_pi_core", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsurePiCoreSpec Γc xs m Q X
  | "lean__tc_ensure_sort", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsureSortSpec Γc xs m Q X
  | "lean__tc_ensure_pi", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsurePiSpec Γc xs m Q X
  | "lean__tc_ensure_type", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcEnsureTypeSpec Γc xs m Q X
  | "lean__tc_is_prop", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 32] => leanTcIsPropSpec Γc xs m Q X
  | "lean__tc_whnf_fvar", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] => leanTcWhnfFvarSpec Γc xs m Q X
  | "lean__tc_reduce_proj", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceProjSpec Γc xs m Q X
  | "lean__tc_whnf_core", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] => leanTcWhnfCoreSpec Γc xs m Q X
  | "lean__tc_whnf", [.bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcWhnfSpec Γc xs m Q X
  | "lk_tc_ensure_sort_core", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsureSortCoreSpec Γc xs m Q X
  | "lk_tc_ensure_pi_core", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsurePiCoreSpec Γc xs m Q X
  | "lk_tc_ensure_sort", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcEnsureSortSpec Γc xs m Q X
  | "lk_tc_ensure_pi", [.bits 64, .bits 64, .bits 64], [.bits 64] => lkTcEnsurePiSpec Γc xs m Q X
  | "lk_tc_ensure_type", [.bits 64, .bits 64], [.bits 64] => lkTcEnsureTypeSpec Γc xs m Q X
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => lkTcIsPropSpec Γc xs m Q X
  | "lk_tc_whnf_fvar", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfFvarSpec Γc xs m Q X
  | "lk_tc_reduce_proj", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcReduceProjSpec Γc xs m Q X
  | "lk_tc_whnf_core", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfCoreSpec Γc xs m Q X
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] => lkTcWhnfSpec Γc xs m Q X
  | "lean__tc_reduce_proj_core", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceProjCoreSpec Γc xs m Q X
  | "lk_tc_reduce_proj_core", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcReduceProjCoreSpec Γc xs m Q X
  | "lean__tc_whnf_core_cached", [.bits 64, .bits 64, .bits 64, .bool, .bool, .bool],
      [.bool, .bits 64, .bits 32] => leanTcWhnfCoreCachedSpec Γc xs m Q X
  | "lk_tc_whnf_core_cached", [.bits 64, .bits 64, .bits 32, .bits 32, .bits 32], [.bits 64] =>
      lkTcWhnfCoreCachedSpec Γc xs m Q X
  | "lean__tc_reduce_bin_nat_op", [.bits 64, .bits 64, .bits 32, .bits 64, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceBinNatOpSpec Γc xs m Q X
  | "lean__tc_reduce_pow", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReducePowSpec Γc xs m Q X
  | "lean__tc_reduce_shiftLeft", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceShiftLeftSpec Γc xs m Q X
  | "lean__tc_reduce_bin_nat_pred", [.bits 64, .bits 64, .bits 32, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceBinNatPredSpec Γc xs m Q X
  | "lean__tc_reduce_nat", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceNatSpec Γc xs m Q X
  | "lk_tc_reduce_nat", [.bits 64, .bits 64], [.bits 64] => lkTcReduceNatSpec Γc xs m Q X
  | _, _, _ => False

private theorem whnfStep_cons {Γ S : Env} {f : Fn} {fs : List Fn}
    (hf : ∀ xs m Q X, S f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hfs : ∀ g ∈ fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ g ∈ f :: fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X :=
  fun _ hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs _)

/-- Step-soundness theorem for all `10` remaining `Whnf.lean` functions. -/
theorem lkTcWhnfRem_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcWhnfRemFns, ∀ xs m Q X,
      lkTcWhnfRemStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  let c := @whnfStep_cons Γ (lkTcWhnfRemStepEnv Γc)
  exact c (lean__tc_reduce_proj_core_wp Γ Γc hsub) <| c (lk_tc_reduce_proj_core_wp Γ Γc hsub) <|
    c (lean__tc_whnf_core_cached_wp Γ Γc hsub) <| c (lk_tc_whnf_core_cached_wp Γ Γc hsub) <|
    c (lean__tc_reduce_bin_nat_op_wp Γ Γc hsub) <| c (lean__tc_reduce_pow_wp Γ Γc hsub) <|
    c (lean__tc_reduce_shiftLeft_wp Γ Γc hsub) <| c (lean__tc_reduce_bin_nat_pred_wp Γ Γc hsub) <|
    c (lean__tc_reduce_nat_wp Γ Γc hsub) <| c (lk_tc_reduce_nat_wp Γ Γc hsub) fun _ h => by cases h

/-- Complete `30/30` (`100%`) step-soundness theorem for ALL `lkTcWhnf_fns` in `Whnf.lean`! -/
theorem lkTcWhnfAll_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcWhnf_fns, ∀ xs m Q X,
      lkTcWhnfAllStepEnv Γc fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X := by
  let c := @whnfStep_cons Γ (lkTcWhnfAllStepEnv Γc)
  exact c (lean__tc_reduce_proj_core_wp Γ Γc hsub) <| c (lean__tc_reduce_proj_wp Γ Γc hsub) <|
    c (lean__tc_whnf_fvar_wp Γ Γc hsub) <| c (lean__tc_whnf_core_cached_wp Γ Γc hsub) <|
    c (lean__tc_whnf_core_wp Γ Γc hsub) <| c (lean__tc_reduce_bin_nat_op_wp Γ Γc hsub) <|
    c (lean__tc_reduce_pow_wp Γ Γc hsub) <| c (lean__tc_reduce_shiftLeft_wp Γ Γc hsub) <|
    c (lean__tc_reduce_bin_nat_pred_wp Γ Γc hsub) <| c (lean__tc_reduce_nat_wp Γ Γc hsub) <|
    c (lean__tc_whnf_wp Γ Γc hsub) <| c (lean__tc_ensure_sort_core_wp Γ Γc hsub) <|
    c (lean__tc_ensure_pi_core_wp Γ Γc hsub) <| c (lean__tc_ensure_sort_wp Γ Γc hsub) <|
    c (lean__tc_ensure_pi_wp Γ Γc hsub) <| c (lean__tc_ensure_type_wp Γ Γc hsub) <|
    c (lean__tc_is_prop_wp Γ Γc hsub) <| c (lk_tc_reduce_proj_core_wp Γ Γc hsub) <|
    c (lk_tc_reduce_proj_wp Γ Γc hsub) <| c (lk_tc_whnf_fvar_wp Γ Γc hsub) <|
    c (lk_tc_whnf_core_cached_wp Γ Γc hsub) <| c (lk_tc_whnf_core_wp Γ Γc hsub) <|
    c (lk_tc_reduce_nat_wp Γ Γc hsub) <| c (lk_tc_whnf_wp Γ Γc hsub) <|
    c (lk_tc_ensure_sort_core_wp Γ Γc hsub) <| c (lk_tc_ensure_pi_core_wp Γ Γc hsub) <|
    c (lk_tc_ensure_sort_wp Γ Γc hsub) <| c (lk_tc_ensure_pi_wp Γ Γc hsub) <|
    c (lk_tc_ensure_type_wp Γ Γc hsub) <| c (lk_tc_is_prop_wp Γ Γc hsub) fun _ h => by cases h

/-! ## 7. Concrete Finite-`Mem 64` Non-Vacuity Witnesses (`4` Witnesses) -/

@[expose] def nvWhnfTc : BitVec 64 := 0x1000#64
@[expose] def nvWhnfSt : BitVec 64 := 0x1080#64
@[expose] def nvWhnfArgs : BitVec 64 := 0x1098#64
@[expose] def nvWhnfRt : BitVec 64 := 0x3000#64
@[expose] def nvWhnfPool : BitVec 64 := 0x4000#64
@[expose] def nvWhnfEnv : BitVec 64 := 0x4100#64
@[expose] def nvWhnfApp : BitVec 64 := 0x5000#64
@[expose] def nvWhnfLam1 : BitVec 64 := 0x5010#64
@[expose] def nvWhnfLam2 : BitVec 64 := 0x5020#64
@[expose] def nvWhnfBody : BitVec 64 := 0x5030#64
@[expose] def nvWhnfArg0 : BitVec 64 := 0x5040#64
@[expose] def nvWhnfArg1 : BitVec 64 := 0x5050#64
@[expose] def nvWhnfRes : BitVec 64 := 0x5060#64
@[expose] def nvWhnfCtor : BitVec 64 := 0x5070#64
@[expose] def nvWhnfSName : BitVec 64 := 0x5080#64
@[expose] def nvWhnfCi : BitVec 64 := 0x5090#64

/-- Concrete 168-byte heap image at `nvWhnfTc = 0x1000` holding `LkTypeChecker` (`rec_depth = 0`,
`max_rec_depth = 100`, `fuel = fl`, `diag.err = 0`, `nat_max_size = 1024`), `LkTcState` header
(`rt`, `pool`, `env`), and a 2-slot `u64` app-argument buffer `[nvWhnfArg0, nvWhnfArg1]`. -/
@[expose] def nvWhnfMemBytes (fl : BitVec 64) : List UInt8 :=
  Int.toBytes 8 nvWhnfSt.toInt ++ List.replicate 40 0 ++
  Int.toBytes 8 (0#64 : BitVec 64).toInt ++ Int.toBytes 8 (100#64 : BitVec 64).toInt ++
  Int.toBytes 8 fl.toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 36 0 ++
  Int.toBytes 8 (1024#64 : BitVec 64).toInt ++ List.replicate 8 0 ++
  Int.toBytes 8 nvWhnfRt.toInt ++ Int.toBytes 8 nvWhnfPool.toInt ++
  Int.toBytes 8 nvWhnfEnv.toInt ++ Int.toBytes 8 nvWhnfArg0.toInt ++
  Int.toBytes 8 nvWhnfArg1.toInt

@[expose] def nvWhnfPad : Mem 64 → Prop :=
  bytes (nvWhnfTc + 8#64) (List.replicate 40 0) ⋆
  bytes (nvWhnfTc + 76#64) (List.replicate 36 0) ⋆
  bytes (nvWhnfTc + 120#64) (List.replicate 8 0)

@[expose] def nvWhnfHeap (rd fl : BitVec 64) : Mem 64 → Prop :=
  cell64 nvWhnfTc nvWhnfSt ⋆ cell64 nvWhnfSt nvWhnfRt ⋆
  cell64 (nvWhnfSt + 8#64) nvWhnfPool ⋆ cell64 (nvWhnfSt + 16#64) nvWhnfEnv ⋆
  cell64 nvWhnfArgs nvWhnfArg0 ⋆ cell64 (nvWhnfArgs + 8#64) nvWhnfArg1 ⋆
  cell64 (nvWhnfTc + 48#64) rd ⋆ cell64 (nvWhnfTc + 56#64) 100#64 ⋆
  cell64 (nvWhnfTc + 64#64) fl ⋆ cell (t := i32) (nvWhnfTc + 72#64) 0#32 ⋆
  cell64 (nvWhnfTc + 112#64) 1024#64 ⋆ nvWhnfPad

private theorem whnf_eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

/-- Constructive proof that `(nvWhnfMemBytes fl).At nvWhnfTc` satisfies `nvWhnfHeap 0#64 fl`! -/
theorem nv_whnf_mem_heap (fl : BitVec 64) :
    nvWhnfHeap 0#64 fl ((nvWhnfMemBytes fl).At nvWhnfTc) := by
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun v => Int.toBytes_length 8 _
  have h4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length = 4 := Int.toBytes_length 4 _
  have hc64 : ∀ a v, Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := fun _ _ => rfl
  have hc32 : Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (nvWhnfTc + 72#64)) =
      cell (t := i32) (nvWhnfTc + 72#64) 0#32 := by unfold cell; rfl
  have hb : ∀ a bs, Eq (bs.At a) = bytes a bs := fun _ _ => rfl
  have h0 : Eq ((nvWhnfMemBytes fl).At nvWhnfTc) =
      (cell64 nvWhnfTc nvWhnfSt ⋆ (bytes (nvWhnfTc + 8#64) (List.replicate 40 0) ⋆
       (cell64 (nvWhnfTc + 48#64) 0#64 ⋆ (cell64 (nvWhnfTc + 56#64) 100#64 ⋆
       (cell64 (nvWhnfTc + 64#64) fl ⋆ (cell (t := i32) (nvWhnfTc + 72#64) 0#32 ⋆
       (bytes (nvWhnfTc + 76#64) (List.replicate 36 0) ⋆
       (cell64 (nvWhnfTc + 112#64) 1024#64 ⋆ (bytes (nvWhnfTc + 120#64) (List.replicate 8 0) ⋆
       (cell64 nvWhnfSt nvWhnfRt ⋆ (cell64 (nvWhnfSt + 8#64) nvWhnfPool ⋆
       (cell64 (nvWhnfSt + 16#64) nvWhnfEnv ⋆ (cell64 nvWhnfArgs nvWhnfArg0 ⋆
        cell64 (nvWhnfArgs + 8#64) nvWhnfArg1))))))))))))) := by
    unfold nvWhnfMemBytes; simp only [List.append_assoc]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine whnf_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvWhnfTc + 8#64 + 40#64 = nvWhnfTc + 48#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvWhnfTc + 48#64 + 8#64 = nvWhnfTc + 56#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvWhnfTc + 56#64 + 8#64 = nvWhnfTc + 64#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvWhnfTc + 64#64 + 8#64 = nvWhnfTc + 72#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) hc32 ?_
    simp only [h4, show nvWhnfTc + 72#64 + 4#64 = nvWhnfTc + 76#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvWhnfTc + 76#64 + 36#64 = nvWhnfTc + 112#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvWhnfTc + 112#64 + 8#64 = nvWhnfTc + 120#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvWhnfTc + 120#64 + 8#64 = nvWhnfSt by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvWhnfSt + 8#64 + 8#64 = nvWhnfSt + 16#64 by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvWhnfSt + 16#64 + 8#64 = nvWhnfArgs by decide]
    refine whnf_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8]; exact hc64 _ _
  have hm := mem_at_cast h0; unfold nvWhnfHeap nvWhnfPad; fperm hm

/-- Concrete callee environment exercising `whnf_core_cached` (2-deep λ β-loop), `reduce_proj_core`
(constructor field projection), `reduce_nat` → `reduce_bin_nat_op`, and `reduce_pow` overflow. -/
@[expose] def nvWhnfΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_set_err", [.bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] => Q () m
  | "lk_tc_sync_env", [.bits 64], [] => Q () m
  | "lk_tc_u64_vec_free", [.bits 64, .bits 64], [] => Q () m
  | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvWhnfArgs, ()) m
  | "lk_tc_u64_vec_fill_fwd", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvWhnfCtor, ()) m
  | "lk_tc_u64_vec_fill_rev", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvWhnfLam1, ()) m
  | "lk_expr_get_app_num_args", [.bits 64], [.bits 64] => Q (2#64, ()) m
  | "lk_expr_map_find", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_expr_map_insert", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      Q (0#32, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] =>
      let e := xs.1
      Q (if e = nvWhnfApp then 5#32 else if e = nvWhnfLam1 ∨ e = nvWhnfLam2 then 6#32
         else if e = nvWhnfCtor then 4#32 else 0#32, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] =>
      let e := xs.1; let i := xs.2.1
      Q (if e = nvWhnfLam1 ∧ i = 2#32 then nvWhnfLam2
         else if e = nvWhnfLam2 ∧ i = 2#32 then nvWhnfBody
         else if e = nvWhnfApp ∧ i = 0#32 then nvWhnfCtor
         else if e = nvWhnfCtor ∧ i = 0#32 then nvWhnfSName
         else if e = nvWhnfCtor ∧ i = 1#32 then 1#64
         else if e = nvWhnfRes ∧ i = 0#32 then nvWhnfApp
         else nvWhnfArg0, ()) m
  | "lk_env_find_rt", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvWhnfCi, ()) m
  | "lk_cinfo_is_ctor", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_cinfo_val", [.bits 64], [.bits 64] => Q (nvWhnfCi, ()) m
  | "lk_ctor_val_induct", [.bits 64], [.bits 64] => Q (nvWhnfSName, ()) m
  | "lk_ctor_val_nparams", [.bits 64], [.bits 64] => Q (3#64, ()) m
  | "lk_nat_to_u64_sat", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_name_is_nat_op", [.bits 64], [.bits 32] => Q (2#32, ()) m
  | "lk_expr_to_nat_val", [.bits 64], [.bits 64] => Q (5#64, ()) m
  | "lk_tc_get_count_arg", [.bits 64, .bits 64], [.bits 64] => Q (10#64, ()) m
  | "lk_nat_size_in_bytes", [.bits 64], [.bits 64] => Q (512#64, ()) m
  | "lk_tc_check_nat_size", [.bits 64, .bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_reduce_nat_binop", [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64], [.bits 64] =>
      Q (nvWhnfRes, ()) m
  | "lk_expr_instantiate", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (nvWhnfBody, ()) m
  | "lk_apply_rev_args", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (nvWhnfBody, ()) m
  | "lean__tc_whnf_core", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bits 64, .bits 32] => Q (true, nvWhnfLam1, 0#32, ()) m
  | "lean__tc_whnf_core_cached", [.bits 64, .bits 64, .bits 64, .bool, .bool, .bool],
      [.bool, .bits 64, .bits 32] => Q (true, nvWhnfRes, 0#32, ()) m
  | "lean__tc_whnf", [.bits 64, .bits 64, .bits 64], [.bool, .bits 64, .bits 32] =>
      Q (true, nvWhnfArg0, 0#32, ()) m
  | _, _, _ => False

private theorem envSub_refl_whnf (Γ : Env) : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h

private theorem nvCall {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k : Post bs} {m : Mem 64}
    (r : Tup Val bs)
    (h : nvWhnfΓ f as bs xs m (fun r' m' => r' = r ∧ m' = m) (fun _ _ _ _ => False))
    (hk : k r m) : cCall nvWhnfΓ f as bs xs k m :=
  ⟨_, h, fun _ _ ⟨hr, hm⟩ => hr ▸ hm ▸ hk⟩

end

local macro "nvc" r:term : tactic =>
  `(tactic| (refine nvCall $r ⟨by decide, rfl⟩ ?_; try dsimp only))

public section

/-- **Concrete Non-Vacuity Witness 1 (`nv_tc_whnf_core_cached_beta_concrete`):** steps through
`lean__tc_whnf_core_cached.body` on concrete 168-byte heap `(nvWhnfMemBytes 5#64).At nvWhnfTc`
(`rec_depth = 0`, `fuel = 5#64`), taking **2 real iterations** of `leanTcWhnfBetaLoop` on a 2-deep
nested lambda (`nvWhnfLam1 → nvWhnfLam2 → nvWhnfBody`), decrementing `fuel` (`5#64 → 4#64`),
restoring `rec_depth` (`0 → 1 → 0`), and returning `(true, nvWhnfRes, 0#32)`! -/
theorem nv_tc_whnf_core_cached_beta_concrete (X : XPost) :
    Func.wp nvWhnfΓ lean__tc_whnf_core_cached.body (nvWhnfRt, nvWhnfTc, nvWhnfApp, false, false,
      true, ()) ((nvWhnfMemBytes 5#64).At nvWhnfTc)
      (fun r m' => r = (true, nvWhnfRes, 0#32, ()) ∧ nvWhnfHeap 0#64 4#64 m') X := by
  dsimp [lean__tc_whnf_core_cached]
  refine lean__tc_whnf_core_cached_wp nvWhnfΓ nvWhnfΓ (envSub_refl_whnf _) _ _ _ X ?_
  dsimp only [leanTcWhnfCoreCachedSpec, scopedRecDepthEnter, mRd32]
  have hm := nv_whnf_mem_heap 5#64
  refine ⟨0#32, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨0#64, 100#64, 5#64, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  intro m1 hm1
  have hm1' : nvWhnfHeap 1#64 4#64 m1 := by unfold nvWhnfHeap; fperm hm1
  nvc (5#32, ()); rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [leanTcWhnfCoreAfterEasy]
  refine ⟨nvWhnfSt, _, by unfold nvWhnfHeap at hm1'; fperm hm1',
    nvWhnfPool, _, by unfold nvWhnfHeap at hm1'; fperm hm1', ?_⟩
  dsimp only; rw [ite_eq_left rfl]
  nvc (); nvc (0#64, ()); rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [leanTcWhnfCoreDisp, leanTcWhnfCoreApp, whnfCollectAppRevArgs]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  nvc (2#64, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfArgs, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfLam1, ()); dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right (by decide)]
  nvc (true, nvWhnfLam1, 0#32, ()); rw [ite_eq_right (by decide)]
  nvc (6#32, ()); rw [ite_eq_left rfl]
  refine ⟨2, ?_⟩; dsimp only [leanTcWhnfBetaLoop]
  nvc (nvWhnfLam2, ()); nvc (6#32, ()); rw [ite_eq_left (by decide)]
  nvc (nvWhnfLam2, ())
  nvc (nvWhnfBody, ()); nvc (0#32, ()); rw [ite_eq_right (by decide)]
  dsimp only [leanTcWhnfBetaCont]
  nvc (nvWhnfBody, ()); nvc (nvWhnfBody, ()); dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  nvc (nvWhnfBody, ()); dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  nvc (true, nvWhnfRes, 0#32, ()); rw [ite_eq_right (by decide)]
  nvc (0#32, ()); nvc (0#32, ()); nvc (0#32, ()); nvc (0#32, ()); nvc (0#32, ()); nvc ()
  dsimp only [leanTcWhnfCoreCacheStore]; rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
  nvc (0#32, ()); rw [ite_eq_right (by decide)]
  refine ⟨1#64, _, by unfold nvWhnfHeap at hm1'; fperm hm1', fun m2 hm2 => ⟨rfl, ?_⟩⟩
  unfold nvWhnfHeap; fperm hm2

/-- **Concrete Non-Vacuity Witness 2 (`nv_tc_reduce_proj_core_concrete`):** steps through
`lean__tc_reduce_proj_core.body` on concrete 168-byte heap `(nvWhnfMemBytes 5#64).At nvWhnfTc`,
reading field `args[nparams + idx] = args[1] = nvWhnfArg1` directly from concrete memory
`nvWhnfArgs + 8#64` and returning `(true, true, nvWhnfArg1, 0#32)`! -/
theorem nv_tc_reduce_proj_core_concrete (X : XPost) :
    Func.wp nvWhnfΓ lean__tc_reduce_proj_core.body
      (nvWhnfRt, nvWhnfTc, nvWhnfApp, nvWhnfSName, 0#64, ())
      ((nvWhnfMemBytes 5#64).At nvWhnfTc)
      (fun r m' => r = (true, true, nvWhnfArg1, 0#32, ()) ∧
        m' = (nvWhnfMemBytes 5#64).At nvWhnfTc) X := by
  dsimp [lean__tc_reduce_proj_core]
  refine lean__tc_reduce_proj_core_wp nvWhnfΓ nvWhnfΓ (envSub_refl_whnf _) _ _ _ X ?_
  dsimp only [leanTcReduceProjCoreSpec]
  have hm := nv_whnf_mem_heap 5#64
  nvc (5#32, ()); rw [ite_eq_right (by decide)]
  dsimp only [leanTcReduceProjCoreBody, collectAppArgsSpec]
  nvc (2#64, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfArgs, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfCtor, ()); rw [ite_eq_right (by decide)]
  nvc (4#32, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfSName, ()); dsimp only [whnfTcGetCinfo, whnfTcFindCinfo]
  refine ⟨nvWhnfSt, _, by unfold nvWhnfHeap at hm; fperm hm,
    nvWhnfEnv, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  refine ⟨nvWhnfRt, _, by unfold nvWhnfHeap at hm; fperm hm,
    nvWhnfPool, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  nvc (nvWhnfCi, ()); rw [ite_eq_right (by decide)]
  nvc (1#32, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfCi, ()); nvc (nvWhnfSName, ())
  refine ⟨nvWhnfSt, _, by unfold nvWhnfHeap at hm; fperm hm,
    nvWhnfPool, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  dsimp only [whnfNameEq]; rw [ite_eq_left rfl, ite_eq_right (by decide)]
  nvc (3#64, ()); nvc (1#64, ()); rw [ite_eq_left (by decide)]
  refine ⟨nvWhnfArg1, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  nvc (); nvc (); nvc (0#32, ()); exact ⟨rfl, rfl⟩

/-- **Concrete Non-Vacuity Witness 3 (`nv_tc_reduce_nat_add_concrete`):** executes the real 2-step
call chain `lean__tc_reduce_nat.body` → `lean__tc_reduce_bin_nat_op.body` (`Nat.add`, `op = 2#32`,
`check_size = true`) on concrete 168-byte heap `(nvWhnfMemBytes 5#64).At nvWhnfTc`, returning
`(true, true, nvWhnfRes, 0#32)`! -/
theorem nv_tc_reduce_nat_add_concrete (X : XPost) :
    let Γ2 : Env := fun f as bs xs m Q X' =>
      (f = "lean__tc_reduce_bin_nat_op" ∧
       ∃ (has : as = lean__tc_reduce_bin_nat_op.as) (hbs : bs = lean__tc_reduce_bin_nat_op.rs),
         Func.wp nvWhnfΓ lean__tc_reduce_bin_nat_op.body (has ▸ xs) m
           (fun r => Q (hbs ▸ r)) X') ∨ nvWhnfΓ f as bs xs m Q X'
    Func.wp Γ2 lean__tc_reduce_nat.body (nvWhnfRt, nvWhnfTc, nvWhnfRes, ())
      ((nvWhnfMemBytes 5#64).At nvWhnfTc)
      (fun r m' => r = (true, true, nvWhnfRes, 0#32, ()) ∧
        nvWhnfHeap 0#64 5#64 m') X := by
  intro Γ2; dsimp [lean__tc_reduce_nat]
  have step2 : ∀ {f as bs xs k m} (r : Tup Val bs),
      nvWhnfΓ f as bs xs m (fun r' m' => r' = r ∧ m' = m) (fun _ _ _ _ => False) →
      k r m → cCall Γ2 f as bs xs k m :=
    fun r h hk => ⟨_, Or.inr h, fun _ _ ⟨hr, hm⟩ => hr ▸ hm ▸ hk⟩
  refine lean__tc_reduce_nat_wp Γ2 Γ2 (envSub_refl_whnf _) _ _ _ X ?_
  dsimp only [leanTcReduceNatSpec]
  have hm := nv_whnf_mem_heap 5#64
  have hpad : (cell (t := i32) (nvWhnfTc + 76#64) 0#32 ⋆
      bytes (nvWhnfTc + 80#64) (List.replicate 32 0)) =
      bytes (nvWhnfTc + 76#64) (List.replicate 36 0) := by
    have h4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length = 4 := Int.toBytes_length 4 _
    have hsp : Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 32 0).At
        (nvWhnfTc + 76#64)) = (cell (t := i32) (nvWhnfTc + 76#64) 0#32 ⋆
        bytes (nvWhnfTc + 80#64) (List.replicate 32 0)) := by
      refine whnf_eq_sep_append (by decide) (by unfold cell; rfl) ?_
      rw [h4, show nvWhnfTc + 76#64 + BitVec.ofNat 64 4 = nvWhnfTc + 80#64 by decide]; rfl
    have heq : Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 32 0 =
        List.replicate 36 0 := by decide
    rw [heq] at hsp; exact hsp.symm
  have hmSplit : (cell64 nvWhnfTc nvWhnfSt ⋆ cell64 nvWhnfSt nvWhnfRt ⋆
      cell64 (nvWhnfSt + 8#64) nvWhnfPool ⋆ cell64 (nvWhnfSt + 16#64) nvWhnfEnv ⋆
      cell64 nvWhnfArgs nvWhnfArg0 ⋆ cell64 (nvWhnfArgs + 8#64) nvWhnfArg1 ⋆
      cell64 (nvWhnfTc + 48#64) 0#64 ⋆ cell64 (nvWhnfTc + 56#64) 100#64 ⋆
      cell64 (nvWhnfTc + 64#64) 5#64 ⋆ cell (t := i32) (nvWhnfTc + 72#64) 0#32 ⋆
      cell64 (nvWhnfTc + 112#64) 1024#64 ⋆ bytes (nvWhnfTc + 8#64) (List.replicate 40 0) ⋆
      cell (t := i32) (nvWhnfTc + 76#64) 0#32 ⋆
      bytes (nvWhnfTc + 80#64) (List.replicate 32 0) ⋆
      bytes (nvWhnfTc + 120#64) (List.replicate 8 0)) ((nvWhnfMemBytes 5#64).At nvWhnfTc) := by
    unfold nvWhnfHeap nvWhnfPad at hm; rw [← hpad] at hm; fperm hm
  refine step2 (2#64, ()) ⟨rfl, rfl⟩ ?_; dsimp only; rw [ite_eq_right (by decide), ite_eq_left rfl]
  refine step2 (nvWhnfApp, ()) ⟨by decide, rfl⟩ ?_; dsimp only
  refine step2 (nvWhnfCtor, ()) ⟨by decide, rfl⟩ ?_; dsimp only
  refine step2 (4#32, ()) ⟨by decide, rfl⟩ ?_; dsimp only; rw [ite_eq_right (by decide)]
  refine step2 (1#64, ()) ⟨by decide, rfl⟩ ?_; dsimp only; rw [ite_eq_right (by decide)]
  refine step2 (nvWhnfSName, ()) ⟨by decide, rfl⟩ ?_; dsimp only
  refine step2 (2#32, ()) ⟨rfl, rfl⟩ ?_; dsimp only; rw [ite_eq_right (by decide)]
  dsimp only [scopedNatDepthEnter, mRd32]
  refine ⟨0#32, _, by framecalc using hmSplit, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨0#32, _, by framecalc using hmSplit, ?_⟩
  rw [ite_eq_right (by decide)]
  intro m1 hm1
  dsimp only [leanTcReduceNatBinBody]; rw [ite_eq_left (Or.inl rfl)]
  refine cCall_intro (Or.inl ⟨rfl, rfl, rfl, ?_⟩)
  refine lean__tc_reduce_bin_nat_op_wp nvWhnfΓ nvWhnfΓ (envSub_refl_whnf _) _ _ _ _ ?_
  nvc (nvWhnfApp, ()); nvc (nvWhnfArg0, ()); nvc (true, nvWhnfArg0, 0#32, ())
  rw [ite_eq_right (by decide)]
  nvc (5#64, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfArg0, ()); nvc (true, nvWhnfArg0, 0#32, ()); rw [ite_eq_right (by decide)]
  nvc (5#64, ()); rw [ite_eq_right (by decide)]
  refine ⟨nvWhnfSt, _, by fperm hm1, nvWhnfPool, _, by fperm hm1, ?_⟩
  nvc (nvWhnfRes, ()); dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide), ite_eq_left rfl]
  nvc (nvWhnfApp, ()); nvc (nvWhnfCtor, ()); nvc (512#64, ()); nvc (1#32, ())
  rw [ite_eq_right (by decide)]
  nvc (0#32, ()); nvc (0#32, ())
  dsimp only [scopedNatDepthExit]
  refine ⟨1#32, _, by fperm hm1, fun m2 hm2 => ⟨rfl, ?_⟩⟩
  have h10 : (1#32 : BitVec 32) - 1#32 = 0#32 := by decide
  rw [h10] at hm2
  unfold nvWhnfHeap nvWhnfPad; rw [← hpad]; fperm hm2

/-- **Concrete Non-Vacuity Witness 4 (`nv_tc_reduce_pow_overflow_concrete`):** steps through
`lean__tc_reduce_pow.body` on concrete 168-byte heap `(nvWhnfMemBytes 5#64).At nvWhnfTc`
(`nat_max_size = 1024`, `k = 10`, `bsz = 512 > 1024 / 10 = 102`), triggering the real unsigned
division overflow guard and returning `(false, false, 0#64, 16#32)` (`LK_ERR_NAT_TOO_BIG`)! -/
theorem nv_tc_reduce_pow_overflow_concrete (X : XPost) :
    Func.wp nvWhnfΓ lean__tc_reduce_pow.body (nvWhnfRt, nvWhnfTc, nvWhnfApp, ())
      ((nvWhnfMemBytes 5#64).At nvWhnfTc)
      (fun r m' => r = (false, false, 0#64, 16#32, ()) ∧
        m' = (nvWhnfMemBytes 5#64).At nvWhnfTc) X := by
  dsimp [lean__tc_reduce_pow]
  refine lean__tc_reduce_pow_wp nvWhnfΓ nvWhnfΓ (envSub_refl_whnf _) _ _ _ X ?_
  dsimp only [leanTcReducePowSpec]
  have hm := nv_whnf_mem_heap 5#64
  nvc (nvWhnfCtor, ()); nvc (1#64, ()); nvc (true, nvWhnfArg0, 0#32, ())
  rw [ite_eq_right (by decide)]
  nvc (5#64, ()); rw [ite_eq_right (by decide)]
  nvc (nvWhnfArg0, ()); nvc (true, nvWhnfArg0, 0#32, ()); rw [ite_eq_right (by decide)]
  nvc (5#64, ()); rw [ite_eq_right (by decide)]
  nvc (10#64, ()); rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  nvc (512#64, ())
  refine ⟨1024#64, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  dsimp only; rw [ite_eq_left (by decide)]
  nvc ()
  refine ⟨0#32, _, by unfold nvWhnfHeap at hm; fperm hm, ?_⟩
  dsimp only; rw [ite_eq_right (by decide)]
  nvc (0#32, ()); nvc (0#32, ()); exact ⟨rfl, rfl⟩

end

/-! ## 8. `#assert_std3` Soundness Hygiene Bundle -/

private theorem lkTcWhnfWp_std3_bundle : True := by
  let _ := @lean__tc_reduce_proj_core_wp; let _ := @lk_tc_reduce_proj_core_wp
  let _ := @lean__tc_whnf_core_cached_wp; let _ := @lk_tc_whnf_core_cached_wp
  let _ := @lean__tc_reduce_bin_nat_op_wp; let _ := @lean__tc_reduce_pow_wp
  let _ := @lean__tc_reduce_shiftLeft_wp; let _ := @lean__tc_reduce_bin_nat_pred_wp
  let _ := @lean__tc_reduce_nat_wp; let _ := @lk_tc_reduce_nat_wp
  let _ := @lkTcWhnfRem_step_wp; let _ := @lkTcWhnfAll_step_wp
  let _ := @nv_whnf_mem_heap; let _ := @nv_tc_whnf_core_cached_beta_concrete
  let _ := @nv_tc_reduce_proj_core_concrete; let _ := @nv_tc_reduce_nat_add_concrete
  let _ := @nv_tc_reduce_pow_overflow_concrete
  trivial

#assert_std3 lkTcWhnfWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
