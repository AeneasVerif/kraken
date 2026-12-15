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
# `DefEq.lean` Cyclic `c0++1` FrameCalc WP Proofs — Part 1 (`10` fns)

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`) FrameCalc V2.10 `Func.wp Γ` verification for the first `10` remaining
`TypeChecker/DefEq.lean` functions (`5` `c0++1` `namespace lean` implementations + `5` pinned
`extern "C"` C-ABI wrappers), plus shared `DefEq` CPS combinators and pure-Lean PHOAS stepping
lemmas reused by `EngineWpDefEq2.lean`:
1. `lean__tc_is_def_eq_app` + `lk_tc_is_def_eq_app`
2. `lean__tc_try_eta_expansion_core` + `lk_tc_try_eta_expansion_core`
3. `lean__tc_is_def_eq_binding` + `lk_tc_is_def_eq_binding`
4. `lean__tc_eta_expand_iota_reduce_recursor` + `lk_tc_eta_expand_iota_reduce_recursor`
5. `lean__tc_try_eta_struct_core` + `lk_tc_try_eta_struct_core`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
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
    throwError "TypeChecker.EngineWpDefEq leaked forbidden imports: {bad.toList}"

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

local macro "cstepD" hsub:ident hs:ident a:ident b:ident st:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$a, $b, $st, $err, ⟨⟩⟩ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

public section

/-! ## 1. Shared `DefEq` CPS Combinators & Pure-Lean PHOAS Stepping Lemmas -/

abbrev t6 : List Ty := [i64, i64, i64, i64, i64, i64]
abbrev tDeltaRes : List Ty := [i64, i64, i32, i32]

/-- Repeated `lk_dec(rt, 1#64)` calls emitted by moved-from `.sroa` handles (`ExprPair`/`expr`). -/
@[expose] def cDec1N (Γc : Env) (rt : BitVec 64) : Nat → (Mem 64 → Prop) → Mem 64 → Prop
  | 0, k, m => k m
  | n + 1, k, m => cDec Γc rt 1#64 (cDec1N Γc rt n k) m

/-- `ScopedLctxCtx save_lctx(&tc->lctx)` entry: reads `(head, num_indices)` and `lk_inc(head)`. -/
@[expose] def mScopedLctxEnter (Γc : Env) (tc : BitVec 64)
    (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (sh sn : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧ cInc Γc sh (k sh sn) m

/-- `ScopedLctxCtx::~ScopedLctxCtx()`: restores `(sh, sn)` and calls `lk_dec(rt, cur)`. -/
@[expose] def mScopedLctxExit (Γc : Env) (rt tc sh sn : BitVec 64)
    (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (cur oldN : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R) m ∧
    ∀ m', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m' → cDec Γc rt cur k m'

/-- `ScopedObjVec::push_expr(std::move(e))`: reserves if `sz = cap`, writes `data[sz] = o`, and
decrements the moved-from handle `1#64`. -/
@[expose] def mObjVecPushExpr (Γc : Env) (rt data sz cap o : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  let doStore (d s c : BitVec 64) (m1 : Mem 64) : Prop :=
    mWr64 (d + s * 8#64) o (cDec Γc rt 1#64 (k d (s + 1#64) c 1#32)) m1
  let doFail (d s c : BitVec 64) (m1 : Mem 64) : Prop :=
    cDec Γc rt o (cDec Γc rt 1#64 (k d s c 0#32)) m1
  if sz = cap then
    let want := sz + 1#64
    if cap.ult want = false then doStore data sz cap m
    else
      cCall1 Γc "lk_tc_vec_next_cap" t2 i64 (cap, want, ()) (fun ncap m1 =>
        if ncap = 0#64 then doFail data sz cap m1
        else cCall1 Γc "lk_tc_u64_vec_alloc" t3 i64 (rt, data, ncap, ()) (fun raw m2 =>
          if raw = 0#64 then doFail data sz cap m2
          else doStore raw sz ncap m2) m1) m
  else doStore data sz cap m

/-- `lean::tc_find_cinfo(tc, nm)`. -/
@[expose] def mTcFindCinfo (Γc : Env) (tc nm : BitVec 64)
    (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 (st + 16#64) (fun env m0 =>
    if env = 0#64 then k 0#64 m0
    else mRd64 st (fun rt2 => mRd64 (st + 8#64) (fun pool2 =>
      cCall1 Γc "lk_env_find_rt" t4 i64 (rt2, pool2, env, nm, ()) k)) m0)) m

/-- `lean::tc_get_cinfo(tc, nm)`. -/
@[expose] def mTcGetCinfo (Γc : Env) (tc nm : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mTcFindCinfo Γc tc nm (fun ci m1 =>
    if ci = 0#64 then mTcFail Γc tc 1#32 0#64 0#64 nm onErr m1
    else onOk ci m1) m

/-- `lean::tc_has_eta(tc, nm)`. -/
@[expose] def mTcHasEta (Γc : Env) (tc nm : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mTcGetCinfo Γc tc nm onErr (fun ci =>
    cCall1 Γc "lk_cinfo_is_induct" t1 i32 (ci, ()) (fun isI m1 =>
      if isI ≠ 0#32 then
        cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun iv =>
        cCall1 Γc "lk_induct_val_has_eta" t1 i32 (iv, ()) (fun he =>
          onOk (decide (he ≠ 0#32)))) m1
      else onOk false m1)) m

/-- `lean::tc_expr_eqv_call(tc, a, b)`. -/
@[expose] def mTcExprEqv (Γc : Env) (rt tc a b : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if a = b then onOk true m
  else mTcStPool tc (fun _ pool =>
    cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, a, b, ()) (fun eqv m1 =>
      if eqv = 2#32 then mTcFailOom Γc tc onErr m1
      else onOk (decide (eqv ≠ 0#32)) m1)) m

/-- `lean::tc_pset_contains_call(tc, ps, a, b)`. -/
@[expose] def mTcPsetContains (Γc : Env) (rt tc ps a b : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mTcStPool tc (fun _ pool =>
    cCall1 Γc "lk_expr_pset_contains" t5 i32 (rt, pool, ps, a, b, ()) (fun r m1 =>
      if r = 2#32 then mTcFailOom Γc tc onErr m1
      else onOk (decide (r ≠ 0#32)) m1)) m

/-- `lean::tc_pset_insert_call(tc, ps, a, b)`. -/
@[expose] def mTcPsetInsert (Γc : Env) (rt tc ps a b : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mTcStPool tc (fun _ pool =>
    cCall1 Γc "lk_expr_pset_insert" t5 i32 (rt, pool, ps, a, b, ()) (fun r m1 =>
      if r = 2#32 then mTcFailOom Γc tc onErr m1
      else onOk m1)) m

/-- `lean::tc_level_list_equiv_call(tc, ls1, ls2)`. -/
@[expose] def mTcLevelListEquiv (Γc : Env) (tc ls1 ls2 : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_level_list_equiv" t3 i32 (tc, ls1, ls2, ()) (fun r m1 =>
    if r = 2#32 then mTcErrCode Γc tc 15#32 onErr m1
    else onOk (decide (r = 1#32)) m1) m

/-- `lean::tc_lctx_mk_lambda_call(tc, num, fvars, body)`. -/
@[expose] def mTcLctxMkLambda (Γc : Env) (rt tc num fvars body : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] i64
    (rt, tc + 8#64, num, fvars, body, 0#32, ()) (fun lam m1 =>
    if lam = 0#64 then
      cCall1 Γc "lk_lctx_validate_fvars" t3 i32 (tc + 8#64, num, fvars, ()) (fun ok m2 =>
        if ok = 0#32 then mTcFail Γc tc 13#32 body 0#64 0#64 onErr m2
        else mTcFailOom Γc tc onErr m2) m1
    else onOk lam m1) m

/-- `lean::tc_unfold_whnf_core(tc, e)`. -/
@[expose] def mTcUnfoldWhnfCore (Γc : Env) (rt tc e : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_unfold_definition" t2 i64 (tc, e, ()) (fun rawU =>
    mAdoptTcRes Γc rt tc rawU onErr (fun unf =>
      cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, unf, 0#32, 1#32, ()) (fun rawW =>
        mAdoptTcRes Γc rt tc rawW (fun ec => cDec Γc rt unf (onErr ec))
          (fun w => cDec Γc rt unf (onOk w))))) m

/-- Thin `extern "C"` wrapper for `DeltaRes`-returning `lazy_delta_reduction{,_step}` taking
`u64 *pair` (`errRet = 4#32` for `_step`, `3#32` for `lazy_delta_reduction`). -/
@[expose] def cWrapDeltaRes (Γc : Env) (fn : Sym) (errRet : BitVec 32) (tc pair : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) (_ : XPost) : Prop :=
  mTcRt tc (fun rt m0 =>
    ∃ (a0 b0 : BitVec 64) (Rp : Mem 64 → Prop),
      (cell64 pair a0 ⋆ cell64 (pair + 8#64) b0 ⋆ Rp) m0 ∧
      ∀ m1, (cell64 pair 1#64 ⋆ cell64 (pair + 8#64) 1#64 ⋆ Rp) m1 →
        cCall Γc fn t4 tDeltaRes (rt, tc, a0, b0, ()) (fun (a1, b1, st, err, ()) m2 =>
          cDec1N Γc rt 4 (fun m3 =>
            ∃ (x0 y0 : BitVec 64) (Rp2 : Mem 64 → Prop),
              (cell64 pair x0 ⋆ cell64 (pair + 8#64) y0 ⋆ Rp2) m3 ∧
              ∀ m4, (cell64 pair a1 ⋆ cell64 (pair + 8#64) b1 ⋆ Rp2) m4 →
                if err ≠ 0#32 then
                  mTcEnsureErr Γc tc err (cDec1N Γc rt 6 (fun m' => Q (errRet, ()) m')) m4
                else cDec1N Γc rt 6 (fun m' => Q (st, ()) m') m4) m2) m1) m

/-- Pure-Lean stepping theorem for `lean::tc_fail` (arbitrary `Arg Val i64` payload operands). -/
theorem wp_tcFail_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs} {X : XPost}
    {tc : BitVec 64} {ae1 ae2 anm : Arg Val i64} {code : BitVec 32} {m : Mem 64} {h0 : InlineHint}
    {k : BitVec 32 → Mem 64 → Prop} {body : Tup Val [i32] → Expr Val Cont rs}
    (h : mTcFail Γc tc code ae1.val ae2.val anm.val k m)
    (hbody : ∀ ec m', k ec m' → wp Γ Q X (body (ec, ())) m') :
    wp Γ Q X
      (.call "lk_tc_set_err" (hint := h0) (as := [i64, i32, i64, i64, i64]) (bs := [])
        (.var tc, .imm code, ae1, ae2, anm, ()) fun () =>
        .group (sig := [[i32]]) (fun _ => .cons body .nil) fun (J, ()) =>
          .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
          .load i32 (.var a1) fun v1 =>
          .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
          .jnz (.var c1)
            (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
             .load i32 (.var a2) fun v2 => .jump J (.var v2, ()))
            (.jump J (.imm code, ()))) m := by
  dsimp only [mTcFail] at h; cstep0 hsub h
  refine wp_join_group (fun (ec, ()) m' => k ec m') (fun _ ⟨ec, ⟨⟩⟩ m' hk => hbody ec m' hk) ?_
  intro J hJ; rcases h with ⟨err, R, hm, h⟩; by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at h; sym => fsteps
  · rw [ite_eq_right he] at h; cnot he; sym => fsteps

/-- Pure-Lean stepping theorem for `adopt_tc_expr(tc, raw)` group. -/
theorem wp_adoptExpr_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs} {X : XPost}
    {tc raw : BitVec 64} {m : Mem 64} {h0 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {body : Tup Val tExpE → Expr Val Cont rs}
    (h : mAdoptExpr Γc tc raw onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, 0#64, ec, ())) m')
    (hOk : ∀ m', onOk raw m' → wp Γ Q X (body (true, raw, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons body .nil) fun (J, ()) =>
        .let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun (c0, ()) =>
        .jnz (.var c0)
          (.call "lk_tc_set_err" (hint := h0) (as := [i64, i32, i64, i64, i64]) (bs := [])
            (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
            .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
              .jump J (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
              .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
              .load i32 (.var a1) fun v1 =>
              .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
              .jnz (.var c1)
                (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                 .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                (.jump J2 (.imm 15#32, ())))
          (.jump J (.imm true, .var raw, .imm 0#32, ()))) m := by
  refine wp_join_group (fun (ok, v, ec, ()) m' =>
    if ok then v = raw ∧ ec = 0#32 ∧ onOk raw m' else v = 0#64 ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, v, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, rfl, hp⟩; exact hOk m' hp
  · intro J hJ; dsimp only [mAdoptExpr] at h; by_cases hr : raw = 0#64
    · rw [ite_eq_left hr] at h; subst hr; sym => fsteps; ftactic =>
        exact wp_tcFail_grp hsub h fun ec m' he => hJ (false, 0#64, ec, ()) m' ⟨rfl, he⟩
    · rw [ite_eq_right hr] at h; sym => fsteps; ftactic => exact ⟨rfl, rfl, h⟩

/-- Pure-Lean stepping theorem for `adopt_tc_res(tc, raw)` group. -/
theorem wp_adoptTcRes_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc raw : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {body : Tup Val tExpE → Expr Val Cont rs}
    (h : mAdoptTcRes Γc rt tc raw onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, 0#64, ec, ())) m')
    (hOk : ∀ m', onOk raw m' → wp Γ Q X (body (true, raw, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons body .nil) fun (J, ()) =>
        .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
        .load i32 (.var a0) fun e0 =>
        .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
        .jnz (.var c0)
          (.group (sig := [[]]) (fun _ => .cons (fun () =>
            .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
            .load i32 (.var a1) fun e1 =>
            .jump J (.imm false, .imm 0#64, .var e1, ())) .nil) fun (J1, ()) =>
            .let_ ⟨.cmp .ne i64, (.var raw, .imm 0#64, ())⟩ fun (cr, ()) =>
            .jnz (.var cr)
              (.call "lk_dec" (hint := h0) (as := t2) (bs := [i32]) (.var rt, .var raw, ())
                fun _ => .jump J1 ())
              (.jump J1 ()))
          (.let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun (cr0, ()) =>
            .jnz (.var cr0)
              (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
                (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                  .jump J (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                  .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                  .load i32 (.var a2) fun v2 =>
                  .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
                  .jnz (.var c2)
                    (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                     .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                    (.jump J2 (.imm 15#32, ())))
              (.jump J (.imm true, .var raw, .imm 0#32, ())))) m := by
  refine wp_join_group (fun (ok, v, ec, ()) m' =>
    if ok then v = raw ∧ ec = 0#32 ∧ onOk raw m' else v = 0#64 ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, v, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, rfl, hp⟩; exact hOk m' hp
  · intro J hJ; dsimp only [mAdoptTcRes] at h
    rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h; by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at h; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
          sym => fsteps; ftactic => exact ⟨rfl, h⟩
      · rw [ite_eq_right hr] at h; cnot hr; sym => fsteps; ftactic => exact ⟨rfl, h⟩
    · rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : raw = 0#64
      · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
          clear hme1
          exact wp_tcFail_grp hsub h fun ec m' he => hJ (false, 0#64, ec, ()) m' ⟨rfl, he⟩
      · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact ⟨rfl, rfl, h⟩

/-- Pure-Lean stepping theorem for `adopt_tc_opt_res(tc, raw)` group. -/
theorem wp_adoptTcOptRes_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc raw : BitVec 64} {m : Mem 64} {h0 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onNone : Mem 64 → Prop}
    {onSome : BitVec 64 → Mem 64 → Prop} {body : Tup Val tExpOE → Expr Val Cont rs}
    (h : mAdoptTcOptRes Γc rt tc raw onErr onNone onSome m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, false, 0#64, ec, ())) m')
    (hNone : ∀ m', onNone m' → wp Γ Q X (body (true, false, 0#64, 0#32, ())) m')
    (hSome : ∀ m', onSome raw m' → wp Γ Q X (body (true, true, raw, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpOE]) (fun _ => .cons body .nil) fun (J, ()) =>
        .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
        .load i32 (.var a0) fun e0 =>
        .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
        .jnz (.var c0)
          (.group (sig := [[]]) (fun _ => .cons (fun () =>
            .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
            .load i32 (.var a1) fun e1 =>
            .jump J (.imm false, .imm false, .imm 0#64, .var e1, ())) .nil) fun (J1, ()) =>
            .let_ ⟨.cmp .ne i64, (.var raw, .imm 0#64, ())⟩ fun (cr, ()) =>
            .jnz (.var cr)
              (.call "lk_dec" (hint := h0) (as := t2) (bs := [i32]) (.var rt, .var raw, ())
                fun _ => .jump J1 ())
              (.jump J1 ()))
          (.let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun (cr0, ()) =>
            .jnz (.var cr0)
              (.jump J (.imm true, .imm false, .imm 0#64, .imm 0#32, ()))
              (.jump J (.imm true, .imm true, .var raw, .imm 0#32, ())))) m := by
  refine wp_join_group (fun (ok, hv, v, ec, ()) m' =>
    if ok then
      if hv then v = raw ∧ ec = 0#32 ∧ onSome raw m'
      else v = 0#64 ∧ ec = 0#32 ∧ onNone m'
    else hv = false ∧ v = 0#64 ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, hv, v, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; cases hv
      · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, rfl, hp⟩
        exact hNone m' hp
      · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, rfl, hp⟩; exact hSome m' hp
  · intro J hJ; dsimp only [mAdoptTcOptRes] at h
    rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h; by_cases hr : raw ≠ 0#64
      · rw [ite_eq_left hr] at h; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
          sym => fsteps; ftactic => exact ⟨rfl, rfl, h⟩
      · rw [ite_eq_right hr] at h; cnot hr; sym => fsteps; ftactic => exact ⟨rfl, rfl, h⟩
    · rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : raw = 0#64
      · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic => exact ⟨rfl, rfl, h⟩
      · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact ⟨rfl, rfl, h⟩

/-- Pure-Lean stepping theorem for `ScopedU64Vec::collect_app_args(e)` on fresh empty vector. -/
theorem wp_collectAppArgs_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt e : BitVec 64} {m : Mem 64} {h0 h1 h2 : InlineHint}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {body : Tup Val t4 → Expr Val Cont rs}
    (h : collectAppArgsSpec Γc rt e k m)
    (hbody : ∀ data sz cap hd m', k data sz hd m' → wp Γ Q X (body (data, sz, cap, hd, ())) m') :
    wp Γ Q X
      (.group (sig := [t4]) (fun _ => .cons body .nil) fun (J, ()) =>
        .call "lk_expr_get_app_num_args" (hint := h0) (as := t1) (bs := t1) (.var e, ())
          fun (n, ()) =>
        .let_ ⟨.cmp .eq i64, (.var n, .imm 0#64, ())⟩ fun (c0, ()) =>
        .jnz (.var c0)
          (.jump J (.imm 0#64, .imm 0#64, .imm 0#64, .var e, ()))
          (.group (sig := [t2]) (fun _ => .cons (fun (d, c, ()) =>
            .call "lk_tc_u64_vec_fill_fwd" (hint := h1) (as := t3) (bs := t1)
              (.var e, .var d, .var n, ()) fun (hd, ()) =>
            .jump J (.var d, .var n, .var c, .var hd, ())) .nil) fun (J1, ()) =>
            .let_ ⟨.cmp .ugt i64, (.var n, .imm 0#64, ())⟩ fun (c1, ()) =>
            .jnz (.var c1)
              (.call "lk_tc_u64_vec_alloc" (hint := h2) (as := t3) (bs := t1)
                (.var rt, .imm 0#64, .var n, ()) fun (raw, ()) =>
               .let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun (c2, ()) =>
               .jnz (.var c2)
                 (.jump J (.imm 0#64, .imm 0#64, .imm 0#64, .imm 0#64, ()))
                 (.jump J1 (.var raw, .var n, ())))
              (.jump J1 (.imm 0#64, .imm 0#64, ())))) m := by
  refine wp_join_group (fun (data, sz, _, hd, ()) m' => k data sz hd m')
    (fun _ ⟨data, sz, cap, hd, ⟨⟩⟩ m' hk => hbody data sz cap hd m' hk) ?_
  intro J hJ; dsimp only [collectAppArgsSpec] at h
  cstep1 hsub h n; by_cases hn : n = 0#64
  · rw [ite_eq_left hn] at h; subst hn; sym => fsteps
  · rw [ite_eq_right hn] at h
    have hgt : (0#64 : BitVec 64).ult n = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
    sym => fsteps; ftactic =>
      cstep1 hsub h raw; by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h; subst hr; sym => fsteps
      · rw [ite_eq_right hr] at h; sym => fsteps; ftactic =>
          cstep1 hsub h hd; sym => fsteps

/-- Pure-Lean stepping theorem for `ScopedObjVec::push_expr(std::move(e))`. -/
theorem wp_objVecPush_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt data sz cap o : BitVec 64} {m : Mem 64} {h0 h1 h2 h3 : InlineHint}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {body : Tup Val [i64, i64, i64, i32] → Expr Val Cont rs}
    (h : mObjVecPushExpr Γc rt data sz cap o k m)
    (hbody : ∀ d s c ok m', k d s c ok m' → wp Γ Q X (body (d, s, c, ok, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64, i32]]) (fun _ => .cons body .nil) fun (J, ()) =>
        .group (sig := [[i64, i64, i64, i32]]) (fun _ => .cons (fun (d, s, c, ok, ()) =>
          .call "lk_dec" (hint := h0) (as := t2) (bs := [i32]) (.var rt, .imm 1#64, ()) fun _ =>
          .jump J (.var d, .var s, .var c, .var ok, ())) .nil) fun (J1, ()) =>
        .group (sig := [t3]) (fun _ => .cons (fun (d, s, c, ()) =>
          .let_ ⟨.mul i64, (.var s, .imm 8#64, ())⟩ fun (off, ()) =>
          .let_ ⟨.add i64, (.var d, .var off, ())⟩ fun (addr, ()) =>
          .store (t := i64) (.var o) (.var addr)
          (.let_ ⟨.add i64, (.var s, .imm 1#64, ())⟩ fun (s1, ()) =>
           .jump J1 (.var d, .var s1, .var c, .imm 1#32, ()))) .nil) fun (J2, ()) =>
        .let_ ⟨.cmp .eq i64, (.var sz, .var cap, ())⟩ fun (ceq, ()) =>
        .jnz (.var ceq)
          (.let_ ⟨.add i64, (.var sz, .imm 1#64, ())⟩ fun (want, ()) =>
           .group (sig := [[i64, i64, i64, i32]]) (fun _ => .cons (fun (d, s, c, ok, ()) =>
             .let_ ⟨.cmp .eq i32, (.var ok, .imm 0#32, ())⟩ fun (cf, ()) =>
             .jnz (.var cf)
               (.call "lk_dec" (hint := h1) (as := t2) (bs := [i32]) (.var rt, .var o, ())
                 fun _ => .jump J1 (.var d, .var s, .var c, .imm 0#32, ()))
               (.jump J2 (.var d, .var s, .var c, ()))) .nil) fun (J3, ()) =>
             .let_ ⟨.cmp .ule i64, (.var want, .var cap, ())⟩ fun (cule, ()) =>
             .jnz (.var cule)
               (.jump J3 (.var data, .var sz, .var cap, .imm 1#32, ()))
               (.call "lk_tc_vec_next_cap" (hint := h2) (as := t2) (bs := t1)
                 (.var cap, .var want, ()) fun (ncap, ()) =>
                .let_ ⟨.cmp .eq i64, (.var ncap, .imm 0#64, ())⟩ fun (cn0, ()) =>
                .jnz (.var cn0)
                  (.jump J3 (.var data, .var sz, .var cap, .imm 0#32, ()))
                  (.call "lk_tc_u64_vec_alloc" (hint := h3) (as := t3) (bs := t1)
                    (.var rt, .var data, .var ncap, ()) fun (raw, ()) =>
                   .let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun (cr0, ()) =>
                   .jnz (.var cr0)
                     (.jump J3 (.var data, .var sz, .var cap, .imm 0#32, ()))
                     (.jump J3 (.var raw, .var sz, .var ncap, .imm 1#32, ())))))
          (.jump J2 (.var data, .var sz, .var cap, ()))) m := by
  refine wp_join_group (fun (d, s, c, ok, ()) m' => k d s c ok m')
    (fun _ ⟨d, s, c, ok, ⟨⟩⟩ m' hk => hbody d s c ok m' hk) ?_
  intro J hJ
  refine wp_join_group (fun (d, s, c, ok, ()) m' => cDec Γc rt 1#64 (k d s c ok) m') ?_ ?_
  · rintro _ ⟨d, s, c, ok, ⟨⟩⟩ m' hd; cdec hsub hd; exact hJ (d, s, c, ok, ()) _ hd
  intro J1 hJ1
  refine wp_join_group (fun (d, s, c, ()) m' =>
    mWr64 (d + s * 8#64) o (cDec Γc rt 1#64 (k d (s + 1#64) c 1#32)) m') ?_ ?_
  · rintro _ ⟨d, s, c, ⟨⟩⟩ m' ⟨old, R, hm, hk⟩
    sym => fsteps; ftactic => apply hk; framecalc
  intro J2 hJ2; dsimp only [mObjVecPushExpr] at h
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at h; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (d, s, c, ok, ()) m' =>
        if ok = 0#32 then cDec Γc rt o (cDec Γc rt 1#64 (k d s c 0#32)) m'
        else mWr64 (d + s * 8#64) o (cDec Γc rt 1#64 (k d (s + 1#64) c 1#32)) m') ?_ ?_
      · rintro _ ⟨d, s, c, ok, ⟨⟩⟩ m' h3; dsimp only at h3; by_cases hok : ok = 0#32
        · rw [ite_eq_left hok] at h3; subst hok; sym => fsteps; ftactic =>
            cdec hsub h3; exact hJ1 (d, s, c, 0#32, ()) _ h3
        · rw [ite_eq_right hok] at h3; sym => fsteps; ftactic => exact h3
      intro J3 hJ3; cases hult : cap.ult (sz + 1#64)
      · simp only [hult, ↓reduceIte] at h
        have hle : (sz + 1#64).ule cap = true := by
          simp only [BitVec.ule, BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq] at hult ⊢
          omega
        sym => fsteps; ftactic => exact h
      · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
        have hle : (sz + 1#64).ule cap = false := by
          simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at hult ⊢
          omega
        sym => fsteps; ftactic =>
          cstep1 hsub h ncap; by_cases hn0 : ncap = 0#64
          · rw [ite_eq_left hn0] at h; subst hn0; sym => fsteps; ftactic => exact h
          · rw [ite_eq_right hn0] at h; sym => fsteps; ftactic =>
              cstep1 hsub h raw; by_cases hr0 : raw = 0#64
              · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic => exact h
              · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact h
  · rw [ite_eq_right hsc] at h; sym => fsteps; ftactic => exact h

/-- Pure-Lean stepping theorem for `lean::tc_find_cinfo(tc, nm)`. -/
theorem wp_tcFindCinfo_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {tc nm : BitVec 64} {m : Mem 64} {h0 : InlineHint}
    {k : BitVec 64 → Mem 64 → Prop} {body : Tup Val t1 → Expr Val Cont rs}
    (h : mTcFindCinfo Γc tc nm k m)
    (hbody : ∀ ci m', k ci m' → wp Γ Q X (body (ci, ())) m') :
    wp Γ Q X
      (.group (sig := [t1]) (fun _ => .cons body .nil) fun (J, ()) =>
        .load i64 (.var tc) fun st =>
        .let_ ⟨.add i64, (.var st, .imm 16#64, ())⟩ fun (a1, ()) =>
        .load i64 (.var a1) fun env =>
        .let_ ⟨.cmp .eq i64, (.var env, .imm 0#64, ())⟩ fun (c0, ()) =>
        .jnz (.var c0)
          (.jump J (.imm 0#64, ()))
          (.load i64 (.var tc) fun st2 =>
           .load i64 (.var st2) fun rt2 =>
           .load i64 (.var tc) fun st3 =>
           .let_ ⟨.add i64, (.var st3, .imm 8#64, ())⟩ fun (a3, ()) =>
           .load i64 (.var a3) fun pool2 =>
           .call "lk_env_find_rt" (hint := h0) (as := t4) (bs := t1)
             (.var rt2, .var pool2, .var env, .var nm, ()) fun (ci, ()) =>
           .jump J (.var ci, ()))) m := by
  refine wp_join_group (fun (ci, ()) m' => k ci m') (fun _ ⟨ci, ⟨⟩⟩ m' hk => hbody ci m' hk) ?_
  intro J hJ; dsimp only [mTcFindCinfo] at h
  rcases h with ⟨st, R1, hm1, env, R2, hm2, h⟩; by_cases he : env = 0#64
  · rw [ite_eq_left he] at h; subst he; sym => fsteps
  · rw [ite_eq_right he] at h; rcases h with ⟨rt2, R3, hm3, pool2, R4, hm4, h⟩
    sym => fsteps; ftactic =>
      clear hm1 hm2 hm3 hm4; cstep1 hsub h ci; sym => fsteps

/-- Pure-Lean stepping theorem for `lean::tc_get_cinfo(tc, nm)`. -/
theorem wp_tcGetCinfo_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {tc nm : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {body : Tup Val tExpE → Expr Val Cont rs}
    (h : mTcGetCinfo Γc tc nm onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, 0#64, ec, ())) m')
    (hOk : ∀ ci m', onOk ci m' → wp Γ Q X (body (true, ci, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons body .nil) fun (J, ()) =>
        .group (sig := [t1]) (fun _ => .cons (fun (ci, ()) =>
          .let_ ⟨.cmp .eq i64, (.var ci, .imm 0#64, ())⟩ fun (c0, ()) =>
          .jnz (.var c0)
            (.call "lk_tc_set_err" (hint := h0) (as := [i64, i32, i64, i64, i64]) (bs := [])
              (.var tc, .imm 1#32, .imm 0#64, .imm 0#64, .var nm, ()) fun () =>
              .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                .jump J (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                .load i32 (.var a1) fun v1 =>
                .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
                .jnz (.var c1)
                  (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                   .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                  (.jump J2 (.imm 1#32, ())))
            (.jump J (.imm true, .var ci, .imm 0#32, ()))) .nil) fun (Jf, ()) =>
          .load i64 (.var tc) fun st =>
          .let_ ⟨.add i64, (.var st, .imm 16#64, ())⟩ fun (a1, ()) =>
          .load i64 (.var a1) fun env =>
          .let_ ⟨.cmp .eq i64, (.var env, .imm 0#64, ())⟩ fun (c0, ()) =>
          .jnz (.var c0)
            (.jump Jf (.imm 0#64, ()))
            (.load i64 (.var tc) fun st2 =>
             .load i64 (.var st2) fun rt2 =>
             .load i64 (.var tc) fun st3 =>
             .let_ ⟨.add i64, (.var st3, .imm 8#64, ())⟩ fun (a3, ()) =>
             .load i64 (.var a3) fun pool2 =>
             .call "lk_env_find_rt" (hint := h1) (as := t4) (bs := t1)
               (.var rt2, .var pool2, .var env, .var nm, ()) fun (ci, ()) =>
             .jump Jf (.var ci, ()))) m := by
  refine wp_join_group (fun (ok, ci, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk ci m' else ci = 0#64 ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, ci, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk ci m' hp
  · intro J hJ; dsimp only [mTcGetCinfo] at h
    refine wp_tcFindCinfo_grp hsub h fun ci m1 h1 => ?_
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h1; subst hci; sym => fsteps; ftactic =>
        exact wp_tcFail_grp hsub h1 fun ec m2 he => hJ (false, 0#64, ec, ()) m2 ⟨rfl, he⟩
    · rw [ite_eq_right hci] at h1; sym => fsteps; ftactic => exact ⟨rfl, h1⟩

/-- Pure-Lean stepping theorem for `lean::tc_has_eta(tc, nm)`. -/
theorem wp_tcHasEta_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {tc nm : BitVec 64} {m : Mem 64} {h0 h1 h2 h3 h4 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    {body : Tup Val tExpB → Expr Val Cont rs}
    (h : mTcHasEta Γc tc nm onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, false, ec, ())) m')
    (hOk : ∀ b m', onOk b m' → wp Γ Q X (body (true, b, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpB]) (fun _ => .cons body .nil) fun (J, ()) =>
        .group (sig := [tExpE]) (fun _ => .cons (fun (ok, ci, ec, ()) =>
          .jnz (.var ok)
            (.call "lk_cinfo_is_induct" (hint := h0) (as := t1) (bs := [i32]) (.var ci, ())
              fun (isI, ()) =>
             .let_ ⟨.cmp .ne i32, (.var isI, .imm 0#32, ())⟩ fun (ci1, ()) =>
             .jnz (.var ci1)
               (.call "lk_cinfo_val" (hint := h1) (as := t1) (bs := t1) (.var ci, ())
                  fun (iv, ()) =>
                .call "lk_induct_val_has_eta" (hint := h2) (as := t1) (bs := [i32]) (.var iv, ())
                  fun (he, ()) =>
                .let_ ⟨.cmp .ne i32, (.var he, .imm 0#32, ())⟩ fun (cb, ()) =>
                .jump J (.imm true, .var cb, .imm 0#32, ()))
               (.jump J (.imm true, .imm false, .imm 0#32, ())))
            (.jump J (.imm false, .imm false, .var ec, ()))) .nil) fun (Jg, ()) =>
          .group (sig := [t1]) (fun _ => .cons (fun (ci, ()) =>
            .let_ ⟨.cmp .eq i64, (.var ci, .imm 0#64, ())⟩ fun (c0, ()) =>
            .jnz (.var c0)
              (.call "lk_tc_set_err" (hint := h3) (as := [i64, i32, i64, i64, i64]) (bs := [])
                (.var tc, .imm 1#32, .imm 0#64, .imm 0#64, .var nm, ()) fun () =>
                .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                  .jump Jg (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                  .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                  .load i32 (.var a1) fun v1 =>
                  .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
                  .jnz (.var c1)
                    (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                     .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                    (.jump J2 (.imm 1#32, ())))
              (.jump Jg (.imm true, .var ci, .imm 0#32, ()))) .nil) fun (Jf, ()) =>
            .load i64 (.var tc) fun st =>
            .let_ ⟨.add i64, (.var st, .imm 16#64, ())⟩ fun (a1, ()) =>
            .load i64 (.var a1) fun env =>
            .let_ ⟨.cmp .eq i64, (.var env, .imm 0#64, ())⟩ fun (c0, ()) =>
            .jnz (.var c0)
              (.jump Jf (.imm 0#64, ()))
              (.load i64 (.var tc) fun st2 =>
               .load i64 (.var st2) fun rt2 =>
               .load i64 (.var tc) fun st3 =>
               .let_ ⟨.add i64, (.var st3, .imm 8#64, ())⟩ fun (a3, ()) =>
               .load i64 (.var a3) fun pool2 =>
               .call "lk_env_find_rt" (hint := h4) (as := t4) (bs := t1)
                 (.var rt2, .var pool2, .var env, .var nm, ()) fun (ci, ()) =>
               .jump Jf (.var ci, ()))) m := by
  refine wp_join_group (fun (ok, b, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk b m' else b = false ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, b, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk b m' hp
  · intro J hJ; dsimp only [mTcHasEta] at h
    refine wp_tcGetCinfo_grp hsub h
      (fun ec m1 he => by sym => fsteps; ftactic => exact ⟨rfl, he⟩)
      (fun ci m1 hci => by
        sym => fsteps; ftactic =>
          cstep1 hsub hci isI; by_cases hi : isI ≠ 0#32
          · rw [ite_eq_left hi] at hci; sym => fsteps; ftactic =>
              cstep1 hsub hci iv; cstep1 hsub hci he; sym => fsteps; ftactic =>
                exact ⟨rfl, hci⟩
          · rw [ite_eq_right hi] at hci; cnot hi; sym => fsteps; ftactic =>
              exact ⟨rfl, hci⟩)

/-- Pure-Lean stepping theorem for `lean::tc_expr_eqv_call(tc, a, b)`. -/
theorem wp_tcExprEqv_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc a b : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    {body : Tup Val tExpB → Expr Val Cont rs}
    (h : mTcExprEqv Γc rt tc a b onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, false, ec, ())) m')
    (hOk : ∀ eq m', onOk eq m' → wp Γ Q X (body (true, eq, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpB]) (fun _ => .cons body .nil) fun (J, ()) =>
        .let_ ⟨.cmp .eq i64, (.var a, .var b, ())⟩ fun (ceq, ()) =>
        .jnz (.var ceq)
          (.jump J (.imm true, .imm true, .imm 0#32, ()))
          (.load i64 (.var tc) fun st =>
           .let_ ⟨.add i64, (.var st, .imm 8#64, ())⟩ fun (ap, ()) =>
           .load i64 (.var ap) fun pool =>
           .call "lk_expr_eqv" (hint := h0) (as := t4) (bs := [i32])
             (.var rt, .var pool, .var a, .var b, ()) fun (eqv, ()) =>
           .let_ ⟨.cmp .eq i32, (.var eqv, .imm 2#32, ())⟩ fun (c2, ()) =>
           .jnz (.var c2)
             (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
               (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
               .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                 .jump J (.imm false, .imm false, .var ec, ())) .nil) fun (J2, ()) =>
                 .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                 .load i32 (.var a1) fun v1 =>
                 .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
                 .jnz (.var c1)
                   (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                    .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                   (.jump J2 (.imm 15#32, ())))
             (.let_ ⟨.cmp .ne i32, (.var eqv, .imm 0#32, ())⟩ fun (cne, ()) =>
              .jump J (.imm true, .var cne, .imm 0#32, ())))) m := by
  refine wp_join_group (fun (ok, eq, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk eq m' else eq = false ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, eq, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk eq m' hp
  · intro J hJ; dsimp only [mTcExprEqv] at h; by_cases hab : a = b
    · rw [ite_eq_left hab] at h; subst hab; sym => fsteps; ftactic => exact ⟨rfl, h⟩
    · rw [ite_eq_right hab] at h; rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩
      sym => fsteps; ftactic =>
        clear hm1 hm2; cstep1 hsub h eqv; by_cases he2 : eqv = 2#32
        · rw [ite_eq_left he2] at h; subst he2; sym => fsteps; ftactic =>
            exact wp_tcFail_grp hsub h fun ec m' he => hJ (false, false, ec, ()) m' ⟨rfl, he⟩
        · rw [ite_eq_right he2] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩

/-- Pure-Lean stepping theorem for `ScopedLctxCtx::~ScopedLctxCtx()` cleanup tail. -/
theorem wp_scopedLctxExit {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc sh sn : BitVec 64} {m : Mem 64} {h0 : InlineHint}
    {k : Mem 64 → Prop} {cont : Tup Val [i32] → Expr Val Cont rs}
    (h : mScopedLctxExit Γc rt tc sh sn k m)
    (hcont : ∀ r m', k m' → wp Γ Q X (cont r) m') :
    wp Γ Q X
      (.load i64 (.var (tc + 8#64)) fun cur =>
       .store (t := i64) (.var sh) (.var (tc + 8#64))
       (.let_ ⟨.add i64, (.var (tc + 8#64), .imm 8#64, ())⟩ fun (a1, ()) =>
        .store (t := i64) (.var sn) (.var a1)
        (.call "lk_dec" (hint := h0) (as := t2) (bs := [i32]) (.var rt, .var cur, ())
          cont))) m := by
  rcases h with ⟨cur, oldN, R, hm, h⟩
  sym => fsteps; ftactic =>
    refine wp_cCall hsub (h _ ?_) fun r m' hk => hcont r m' hk
    have hadd : tc + 8#64 + 8#64 = tc + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd] at *
    framecalc

/-! ## 2. `DefEq.lean` Part 1 Specs & FrameCalc WP Proofs (`10` fns) -/

/-- Element-wise app-argument comparison loop of `lean__tc_is_def_eq_app`. -/
@[expose] def leanTcDefEqAppLoop (Γc : Env) (rt tc tData tSz sData : BitVec 64)
    (freeRet : Tup Val tExpB → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, i, m =>
    if i.ult tSz = true then
      mRd64 (tData + i * 8#64) (fun ta =>
      mRd64 (sData + i * 8#64) (fun sa =>
      cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, ta, sa, ()) (fun (ok, eq, err, ()) m1 =>
        if ok = false then freeRet (false, false, err, ()) m1
        else if eq = false then freeRet (true, false, 0#32, ()) m1
        else leanTcDefEqAppLoop Γc rt tc tData tSz sData freeRet n (i + 1#64) m1))) m
    else freeRet (true, true, 0#32, ()) m

@[expose] def leanTcIsDefEqAppSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cTag Γc t (fun tt m1 =>
      if tt ≠ 5#32 then Q (true, false, 0#32, ()) m1
      else cTag Γc s (fun ts m2 =>
        if ts ≠ 5#32 then Q (true, false, 0#32, ()) m2
        else collectAppArgsSpec Γc rt t (fun tData tSz tFn m3 =>
          let freeBoth (sData : BitVec 64) (res : Tup Val tExpB) (m' : Mem 64) : Prop :=
            cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
              (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m'
          if tFn = 0#64 then
            mTcFailOom Γc tc (fun ec => freeBoth 0#64 (false, false, ec, ())) m3
          else collectAppArgsSpec Γc rt s (fun sData sSz sFn m4 =>
            if sFn = 0#64 then
              mTcFailOom Γc tc (fun ec => freeBoth sData (false, false, ec, ())) m4
            else cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, tFn, sFn, ())
              (fun (okF, feq, errF, ()) m5 =>
                if okF = false then freeBoth sData (false, false, errF, ()) m5
                else if feq = false then freeBoth sData (true, false, 0#32, ()) m5
                else if tSz ≠ sSz then freeBoth sData (true, false, 0#32, ()) m5
                else ∃ n : Nat,
                  leanTcDefEqAppLoop Γc rt tc tData tSz sData (freeBoth sData) n 0#64 m5) m4)
            m3) m2) m1) m

@[expose] def lkTcIsDefEqAppSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpB Γc "lean__tc_is_def_eq_app" t4 tc (fun rt => (rt, tc, t, s, ()))

/-- Fallback path of `lean__tc_try_eta_expansion_core` (`eta_expand_iota_reduce_recursor`). -/
@[expose] def leanTcTryEtaExpFallback (Γc : Env) (rt tc t s : BitVec 64) (Q : Post tExpB)
    (m0 : Mem 64) : Prop :=
  cCall Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tExpOE (rt, tc, s, ())
    (fun (ok, hv, ns, err, ()) m1 =>
      if ok = false then Q (false, false, err, ()) m1
      else if hv = true then
        cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, t, ns, ())
          (fun res => cDec Γc rt ns (fun m' => Q res m')) m1
      else Q (true, false, 0#32, ()) m1) m0

@[expose] def leanTcTryEtaExpansionCoreSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cTag Γc t (fun tt m1 =>
      if tt = 6#32 then
        cTag Γc s (fun ts m2 =>
          if ts = 6#32 then leanTcTryEtaExpFallback Γc rt tc t s Q m2
          else cCall1 Γc "lk_tc_infer" t2 i64 (tc, s, ()) (fun rawSt0 =>
            mAdoptTcRes Γc rt tc rawSt0 (fun ec m' => Q (false, false, ec, ()) m') (fun st0 =>
              cCall1 Γc "lk_tc_whnf" t2 i64 (tc, st0, ()) (fun rawSty =>
                mAdoptTcRes Γc rt tc rawSty
                  (fun ec => cDec Γc rt st0 (fun m' => Q (false, false, ec, ()) m'))
                  (fun sTy =>
                    cTag Γc sTy (fun stTag m3 =>
                      if stTag ≠ 7#32 then
                        cDec Γc rt sTy (cDec Γc rt st0 (fun m' => Q (true, false, 0#32, ()) m')) m3
                      else cCall1 Γc "lk_box" t1 i64 (0#64, ()) (fun bx =>
                        cCall1 Γc "lk_expr_mk_bvar" t2 i64 (rt, bx, ()) (fun b0Raw =>
                          mAdoptExpr Γc tc b0Raw
                            (fun ec => cDec Γc rt sTy (cDec Γc rt st0
                              (fun m' => Q (false, false, ec, ()) m')))
                            (fun b0 =>
                              cInc Γc s (
                              cCall1 Γc "lk_expr_mk_app" t3 i64 (rt, s, b0, ()) (fun appRaw =>
                                mAdoptExpr Γc tc appRaw
                                  (fun ec => cDec Γc rt 1#64 (cDec Γc rt sTy (cDec Γc rt st0
                                    (fun m' => Q (false, false, ec, ()) m'))))
                                  (fun appSb =>
                                    cGet Γc sTy 0#32 (fun bn => cInc Γc bn (
                                    cGet Γc sTy 1#32 (fun bd => cInc Γc bd (
                                    cCall1 Γc "lk_expr_binder_info" t1 i32 (sTy, ()) (fun bi =>
                                    cCall1 Γc "lk_expr_mk_lam" [i64, i64, i64, i64, i32] i64
                                      (rt, bn, bd, appSb, bi, ()) (fun lamRaw =>
                                        mAdoptExpr Γc tc lamRaw
                                          (fun ec => cDec1N Γc rt 2 (cDec Γc rt sTy (cDec Γc rt st0
                                            (fun m' => Q (false, false, ec, ()) m'))))
                                          (fun newS =>
                                            cCall Γc "lean__tc_is_def_eq" t4 tExpB
                                              (rt, tc, t, newS, ()) (fun res =>
                                                cDec Γc rt newS (cDec1N Γc rt 2
                                                  (cDec Γc rt sTy (cDec Γc rt st0
                                                    (fun m' => Q res m'))))))))))))))))))
                                    m3))))) m2) m1
      else leanTcTryEtaExpFallback Γc rt tc t s Q m1) m

@[expose] def lkTcTryEtaExpansionCoreSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpB Γc "lean__tc_try_eta_expansion_core" t4 tc (fun rt => (rt, tc, t, s, ()))

theorem lean__tc_is_def_eq_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqAppSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_app.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_app]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_app_body; dsimp only [leanTcIsDefEqAppSpec] at h
  cstep1 hsub h tt; by_cases htt : tt ≠ 5#32
  · rw [ite_eq_left htt] at h; sym => fsteps
  rw [ite_eq_right htt] at h; cnot htt; sym => fsteps; ftactic =>
    cstep1 hsub h ts; by_cases hts : ts ≠ 5#32
    · rw [ite_eq_left hts] at h; sym => fsteps
    rw [ite_eq_right hts] at h; cnot hts; sym => fsteps_nogrp; ftactic =>
      refine wp_collectAppArgs_grp hsub h fun tData tSz tCap tFn m3 h3 => ?_
      by_cases htf : tFn = 0#64
      · rw [ite_eq_left htf] at h3; subst htf; sym => fsteps_nogrp; ftactic =>
          refine wp_tcFail_grp hsub h3 fun ec m4 h4 => ?_
          cstep0 hsub h4; cstep0 hsub h4; sym => fsteps
      rw [ite_eq_right htf] at h3; sym => fsteps_nogrp; ftactic =>
        refine wp_collectAppArgs_grp hsub h3 fun sData sSz sCap sFn m4 h4 => ?_
        by_cases hsf : sFn = 0#64
        · rw [ite_eq_left hsf] at h4; subst hsf; sym => fsteps_nogrp; ftactic =>
            refine wp_tcFail_grp hsub h4 fun ec m5 h5 => ?_
            cstep0 hsub h5; cstep0 hsub h5; sym => fsteps
        rw [ite_eq_right hsf] at h4; sym => fsteps; ftactic =>
          cstepE hsub h4 okF feq errF; cases okF
          · simp only [↓reduceIte] at h4; sym => fsteps; ftactic =>
              cstep0 hsub h4; cstep0 hsub h4; sym => fsteps
          simp only [Bool.true_eq_false, ↓reduceIte] at h4; cases feq
          · simp only [↓reduceIte] at h4; sym => fsteps; ftactic =>
              cstep0 hsub h4; cstep0 hsub h4; sym => fsteps
          simp only [Bool.true_eq_false, ↓reduceIte] at h4; by_cases hsz : tSz ≠ sSz
          · rw [ite_eq_left hsz] at h4; sym => fsteps; ftactic =>
              cstep0 hsub h4; cstep0 hsub h4; sym => fsteps
          rw [ite_eq_right hsz] at h4; cnot hsz; rcases h4 with ⟨n0, hn0⟩
          sym => fsteps_nogrp; ftactic =>
            let freeBoth (res : Tup Val tExpB) (m' : Mem 64) : Prop :=
              cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
                (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q res m'')) m'
            refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
              (fun p => (p.2, ())) (fun p => p.1)
              (fun p ml => leanTcDefEqAppLoop Γc rt tc tData tSz sData freeBoth p.1 p.2 ml)
              (fun L hL => hL (n0, 0#64) _ hn0) ?_
            rintro L ⟨n, i⟩ ml hInv ih; dsimp only [Blocks.get]
            cases n with | zero => exact hInv.elim | succ n =>
            dsimp only [leanTcDefEqAppLoop] at hInv; cases hlt : i.ult tSz
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hInv
              sym => fsteps; ftactic => cstep0 hsub hInv; cstep0 hsub hInv; sym => fsteps
            simp only [hlt, ↓reduceIte] at hInv
            rcases hInv with ⟨ta, R1, hm1, sa, R2, hm2, hInv⟩; sym => fsteps; ftactic =>
              clear hm1 hm2; cstepE hsub hInv okA aeq errA; cases okA
              · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                  cstep0 hsub hInv; cstep0 hsub hInv; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at hInv; cases aeq
              · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                  cstep0 hsub hInv; cstep0 hsub hInv; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
                exact ih (n, i + 1#64) _ (Nat.lt_succ_self n) hInv

theorem lk_tc_is_def_eq_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqAppSpec Γc xs m Q X → Func.wp Γ lk_tc_is_def_eq_app.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_app]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_app_body; dsimp only [lkTcIsDefEqAppSpec, cWrapExpB] at h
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

theorem lean__tc_try_eta_expansion_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcTryEtaExpansionCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_try_eta_expansion_core.body xs m Q X := by
  dsimp [lean__tc_try_eta_expansion_core]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_try_eta_expansion_core_body
  dsimp only [leanTcTryEtaExpansionCoreSpec] at h
  refine wp_join_group (fun () m0 => leanTcTryEtaExpFallback Γc rt tc t s Q m0) ?_ ?_
  · rintro _ ⟨⟩ m0 hf; dsimp only [Blocks.get, leanTcTryEtaExpFallback] at hf ⊢
    cstepOE hsub hf ok hv ns err; cases ok
    · simp only [↓reduceIte] at hf; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hf; cases hv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hf; sym => fsteps
    simp only [↓reduceIte] at hf; sym => fsteps; ftactic =>
      cstepE hsub hf ok2 eq2 err2; cdec hsub hf; sym => fsteps
  · intro Jf hJf; cstep1 hsub h tt; by_cases htt : tt = 6#32
    · rw [ite_eq_left htt] at h; subst htt; sym => fsteps; ftactic =>
        cstep1 hsub h ts; by_cases hts : ts = 6#32
        · rw [ite_eq_left hts] at h; subst hts; sym => fsteps; ftactic => exact h
        rw [ite_eq_right hts] at h; sym => fsteps; ftactic =>
          cstep1 hsub h rawSt0
          refine wp_adoptTcRes_grp hsub h
            (fun ec m' he => by sym => fsteps) fun m' h1 => ?_
          sym => fsteps; ftactic =>
            cstep1 hsub h1 rawSty
            refine wp_adoptTcRes_grp hsub h1
              (fun ec m' he => by sym => fsteps; ftactic => cdec hsub he; sym => fsteps)
              fun m' h2 => ?_
            sym => fsteps; ftactic =>
              cstep1 hsub h2 stTag; by_cases hpi : stTag ≠ 7#32
              · rw [ite_eq_left hpi] at h2; sym => fsteps; ftactic =>
                  cdec hsub h2; cdec hsub h2; sym => fsteps
              rw [ite_eq_right hpi] at h2; cnot hpi; sym => fsteps; ftactic =>
                cstep1 hsub h2 bx; cstep1 hsub h2 b0Raw
                refine wp_adoptExpr_grp hsub h2
                  (fun ec m' he => by
                    sym => fsteps; ftactic => cdec hsub he; cdec hsub he; sym => fsteps)
                  fun m' h3 => ?_
                sym => fsteps; ftactic =>
                  cstep0 hsub h3; cstep1 hsub h3 appRaw
                  refine wp_adoptExpr_grp hsub h3
                    (fun ec m' he => by
                      sym => fsteps; ftactic =>
                        cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                    fun m' h4 => ?_
                  sym => fsteps; ftactic =>
                    cstep1 hsub h4 bn; cstep0 hsub h4; cstep1 hsub h4 bd; cstep0 hsub h4
                    cstep1 hsub h4 bi; cstep1 hsub h4 lamRaw
                    refine wp_adoptExpr_grp hsub h4
                      (fun ec m' he => by
                        dsimp only [cDec1N] at he
                        sym => fsteps; ftactic =>
                          cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                      fun m' h5 => ?_
                    sym => fsteps; ftactic =>
                      cstepE hsub h5 okE eqE errE; dsimp only [cDec1N] at h5
                      cdec hsub h5; cdec hsub h5; cdec hsub h5; cdec hsub h5; cdec hsub h5
                      sym => fsteps
    · rw [ite_eq_right htt] at h; sym => fsteps; ftactic => exact h

theorem lk_tc_try_eta_expansion_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcTryEtaExpansionCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_try_eta_expansion_core.body xs m Q X := by
  dsimp [lk_tc_try_eta_expansion_core]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_try_eta_expansion_core_body
  dsimp only [lkTcTryEtaExpansionCoreSpec, cWrapExpB] at h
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

/-- Cleanup tail for `lean__tc_is_def_eq_binding`: frees `subst` vector and restores `lctx`. -/
@[expose] def leanTcBindClean (Γc : Env) (rt tc sh sn data sz : BitVec 64)
    (Q : Post tExpB) (res : Tup Val tExpB) (m : Mem 64) : Prop :=
  cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, data, sz, ())
    (mScopedLctxExit Γc rt tc sh sn (fun m' => Q res m')) m

/-- Post-loop finalization of `lean__tc_is_def_eq_binding`: instantiates `t` and `s` over `subst`
and recurses into `lean__tc_is_def_eq`. -/
@[expose] def leanTcBindFinish (Γc : Env) (rt tc sh sn data sz t s : BitVec 64)
    (Q : Post tExpB) (m : Mem 64) : Prop :=
  let cl := leanTcBindClean Γc rt tc sh sn data sz Q
  cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, t, sz, data, ()) (fun tiRaw =>
    mAdoptExpr Γc tc tiRaw (fun ec => cl (false, false, ec, ())) (fun ti =>
      cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, s, sz, data, ()) (fun siRaw =>
        mAdoptExpr Γc tc siRaw (fun ec => cDec Γc rt ti (cl (false, false, ec, ()))) (fun si =>
          cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, ti, si, ()) (fun res =>
            cDec Γc rt si (cDec Γc rt ti (cl res))))))) m

/-- Single binder-step body of `lean__tc_is_def_eq_binding` (peels one `(t, s)` pair and passes
updated `(data, sz, cap, tb, sb)` to `kNext`). -/
@[expose] def leanTcBindBody (Γc : Env) (rt tc st sh sn data sz cap t s : BitVec 64)
    (kNext : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (Q : Post tExpB) (m : Mem 64) : Prop :=
  let cl (d s' : BitVec 64) (res : Tup Val tExpB) := leanTcBindClean Γc rt tc sh sn d s' Q res
  cGet Γc t 1#32 (fun td => cGet Γc s 1#32 (fun sd =>
  let afterDom (vst : BitVec 64) (hasVst : Bool) (m2 : Mem 64) : Prop :=
    cGet Γc t 2#32 (fun tb => cGet Γc s 2#32 (fun sb =>
    let pushNext (d' s' c' vst' : BitVec 64) (m3 : Mem 64) : Prop :=
      cDec Γc rt vst' (kNext d' s' c' tb sb) m3
    let doLoose (m3 : Mem 64) : Prop :=
      let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
        cGet Γc s 0#32 (fun sNm =>
        cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
        cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
          (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
            mAdoptExpr Γc tc fvRaw
              (fun ec => cDec Γc rt vstF (cl data sz (false, false, ec, ())))
              (fun fv =>
                mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m5 =>
                  if okP = 0#32 then
                    mTcFailOom Γc tc (fun ec =>
                      cDec Γc rt vstF (cl d' s' (false, false, ec, ()))) m5
                  else pushNext d' s' c' vstF m5))))) m4
      if hasVst = true then mkFresh vst m3
      else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
        mAdoptExpr Γc tc rawV (fun ec => cDec Γc rt vst (cl data sz (false, false, ec, ())))
          (fun vNew => cDec Γc rt vst (mkFresh vNew))) m3
    cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (tb, ()) (fun htb m3 =>
      if htb ≠ 0#32 then doLoose m3
      else cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (sb, ()) (fun hsb m4 =>
        if hsb ≠ 0#32 then doLoose m4
        else cCall1 Γc "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
          mAdoptExpr Γc tc dcRaw
            (fun ec => cDec Γc rt vst (cl data sz (false, false, ec, ())))
            (fun dc =>
              mObjVecPushExpr Γc rt data sz cap dc (fun d' s' c' okP m5 =>
                if okP = 0#32 then
                  mTcFailOom Γc tc (fun ec =>
                    cDec Γc rt vst (cl d' s' (false, false, ec, ()))) m5
                else pushNext d' s' c' vst m5))) m4) m3))) m2
  mTcExprEqv Γc rt tc td sd
    (fun ec => cDec Γc rt 1#64 (cl data sz (false, false, ec, ())))
    (fun sameD m2 =>
      if sameD = true then afterDom 1#64 false m2
      else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
        mAdoptExpr Γc tc rawV (fun ec => cDec Γc rt 1#64 (cl data sz (false, false, ec, ())))
          (fun vst => cDec Γc rt 1#64 (
            cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, td, sz, data, ()) (fun rawT =>
              mAdoptExpr Γc tc rawT
                (fun ec => cDec Γc rt vst (cl data sz (false, false, ec, ())))
                (fun vtt =>
                  cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, vtt, vst, ())
                    (fun (ok, eq, err, ()) m3 =>
                      if ok = false then
                        cDec Γc rt vtt (cDec Γc rt vst (cl data sz (false, false, err, ()))) m3
                      else if eq = false then
                        cDec Γc rt vtt (cDec Γc rt vst (cl data sz (true, false, 0#32, ()))) m3
                      else cDec Γc rt vtt (afterDom vst true) m3)))))) m2))) m

/-- Telescoping binder loop of `lean__tc_is_def_eq_binding`. -/
@[expose] def leanTcDefEqBindLoop (Γc : Env) (rt tc st sh sn : BitVec 64) (k : BitVec 32)
    (Q : Post tExpB) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Bool → Mem 64 → Prop
  | 0, _, _, _, _, _, _, _ => False
  | n + 1, data, sz, cap, t, s, first, m =>
    let body := leanTcBindBody Γc rt tc st sh sn data sz cap t s
      (fun d' s' c' tb sb => leanTcDefEqBindLoop Γc rt tc st sh sn k Q n d' s' c' tb sb false) Q
    if first = true then body m
    else cTag Γc t (fun tt m1 =>
      if tt = k then cTag Γc s (fun ts m2 =>
        if ts = k then body m2 else leanTcBindFinish Γc rt tc sh sn data sz t s Q m2) m1
      else leanTcBindFinish Γc rt tc sh sn data sz t s Q m1) m

@[expose] def leanTcIsDefEqBindingSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t0, s0, ()) m Q _ =>
    mRd64 tc (fun st =>
    mScopedLctxEnter Γc tc (fun sh sn =>
    cTag Γc t0 (fun k m1 =>
      ∃ n : Nat, leanTcDefEqBindLoop Γc rt tc st sh sn k Q n 0#64 0#64 0#64 t0 s0 true m1))) m

@[expose] def lkTcIsDefEqBindingSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t0, s0, ()) =>
    cWrapExpB Γc "lean__tc_is_def_eq_binding" t4 tc (fun rt => (rt, tc, t0, s0, ()))

private theorem leanTcBind_loopExit_wp {Γ Γc : Env} (hsub : EnvSub Γc Γ)
    {rt tc sh sn data sz t s : BitVec 64} {Q : Post tExpB} {X : XPost} {m2 : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : InlineHint}
    (hf : leanTcBindFinish Γc rt tc sh sn data sz t s Q m2) :
    wp Γ Q X
      (.call "lk_expr_instantiate_rev" (hint := h1) (as := t4) (bs := t1)
        (.var rt, .var t, .var sz, .var data, ()) fun (tiRaw, ()) =>
        .group (sig := [tExpE]) (fun _ => .cons (fun (p17, p18, p19, ()) =>
          .jnz (.var p17)
            (.group (sig := [tExpE]) (fun _ => .cons (fun _ =>
              .call "lk_expr_instantiate_rev" (hint := h2) (as := t4) (bs := t1)
                (.var rt, .var s, .var sz, .var data, ()) fun (siRaw, ()) =>
                .group (sig := [tExpE]) (fun _ => .cons (fun (p24, p25, p26, ()) =>
                  .jnz (.var p24)
                    (.group (sig := [tExpE]) (fun _ => .cons (fun _ =>
                      .call "lean__tc_is_def_eq" (hint := h3) (as := t4) (bs := tExpB)
                        (.var rt, .var tc, .var p18, .var p25, ()) fun (v30, v31, v32, ()) =>
                      .call "lk_dec" (hint := h4) (as := t2) (bs := [i32]) (.var rt, .var p25, ())
                        fun _ =>
                      .call "lk_dec" (hint := h5) (as := t2) (bs := [i32]) (.var rt, .var p18, ())
                        fun _ =>
                      .call "lk_tc_obj_vec_free" (hint := h6) (as := t3) (bs := [])
                        (.var rt, .var data, .var sz, ()) fun () =>
                      .load i64 (.var (tc + 8#64)) fun cur =>
                      .store (t := i64) (.var sh) (.var (tc + 8#64))
                      (.let_ ⟨.add i64, (.var (tc + 8#64), .imm 8#64, ())⟩ fun (a1, ()) =>
                       .store (t := i64) (.var sn) (.var a1)
                       (.call "lk_dec" (hint := h7) (as := t2) (bs := [i32]) (.var rt, .var cur, ())
                         fun _ => .ret (.var v30, .var v31, .var v32, ())))) .nil) fun (J6, ()) =>
                      .jnz (.var p24) (.jump J6 (.imm false, .imm 0#64, .imm 0#32, ()))
                        (.jump J6 (.var p24, .var p25, .var p26, ())))
                    (.group (sig := [[]]) (fun _ => .cons (fun () =>
                      .call "lk_dec" (hint := h8) (as := t2) (bs := [i32]) (.var rt, .var p18, ())
                        fun _ =>
                      .call "lk_tc_obj_vec_free" (hint := h6) (as := t3) (bs := [])
                        (.var rt, .var data, .var sz, ()) fun () =>
                      .load i64 (.var (tc + 8#64)) fun cur =>
                      .store (t := i64) (.var sh) (.var (tc + 8#64))
                      (.let_ ⟨.add i64, (.var (tc + 8#64), .imm 8#64, ())⟩ fun (a1, ()) =>
                       .store (t := i64) (.var sn) (.var a1)
                       (.call "lk_dec" (hint := h7) (as := t2) (bs := [i32]) (.var rt, .var cur, ())
                         fun _ => .ret (.imm false, .imm false, .var p26, ())))) .nil)
                      fun (J6, ()) =>
                      .jnz (.var p24)
                        (.call "lk_dec" (hint := h9) (as := t2) (bs := [i32])
                          (.var rt, .var p25, ()) fun _ => .jump J6 ())
                        (.jump J6 ()))) .nil) fun (J5, ()) =>
                  .let_ ⟨.cmp .eq i64, (.var siRaw, .imm 0#64, ())⟩ fun (c0, ()) =>
                  .jnz (.var c0)
                    (.call "lk_tc_set_err" (hint := h10)
                      (as := [i64, i32, i64, i64, i64]) (bs := [])
                      (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                      .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                        .jump J5 (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                        .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                        .load i32 (.var a1) fun v1 =>
                        .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
                        .jnz (.var c1)
                          (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                           .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                          (.jump J2 (.imm 15#32, ())))
                    (.jump J5 (.imm true, .var siRaw, .imm 0#32, ()))) .nil) fun (J4, ()) =>
              .jnz (.var p17) (.jump J4 (.imm false, .imm 0#64, .imm 0#32, ()))
                (.jump J4 (.var p17, .var p18, .var p19, ())))
            (.group (sig := [[]]) (fun _ => .cons (fun () =>
              .call "lk_tc_obj_vec_free" (hint := h6) (as := t3) (bs := [])
                (.var rt, .var data, .var sz, ()) fun () =>
              .load i64 (.var (tc + 8#64)) fun cur =>
              .store (t := i64) (.var sh) (.var (tc + 8#64))
              (.let_ ⟨.add i64, (.var (tc + 8#64), .imm 8#64, ())⟩ fun (a1, ()) =>
               .store (t := i64) (.var sn) (.var a1)
               (.call "lk_dec" (hint := h7) (as := t2) (bs := [i32]) (.var rt, .var cur, ())
                 fun _ => .ret (.imm false, .imm false, .var p19, ())))) .nil) fun (J4, ()) =>
              .jnz (.var p17)
                (.call "lk_dec" (hint := h11) (as := t2) (bs := [i32]) (.var rt, .var p18, ())
                  fun _ => .jump J4 ())
                (.jump J4 ()))) .nil) fun (J3, ()) =>
          .let_ ⟨.cmp .eq i64, (.var tiRaw, .imm 0#64, ())⟩ fun (c0, ()) =>
          .jnz (.var c0)
            (.call "lk_tc_set_err" (hint := h10) (as := [i64, i32, i64, i64, i64]) (bs := [])
              (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
              .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                .jump J3 (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                .load i32 (.var a1) fun v1 =>
                .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
                .jnz (.var c1)
                  (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                   .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                  (.jump J2 (.imm 15#32, ())))
            (.jump J3 (.imm true, .var tiRaw, .imm 0#32, ()))) m2 := by
  dsimp only [leanTcBindFinish] at hf; cstep1 hsub hf tiRaw
  refine wp_adoptExpr_grp hsub hf
    (fun ec m' he => by
      dsimp only [leanTcBindClean] at he; sym => fsteps; ftactic =>
        cstep0 hsub he; refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
    fun m' h3 => ?_
  sym => fsteps; ftactic =>
    cstep1 hsub h3 siRaw
    refine wp_adoptExpr_grp hsub h3
      (fun ec m' he => by
        sym => fsteps; ftactic =>
          cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
          refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
      fun m' h4 => ?_
    sym => fsteps; ftactic =>
      cstepE hsub h4 ok eq err
      cdec hsub h4; cdec hsub h4; dsimp only [leanTcBindClean] at h4; cstep0 hsub h4
      refine wp_scopedLctxExit hsub h4 fun _ _ h4 => by sym => fsteps

theorem lean__tc_is_def_eq_binding_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqBindingSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_binding.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_binding]; rintro ⟨rt, tc, t0, s0, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_binding_body; dsimp only [leanTcIsDefEqBindingSpec] at h
  rcases h with ⟨st, Rst, hmst, sh, sn, Rlc, hmlc, h⟩; sym => fsteps; ftactic =>
    clear hmst hmlc; cstep0 hsub h; cstep1 hsub h k; rcases h with ⟨n0, hn0⟩
    refine wp_while_record_mem (ts := [i64, i64, i64, i64, i64, .bool])
      (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Bool)
      (fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, ()))
      (fun p => p.1)
      (fun p ml => leanTcDefEqBindLoop Γc rt tc st sh sn k Q
        p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 ml)
      (fun L hL => hL (n0, 0#64, 0#64, 0#64, t0, s0, true) _ hn0) ?_
    rintro L ⟨n, data, sz, cap, t, s, first⟩ ml hInv ih; dsimp only [Blocks.get]
    cases n with | zero => exact hInv.elim | succ n =>
    dsimp only [leanTcDefEqBindLoop] at hInv
    refine wp_join_group (fun () m1 =>
      leanTcBindBody Γc rt tc st sh sn data sz cap t s
        (fun d' s' c' tb sb => leanTcDefEqBindLoop Γc rt tc st sh sn k Q n d' s' c' tb sb false)
        Q m1) ?_ ?_
    · rintro _ ⟨⟩ m1 hb; dsimp only [Blocks.get, leanTcBindBody] at hb ⊢
      cstep1 hsub hb td; cstep1 hsub hb sd
      refine wp_tcExprEqv_grp hsub hb
        (fun ec m' he => by
          sym => fsteps; ftactic =>
            cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
            refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
        fun sameD m2 h2 => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (vst, hasVst, ()) m3 =>
          cGet Γc t 2#32 (fun tb => cGet Γc s 2#32 (fun sb =>
          let pushNext (d' s' c' vst' : BitVec 64) (m4 : Mem 64) : Prop :=
            cDec Γc rt vst' (leanTcDefEqBindLoop Γc rt tc st sh sn k Q n d' s' c' tb sb false) m4
          let doLoose (m4 : Mem 64) : Prop :=
            let mkFresh (vstF : BitVec 64) (m5 : Mem 64) : Prop :=
              cGet Γc s 0#32 (fun sNm =>
              cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
              cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
                (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                  mAdoptExpr Γc tc fvRaw
                    (fun ec => cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn data sz Q
                      (false, false, ec, ())))
                    (fun fv =>
                      mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m6 =>
                        if okP = 0#32 then
                          mTcFailOom Γc tc (fun ec => cDec Γc rt vstF
                            (leanTcBindClean Γc rt tc sh sn d' s' Q (false, false, ec, ()))) m6
                        else pushNext d' s' c' vstF m6))))) m5
            if hasVst = true then mkFresh vst m4
            else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
              mAdoptExpr Γc tc rawV
                (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q
                  (false, false, ec, ())))
                (fun vNew => cDec Γc rt vst (mkFresh vNew))) m4
          cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (tb, ()) (fun htb m4 =>
            if htb ≠ 0#32 then doLoose m4
            else cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (sb, ()) (fun hsb m5 =>
              if hsb ≠ 0#32 then doLoose m5
              else cCall1 Γc "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
                mAdoptExpr Γc tc dcRaw
                  (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q
                    (false, false, ec, ())))
                  (fun dc =>
                    mObjVecPushExpr Γc rt data sz cap dc (fun d' s' c' okP m6 =>
                      if okP = 0#32 then
                        mTcFailOom Γc tc (fun ec => cDec Γc rt vst
                          (leanTcBindClean Γc rt tc sh sn d' s' Q (false, false, ec, ()))) m6
                      else pushNext d' s' c' vst m6))) m5) m4))) m3) ?_ ?_
        · rintro _ ⟨vst, hasVst, ⟨⟩⟩ m3 h3; dsimp only [Blocks.get] at h3 ⊢
          cstep1 hsub h3 tb; cstep1 hsub h3 sb
          refine wp_join_group (fun (d', s', c', vst', ()) m4 =>
            cDec Γc rt vst' (leanTcDefEqBindLoop Γc rt tc st sh sn k Q n d' s' c' tb sb false) m4)
            (fun _ ⟨d', s', c', vst', ⟨⟩⟩ m4 h4 => by
              cdec hsub h4; exact ih (n, d', s', c', tb, sb, false) _ (Nat.lt_succ_self n) h4) ?_
          intro J4 hJ4
          let Ploose (m4 : Mem 64) : Prop :=
            let mkFresh (vstF : BitVec 64) (m5 : Mem 64) : Prop :=
              cGet Γc s 0#32 (fun sNm =>
              cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
              cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
                (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                  mAdoptExpr Γc tc fvRaw
                    (fun ec => cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn data sz Q
                      (false, false, ec, ())))
                    (fun fv =>
                      mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m6 =>
                        if okP = 0#32 then
                          mTcFailOom Γc tc (fun ec => cDec Γc rt vstF
                            (leanTcBindClean Γc rt tc sh sn d' s' Q (false, false, ec, ()))) m6
                        else cDec Γc rt vstF
                          (leanTcDefEqBindLoop Γc rt tc st sh sn k Q n d' s' c' tb sb false) m6)))))
                m5
            if hasVst = true then mkFresh vst m4
            else cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, data, ()) (fun rawV =>
              mAdoptExpr Γc tc rawV
                (fun ec => cDec Γc rt vst (leanTcBindClean Γc rt tc sh sn data sz Q
                  (false, false, ec, ())))
                (fun vNew => cDec Γc rt vst (mkFresh vNew))) m4
          refine wp_join_group (fun () m4 => Ploose m4) ?_ ?_
          · rintro _ ⟨⟩ m4 hl; dsimp only [Blocks.get, Ploose] at hl ⊢
            refine wp_join_group (fun (vstF, ()) m5 =>
              cGet Γc s 0#32 (fun sNm =>
              cCall1 Γc "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
              cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
                (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                  mAdoptExpr Γc tc fvRaw
                    (fun ec => cDec Γc rt vstF (leanTcBindClean Γc rt tc sh sn data sz Q
                      (false, false, ec, ())))
                    (fun fv =>
                      mObjVecPushExpr Γc rt data sz cap fv (fun d' s' c' okP m6 =>
                        if okP = 0#32 then
                          mTcFailOom Γc tc (fun ec => cDec Γc rt vstF
                            (leanTcBindClean Γc rt tc sh sn d' s' Q (false, false, ec, ()))) m6
                        else cDec Γc rt vstF
                          (leanTcDefEqBindLoop Γc rt tc st sh sn k Q n d' s' c' tb sb false) m6)))))
                m5) ?_ ?_
            · rintro _ ⟨vstF, ⟨⟩⟩ m5 h5; dsimp only [Blocks.get] at h5 ⊢
              sym => fsteps; ftactic =>
                cstep1 hsub h5 sNm; cstep1 hsub h5 sBi; cstep1 hsub h5 fvRaw
                refine wp_adoptExpr_grp hsub h5
                  (fun ec m' he => by
                    sym => fsteps; ftactic =>
                      cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                      refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
                  fun m' h6 => ?_
                sym => fstep; fstep; fsteps_nogrp; ftactic =>
                  refine wp_objVecPush_grp hsub h6 fun d' s' c' okP m7 h7 => ?_
                  by_cases hok : okP = 0#32
                  · rw [ite_eq_left hok] at h7; subst hok; sym => fsteps_nogrp; ftactic =>
                      refine wp_tcFail_grp hsub h7 fun ec m' he => ?_
                      cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                      refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps
                  · rw [ite_eq_right hok] at h7; sym => fsteps; ftactic => exact h7
            · intro J6 hJ6; cases hasVst
              · simp only [Bool.false_eq_true, ↓reduceIte] at hl; sym => fsteps; ftactic =>
                  cstep1 hsub hl rawV
                  refine wp_adoptExpr_grp hsub hl
                    (fun ec m' he => by
                      sym => fsteps; ftactic =>
                        cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                        refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
                    fun m' h6 => ?_
                  sym => fsteps; ftactic => cdec hsub h6; sym => fsteps; ftactic => exact h6
              · simp only [↓reduceIte] at hl; sym => fsteps; ftactic => exact hl
          · intro J5 hJ5; cstep1 hsub h3 htb; by_cases h1 : htb ≠ 0#32
            · rw [ite_eq_left h1] at h3; sym => fsteps; ftactic => exact h3
            rw [ite_eq_right h1] at h3; cnot h1; sym => fsteps; ftactic =>
              cstep1 hsub h3 hsb; by_cases h2' : hsb ≠ 0#32
              · rw [ite_eq_left h2'] at h3; sym => fsteps; ftactic => exact h3
              rw [ite_eq_right h2'] at h3; cnot h2'; sym => fsteps; ftactic =>
                cstep1 hsub h3 dcRaw
                refine wp_adoptExpr_grp hsub h3
                  (fun ec m' he => by
                    sym => fsteps; ftactic =>
                      cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                      refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
                  fun m' h6 => ?_
                sym => fstep; fstep; fsteps_nogrp; ftactic =>
                  refine wp_objVecPush_grp hsub h6 fun d' s' c' okP m7 h7 => ?_
                  by_cases hok : okP = 0#32
                  · rw [ite_eq_left hok] at h7; subst hok; sym => fsteps_nogrp; ftactic =>
                      refine wp_tcFail_grp hsub h7 fun ec m' he => ?_
                      cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                      refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps
                  · rw [ite_eq_right hok] at h7; sym => fsteps; ftactic => exact h7
        · intro J3 hJ3; cases sameD
          · simp only [Bool.false_eq_true, ↓reduceIte] at h2; sym => fsteps; ftactic =>
              cstep1 hsub h2 rawV
              refine wp_adoptExpr_grp hsub h2
                (fun ec m' he => by
                  sym => fsteps; ftactic =>
                    cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                    refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
                fun m' h3 => ?_
              sym => fsteps; ftactic =>
                cdec hsub h3; sym => fsteps; ftactic =>
                  cstep1 hsub h3 rawT
                  refine wp_adoptExpr_grp hsub h3
                    (fun ec m' he => by
                      sym => fsteps; ftactic =>
                        cdec hsub he; dsimp only [leanTcBindClean] at he; cstep0 hsub he
                        refine wp_scopedLctxExit hsub he fun _ _ he => by sym => fsteps)
                    fun m' h4 => ?_
                  sym => fsteps; ftactic =>
                    cstepE hsub h4 ok eq err; cases ok
                    · simp only [↓reduceIte] at h4
                      sym => fsteps; ftactic =>
                        cdec hsub h4; cdec hsub h4; dsimp only [leanTcBindClean] at h4
                        cstep0 hsub h4
                        refine wp_scopedLctxExit hsub h4 fun _ _ h4 => by sym => fsteps
                    simp only [Bool.true_eq_false, ↓reduceIte] at h4; cases eq
                    · simp only [↓reduceIte] at h4
                      sym => fsteps; ftactic =>
                        cdec hsub h4; cdec hsub h4; dsimp only [leanTcBindClean] at h4
                        cstep0 hsub h4
                        refine wp_scopedLctxExit hsub h4 fun _ _ h4 => by sym => fsteps
                    simp only [Bool.true_eq_false, ↓reduceIte] at h4; sym => fsteps; ftactic =>
                      cdec hsub h4; exact hJ3 (rawV, true, ()) _ h4
          · simp only [↓reduceIte] at h2; sym => fsteps; ftactic => exact h2
    · intro J1 hJ1; cases first
      · simp only [Bool.false_eq_true, ↓reduceIte] at hInv; sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun () m2 => leanTcBindFinish Γc rt tc sh sn data sz t s Q m2)
            (fun _ _ _ hf => leanTcBind_loopExit_wp hsub hf) ?_
          intro J2 hJ2; cstep1 hsub hInv tt; by_cases ht : tt = k
          · rw [ite_eq_left ht] at hInv; subst tt; sym => fsteps; ftactic =>
              cstep1 hsub hInv ts; by_cases hs' : ts = k
              · rw [ite_eq_left hs'] at hInv; subst ts; sym => fsteps; ftactic => exact hInv
              · rw [ite_eq_right hs'] at hInv; sym => fsteps; ftactic => exact hInv
          · rw [ite_eq_right ht] at hInv; sym => fsteps; ftactic => exact hInv
      · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic => exact hInv

theorem lk_tc_is_def_eq_binding_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqBindingSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_binding.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_binding]; rintro ⟨tc, t0, s0, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_binding_body; dsimp only [lkTcIsDefEqBindingSpec, cWrapExpB] at h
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

/-- Cleanup tail for `lean__tc_eta_expand_iota_reduce_recursor` inside the `ScopedLctxCtx` scope. -/
@[expose] def leanTcEtaRecClean (Γc : Env) (rt tc sh sn sData ty0 sType fvData fvSz : BitVec 64)
    (Q : Post tExpOE) (res : Tup Val tExpOE) (m : Mem 64) : Prop :=
  cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fvData, fvSz, ())
    (mScopedLctxExit Γc rt tc sh sn (cDec Γc rt sType (cDec Γc rt ty0
      (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m' => Q res m'))))) m

/-- Pi-peeling loop + `lk_tc_inductive_reduce_rec` + `mk_lambda` tail of
`lean__tc_eta_expand_iota_reduce_recursor`. -/
@[expose] def leanTcEtaRecLoop (Γc : Env) (rt tc st s sh sn sData ty0 nExps : BitVec 64)
    (Q : Post tExpOE) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _, _, _, _ => False
  | n + 1, sType, fvData, fvSz, fvCap, i, m =>
    let cl (stC fd fs : BitVec 64) (res : Tup Val tExpOE) :=
      leanTcEtaRecClean Γc rt tc sh sn sData ty0 stC fd fs Q res
    if i.ult nExps = true then
      cTag Γc sType (fun tag m1 =>
        if tag ≠ 7#32 then cl sType fvData fvSz (true, false, 0#64, 0#32, ()) m1
        else cGet Γc sType 0#32 (fun bn => cGet Γc sType 1#32 (fun bd =>
          cCall1 Γc "lk_expr_binder_info" t1 i32 (sType, ()) (fun bi =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
            (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) (fun fvRaw =>
              mAdoptExpr Γc tc fvRaw
                (fun ec => cl sType fvData fvSz (false, false, 0#64, ec, ()))
                (fun fv =>
                  mObjVecPushExpr Γc rt fvData fvSz fvCap fv (fun fd' fs' fc' okP m2 =>
                    if okP = 0#32 then
                      mTcFailOom Γc tc (fun ec => cl sType fd' fs' (false, false, 0#64, ec, ())) m2
                    else cGet Γc sType 2#32 (fun bb =>
                      mRd64 (fd' + (fs' - 1#64) * 8#64) (fun lastFv =>
                      cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, bb, lastFv, ()) (fun instRaw =>
                        mAdoptExpr Γc tc instRaw
                          (fun ec => cl sType fd' fs' (false, false, 0#64, ec, ()))
                          (fun inst =>
                            cCall1 Γc "lk_tc_whnf" t2 i64 (tc, inst, ()) (fun nxtRaw =>
                              mAdoptTcRes Γc rt tc nxtRaw
                                (fun ec => cDec Γc rt inst
                                  (cl sType fd' fs' (false, false, 0#64, ec, ())))
                                (fun nxt => cDec Γc rt sType (cDec Γc rt inst
                                  (leanTcEtaRecLoop Γc rt tc st s sh sn sData ty0 nExps Q n
                                    nxt fd' fs' fc' (i + 1#64))))))))) m2)))))) m1) m
    else
      cInc Γc s (
      cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, s, fvData, 0#64, fvSz, ()) (fun appRaw =>
        mAdoptExpr Γc tc appRaw (fun ec => cl sType fvData fvSz (false, false, 0#64, ec, ()))
          (fun appS =>
            cCall1 Γc "lk_tc_inductive_reduce_rec" t2ii i64 (tc, appS, 0#32, 0#32, ())
              (fun recRaw =>
                mAdoptTcOptRes Γc rt tc recRaw
                  (fun ec => cDec Γc rt appS (cl sType fvData fvSz (false, false, 0#64, ec, ())))
                  (cDec Γc rt appS (cl sType fvData fvSz (true, false, 0#64, 0#32, ())))
                  (fun r =>
                    mTcLctxMkLambda Γc rt tc fvSz fvData r
                      (fun ec => cDec Γc rt r (cDec Γc rt appS
                        (cl sType fvData fvSz (false, false, 0#64, ec, ()))))
                      (fun lam => cDec Γc rt r (cDec Γc rt appS
                        (cl sType fvData fvSz (true, true, lam, 0#32, ()))))))))) m

/-- Post-`has_eta` body of `lean__tc_eta_expand_iota_reduce_recursor`. -/
@[expose] def leanTcEtaRecBody (Γc : Env) (rt tc st s sData sSz majIdx : BitVec 64)
    (Q : Post tExpOE) (m : Mem 64) : Prop :=
  let freeS (res : Tup Val tExpOE) :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m' => Q res m')
  let nExps := (majIdx - sSz) + 1#64
  cCall1 Γc "lk_tc_infer" t2 i64 (tc, s, ()) (fun rawTy0 =>
    mAdoptTcRes Γc rt tc rawTy0 (fun ec => freeS (false, false, 0#64, ec, ())) (fun ty0 =>
      cCall1 Γc "lk_tc_whnf" t2 i64 (tc, ty0, ()) (fun rawTy =>
        mAdoptTcRes Γc rt tc rawTy (fun ec => cDec Γc rt ty0 (freeS (false, false, 0#64, ec, ())))
          (fun sType0 =>
            mScopedLctxEnter Γc tc (fun sh sn m1 =>
              ∃ n : Nat, leanTcEtaRecLoop Γc rt tc st s sh sn sData ty0 nExps Q n
                sType0 0#64 0#64 0#64 0#64 m1))))) m

@[expose] def leanTcEtaExpandIotaReduceRecSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, tc, s, ()) m Q _ =>
    mRd64 tc (fun st =>
    collectAppArgsSpec Γc rt s (fun sData sSz sFn m1 =>
      let freeS (res : Tup Val tExpOE) :=
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m' => Q res m')
      if sFn = 0#64 then mTcFailOom Γc tc (fun ec => freeS (false, false, 0#64, ec, ())) m1
      else cTag Γc sFn (fun ft m2 =>
        if ft ≠ 4#32 then freeS (true, false, 0#64, 0#32, ()) m2
        else cGet Γc sFn 0#32 (fun fnNm =>
          mTcFindCinfo Γc tc fnNm (fun ci m3 =>
            if ci = 0#64 then
              mTcFail Γc tc 1#32 s 0#64 fnNm (fun ec => freeS (false, false, 0#64, ec, ())) m3
            else cCall1 Γc "lk_cinfo_is_rec" t1 i32 (ci, ()) (fun isRec m4 =>
              if isRec = 0#32 then freeS (true, false, 0#64, 0#32, ()) m4
              else cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun rv =>
                cCall1 Γc "lk_rec_val_get_major_idx" t1 i64 (rv, ()) (fun majIdx m5 =>
                  if majIdx.ult sSz = true ∨ majIdx = 0xFFFFFFFFFFFFFFFF#64 then
                    freeS (true, false, 0#64, 0#32, ()) m5
                  else cCall1 Γc "lk_rec_val_k" t1 i32 (rv, ()) (fun isK m6 =>
                    if isK ≠ 0#32 then
                      leanTcEtaRecBody Γc rt tc st s sData sSz majIdx Q m6
                    else cCall1 Γc "lk_rec_val_get_major_induct" t1 i64 (rv, ()) (fun majInd =>
                      mTcHasEta Γc tc majInd (fun ec => freeS (false, false, 0#64, ec, ()))
                        (fun hasE m7 =>
                          if hasE = true then
                            leanTcEtaRecBody Γc rt tc st s sData sSz majIdx Q m7
                          else freeS (true, false, 0#64, 0#32, ()) m7)) m6) m5)) m4) m3)) m2) m1)) m

@[expose] def lkTcEtaExpandIotaReduceRecSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, s, ()) =>
    cWrapExpOE Γc "lean__tc_eta_expand_iota_reduce_recursor" t3 tc (fun rt => (rt, tc, s, ()))

theorem lean__tc_eta_expand_iota_reduce_recursor_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcEtaExpandIotaReduceRecSpec Γc xs m Q X →
      Func.wp Γ lean__tc_eta_expand_iota_reduce_recursor.body xs m Q X := by
  dsimp [lean__tc_eta_expand_iota_reduce_recursor]; rintro ⟨rt, tc, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_eta_expand_iota_reduce_recursor_body
  dsimp only [leanTcEtaExpandIotaReduceRecSpec] at h
  rcases h with ⟨st, Rst, hmst, h⟩; sym => fsteps_nogrp; ftactic =>
    clear hmst
    refine wp_collectAppArgs_grp hsub h fun sData sSz sCap sFn m1 h1 => ?_
    by_cases hfn : sFn = 0#64
    · rw [ite_eq_left hfn] at h1; subst hfn; sym => fsteps_nogrp; ftactic =>
        refine wp_tcFail_grp hsub h1 fun ec m2 h2 => ?_; cstep0 hsub h2; sym => fsteps
    rw [ite_eq_right hfn] at h1; sym => fsteps; ftactic =>
      cstep1 hsub h1 ft; by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft] at h1; sym => fsteps; ftactic => cstep0 hsub h1; sym => fsteps
      rw [ite_eq_right hft] at h1; cnot hft; sym => fsteps; ftactic =>
        cstep1 hsub h1 fnNm
        refine wp_tcFindCinfo_grp hsub h1 fun ci m3 h3 => ?_
        by_cases hci : ci = 0#64
        · rw [ite_eq_left hci] at h3; subst hci; sym => fsteps_nogrp; ftactic =>
            refine wp_tcFail_grp hsub h3 fun ec m4 h4 => ?_; cstep0 hsub h4; sym => fsteps
        rw [ite_eq_right hci] at h3; sym => fsteps; ftactic =>
          cstep1 hsub h3 isRec; by_cases hir : isRec = 0#32
          · rw [ite_eq_left hir] at h3; subst hir; sym => fsteps; ftactic =>
              cstep0 hsub h3; sym => fsteps
          rw [ite_eq_right hir] at h3; sym => fsteps; ftactic =>
            cstep1 hsub h3 rv; cstep1 hsub h3 majIdx
            refine wp_join_group (fun () m5 =>
              cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
                (fun m' => Q (true, false, 0#64, 0#32, ()) m') m5)
              (fun _ _ _ hf => by dsimp only [Blocks.get]; cstep0 hsub hf; sym => fsteps) ?_
            intro Jnone hJnone
            cases hgt : majIdx.ult sSz
            · by_cases hmax : majIdx = 0xFFFFFFFFFFFFFFFF#64
              · rw [ite_eq_left (Or.inr hmax)] at h3; subst hmax; sym => fsteps; ftactic => exact h3
              rw [ite_eq_right (by simp [hgt, hmax])] at h3; sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun () m6 =>
                  leanTcEtaRecBody Γc rt tc st s sData sSz majIdx Q m6) ?_ ?_
                · rintro _ ⟨⟩ m6 hb; dsimp only [Blocks.get, leanTcEtaRecBody] at hb ⊢
                  sym => fsteps; ftactic =>
                    cstep1 hsub hb rawTy0
                    refine wp_adoptTcRes_grp hsub hb
                      (fun ec m' he => by sym => fsteps; ftactic => cstep0 hsub he; sym => fsteps)
                      fun m' h4 => ?_
                    sym => fsteps; ftactic =>
                      cstep1 hsub h4 rawTy
                      refine wp_adoptTcRes_grp hsub h4
                        (fun ec m' he => by
                          sym => fsteps; ftactic => cdec hsub he; cstep0 hsub he; sym => fsteps)
                        fun m' h5 => ?_
                      rcases h5 with ⟨sh, sn, Rlc, hmlc, h5⟩; sym => fsteps; ftactic =>
                        clear hmlc; cstep0 hsub h5; rcases h5 with ⟨n0, hn0⟩
                        refine wp_while_record_mem (ts := t5)
                          (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
                          (fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ()))
                          (fun p => p.1)
                          (fun p ml => leanTcEtaRecLoop Γc rt tc st s sh sn sData rawTy0
                            (majIdx - sSz + 1#64) Q
                            p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 ml)
                          (fun L hL => hL (n0, rawTy, 0#64, 0#64, 0#64, 0#64) _ hn0) ?_
                        rintro L ⟨n, sType, fvData, fvSz, fvCap, i⟩ ml hInv ih
                        dsimp only [Blocks.get]
                        cases n with | zero => exact hInv.elim | succ n =>
                        dsimp only [leanTcEtaRecLoop] at hInv
                        cases hlt : i.ult (majIdx - sSz + 1#64)
                        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hInv
                          sym => fsteps; ftactic =>
                            cstep0 hsub hInv; cstep1 hsub hInv appRaw
                            refine wp_adoptExpr_grp hsub hInv
                              (fun ec m' he => by
                                dsimp only [leanTcEtaRecClean] at he; sym => fsteps; ftactic =>
                                  cstep0 hsub he
                                  refine wp_scopedLctxExit hsub he fun _ _ he => by
                                    cdec hsub he; cdec hsub he; cstep0 hsub he; sym => fsteps)
                              fun m' h6 => ?_
                            sym => fsteps; ftactic =>
                              cstep1 hsub h6 recRaw
                              refine wp_adoptTcOptRes_grp hsub h6
                                (fun ec m' he => by
                                  sym => fsteps; ftactic =>
                                    cdec hsub he; dsimp only [leanTcEtaRecClean] at he
                                    cstep0 hsub he
                                    refine wp_scopedLctxExit hsub he fun _ _ he => by
                                      cdec hsub he; cdec hsub he; cstep0 hsub he; sym => fsteps)
                                (fun m' hn => by
                                  sym => fsteps; ftactic =>
                                    cdec hsub hn; dsimp only [leanTcEtaRecClean] at hn
                                    cstep0 hsub hn
                                    refine wp_scopedLctxExit hsub hn fun _ _ hn => by
                                      cdec hsub hn; cdec hsub hn; cstep0 hsub hn; sym => fsteps)
                                fun m' hs => ?_
                              dsimp only [mTcLctxMkLambda] at hs
                              sym => fstep; fstep; fstep; fstep; fsteps_nogrp; ftactic =>
                                refine wp_join_group (fun (ok, lam, ec, ()) m7 =>
                                  if ok then cDec Γc rt recRaw (cDec Γc rt appRaw
                                    (leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 sType fvData fvSz
                                      Q (true, true, lam, 0#32, ()))) m7
                                  else cDec Γc rt recRaw (cDec Γc rt appRaw
                                    (leanTcEtaRecClean Γc rt tc sh sn sData rawTy0 sType fvData fvSz
                                      Q (false, false, 0#64, ec, ()))) m7) ?_ ?_
                                · rintro _ ⟨ok, lam, ec, ⟨⟩⟩ m7 h7; cases ok
                                  · simp only [Bool.false_eq_true, ↓reduceIte] at h7
                                    sym => fsteps; ftactic =>
                                      cdec hsub h7; cdec hsub h7
                                      dsimp only [leanTcEtaRecClean] at h7; cstep0 hsub h7
                                      refine wp_scopedLctxExit hsub h7 fun _ _ h7 => by
                                        cdec hsub h7; cdec hsub h7; cstep0 hsub h7; sym => fsteps
                                  · simp only [↓reduceIte] at h7
                                    sym => fsteps; ftactic =>
                                      cdec hsub h7; cdec hsub h7
                                      dsimp only [leanTcEtaRecClean] at h7; cstep0 hsub h7
                                      refine wp_scopedLctxExit hsub h7 fun _ _ h7 => by
                                        cdec hsub h7; cdec hsub h7; cstep0 hsub h7; sym => fsteps
                                · intro Jlam hJlam; sym => fsteps; ftactic =>
                                    cstep1 hsub hs lam; by_cases hlm : lam = 0#64
                                    · rw [ite_eq_left hlm] at hs; subst hlm
                                      sym => fsteps; ftactic =>
                                        cstep1 hsub hs vld; by_cases hv : vld = 0#32
                                        · rw [ite_eq_left hv] at hs; subst hv
                                          sym => fsteps_nogrp; ftactic =>
                                            exact wp_tcFail_grp hsub hs fun ec m' he =>
                                              hJlam (false, 0#64, ec, ()) m' he
                                        · rw [ite_eq_right hv] at hs
                                          sym => fsteps_nogrp; ftactic =>
                                            exact wp_tcFail_grp hsub hs fun ec m' he =>
                                              hJlam (false, 0#64, ec, ()) m' he
                                    · rw [ite_eq_right hlm] at hs; sym => fsteps; ftactic =>
                                        exact hs
                        · simp only [hlt, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
                            cstep1 hsub hInv tag; by_cases hpi : tag ≠ 7#32
                            · rw [ite_eq_left hpi] at hInv; dsimp only [leanTcEtaRecClean] at hInv
                              sym => fsteps; ftactic =>
                                cstep0 hsub hInv
                                refine wp_scopedLctxExit hsub hInv fun _ _ hInv => by
                                  cdec hsub hInv; cdec hsub hInv; cstep0 hsub hInv; sym => fsteps
                            rw [ite_eq_right hpi] at hInv; cnot hpi; sym => fsteps; ftactic =>
                              cstep1 hsub hInv bn; cstep1 hsub hInv bd; cstep1 hsub hInv bi
                              cstep1 hsub hInv fvRaw
                              refine wp_adoptExpr_grp hsub hInv
                                (fun ec m' he => by
                                  dsimp only [leanTcEtaRecClean] at he; sym => fsteps; ftactic =>
                                    cstep0 hsub he
                                    refine wp_scopedLctxExit hsub he fun _ _ he => by
                                      cdec hsub he; cdec hsub he; cstep0 hsub he; sym => fsteps)
                                fun m' h6 => ?_
                              sym => fstep; fstep; fsteps_nogrp; ftactic =>
                                refine wp_objVecPush_grp hsub h6 fun fd' fs' fc' okP m7 h7 => ?_
                                by_cases hok : okP = 0#32
                                · rw [ite_eq_left hok] at h7; subst hok
                                  sym => fsteps_nogrp; ftactic =>
                                    refine wp_tcFail_grp hsub h7 fun ec m' he => ?_
                                    dsimp only [leanTcEtaRecClean] at he; cstep0 hsub he
                                    refine wp_scopedLctxExit hsub he fun _ _ he => by
                                      cdec hsub he; cdec hsub he; cstep0 hsub he; sym => fsteps
                                rw [ite_eq_right hok] at h7; sym => fsteps; ftactic =>
                                  cstep1 hsub h7 bb; rcases h7 with ⟨lfv, Rlf, hmlf, h7⟩
                                  sym => fsteps; ftactic =>
                                    clear hmlf; cstep1 hsub h7 instRaw
                                    refine wp_adoptExpr_grp hsub h7
                                      (fun ec m' he => by
                                        dsimp only [leanTcEtaRecClean] at he
                                        sym => fsteps; ftactic =>
                                          cstep0 hsub he
                                          refine wp_scopedLctxExit hsub he fun _ _ he => by
                                            cdec hsub he; cdec hsub he; cstep0 hsub he
                                            sym => fsteps)
                                      fun m' h8 => ?_
                                    sym => fsteps; ftactic =>
                                      cstep1 hsub h8 nxtRaw
                                      refine wp_adoptTcRes_grp hsub h8
                                        (fun ec m' he => by
                                          sym => fsteps; ftactic =>
                                            cdec hsub he; dsimp only [leanTcEtaRecClean] at he
                                            cstep0 hsub he
                                            refine wp_scopedLctxExit hsub he fun _ _ he => by
                                              cdec hsub he; cdec hsub he; cstep0 hsub he
                                              sym => fsteps)
                                        fun m' h9 => ?_
                                      sym => fsteps; ftactic =>
                                        cdec hsub h9; sym => fsteps; ftactic =>
                                          cdec hsub h9
                                          exact ih (n, nxtRaw, fd', fs', fc', i + 1#64) _
                                            (Nat.lt_succ_self n) h9
                · intro J3 hJ3; cstep1 hsub h3 isK; by_cases hik : isK ≠ 0#32
                  · rw [ite_eq_left hik] at h3; sym => fsteps; ftactic => exact h3
                  rw [ite_eq_right hik] at h3; cnot hik; sym => fsteps; ftactic =>
                    cstep1 hsub h3 majInd
                    refine wp_tcHasEta_grp hsub h3
                      (fun ec m' he => by sym => fsteps; ftactic => cstep0 hsub he; sym => fsteps)
                      fun hasE m7 h7 => ?_
                    cases hasE
                    · simp only [Bool.false_eq_true, ↓reduceIte] at h7; sym => fsteps; ftactic =>
                        cstep0 hsub h7; sym => fsteps
                    · simp only [↓reduceIte] at h7; sym => fsteps; ftactic => exact h7
            · rw [ite_eq_left (Or.inl hgt)] at h3; sym => fsteps; ftactic => exact h3

theorem lk_tc_eta_expand_iota_reduce_recursor_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEtaExpandIotaReduceRecSpec Γc xs m Q X →
      Func.wp Γ lk_tc_eta_expand_iota_reduce_recursor.body xs m Q X := by
  dsimp [lk_tc_eta_expand_iota_reduce_recursor]; rintro ⟨tc, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_eta_expand_iota_reduce_recursor_body
  dsimp only [lkTcEtaExpandIotaReduceRecSpec, cWrapExpOE] at h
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

/-- Cleanup tail for `lean__tc_try_eta_struct_core` inside `ScopedLctxCtx`. -/
@[expose] def leanTcEtaStructClean (Γc : Env) (rt tc sh sn tTy sTy ownT ownS : BitVec 64)
    (Q : Post tExpB) (res : Tup Val tExpB) (m : Mem 64) : Prop :=
  cDec Γc rt ownS (cDec Γc rt ownT
    (mScopedLctxExit Γc rt tc sh sn (cDec Γc rt sTy (cDec Γc rt tTy (fun m' => Q res m'))))) m

/-- Field-by-field projection comparison loop of `lean__tc_try_eta_struct_core`. -/
@[expose] def leanTcEtaStructFieldLoop (Γc : Env)
    (rt tc indNm nparams sData sSz ownT : BitVec 64)
    (cleanPost : Tup Val tExpB → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, i, m =>
    if i.ult sSz = true then
      cInc Γc indNm (
      cCall1 Γc "lk_box" t1 i64 (i - nparams, ()) (fun bx =>
      cInc Γc ownT (
      cCall1 Γc "lk_expr_mk_proj" t4 i64 (rt, indNm, bx, ownT, ()) (fun prRaw =>
        mAdoptExpr Γc tc prRaw (fun ec => cleanPost (false, false, ec, ())) (fun pr =>
          mRd64 (sData + i * 8#64) (fun argI =>
          cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, pr, argI, ())
            (fun (ok, eq, err, ()) m1 =>
              if ok = false then cDec Γc rt pr (cleanPost (false, false, err, ())) m1
              else if eq = false then cDec Γc rt pr (cleanPost (true, false, 0#32, ())) m1
              else cDec Γc rt pr
                (leanTcEtaStructFieldLoop Γc rt tc indNm nparams sData sSz ownT cleanPost n
                  (i + 1#64)) m1))))))) m
    else cleanPost (true, true, 0#32, ()) m

/-- Post-eta-expansion phase of `lean__tc_try_eta_struct_core` (collect `own_s` args & compare
fields `nparams..s_args.size()`). -/
@[expose] def leanTcEtaStructPost (Γc : Env)
    (rt tc sh sn indNm nparams tTy sTy ownT ownS : BitVec 64) (Q : Post tExpB) (m : Mem 64) :
    Prop :=
  collectAppArgsSpec Γc rt ownS (fun sData sSz sHd m1 =>
    let cleanPost (res : Tup Val tExpB) :=
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
        (leanTcEtaStructClean Γc rt tc sh sn tTy sTy ownT ownS Q res)
    if sHd = 0#64 then mTcFailOom Γc tc (fun ec => cleanPost (false, false, ec, ())) m1
    else ∃ n : Nat,
      leanTcEtaStructFieldLoop Γc rt tc indNm nparams sData sSz ownT cleanPost n nparams m1) m

/-- Eta-expansion `while (s_type.is_pi())` loop of `lean__tc_try_eta_struct_core`. -/
@[expose] def leanTcEtaStructPiLoop (Γc : Env)
    (rt tc st sh sn indNm nparams tTy t0 s0 : BitVec 64) (Q : Post tExpB) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, sTy, fd, fs, fc, m =>
    let cl (stC fd' fs' oT oS : BitVec 64) (res : Tup Val tExpB) :=
      cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd', fs', ())
        (leanTcEtaStructClean Γc rt tc sh sn tTy stC oT oS Q res)
    cTag Γc sTy (fun tag m1 =>
      if tag = 7#32 then
        cGet Γc sTy 0#32 (fun bn => cGet Γc sTy 1#32 (fun bd =>
        cCall1 Γc "lk_expr_binder_info" t1 i32 (sTy, ()) (fun bi =>
        cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
          (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) (fun xRaw =>
            mAdoptExpr Γc tc xRaw (fun ec => cl sTy fd fs t0 s0 (false, false, ec, ()))
              (fun x =>
                mObjVecPushExpr Γc rt fd fs fc x (fun fd' fs' fc' okP m2 =>
                  if okP = 0#32 then
                    mTcFailOom Γc tc (fun ec => cl sTy fd' fs' t0 s0 (false, false, ec, ())) m2
                  else cGet Γc sTy 2#32 (fun bb =>
                    mRd64 (fd' + (fs' - 1#64) * 8#64) (fun lastX =>
                    cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, bb, lastX, ()) (fun nxtRaw =>
                      mAdoptExpr Γc tc nxtRaw
                        (fun ec => cl sTy fd' fs' t0 s0 (false, false, ec, ()))
                        (fun nxt => cDec Γc rt sTy
                          (leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams tTy t0 s0 Q n
                            nxt fd' fs' fc'))))) m2)))))) m1
      else
        cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, t0, fd, 0#64, fs, ()) (fun ntRaw =>
          mAdoptExpr Γc tc ntRaw (fun ec => cl sTy fd fs 1#64 s0 (false, false, ec, ()))
            (fun nt => cDec Γc rt 1#64 (
              cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, s0, fd, 0#64, fs, ()) (fun nsRaw =>
                mAdoptExpr Γc tc nsRaw (fun ec => cl sTy fd fs nt 1#64 (false, false, ec, ()))
                  (fun ns => cDec Γc rt 1#64 (
                    cCall0 Γc "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                      (leanTcEtaStructPost Γc rt tc sh sn indNm nparams tTy sTy nt ns Q))))))) m1) m

@[expose] def leanTcTryEtaStructCoreSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t0, s0, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (s0, ()) (fun sf =>
    cTag Γc sf (fun sft m1 =>
      if sft ≠ 4#32 then Q (true, false, 0#32, ()) m1
      else mRd64 tc (fun st =>
        cGet Γc sf 0#32 (fun sfNm =>
        mTcFindCinfo Γc tc sfNm (fun sfInfo m2 =>
          if sfInfo = 0#64 then
            mTcFail Γc tc 1#32 s0 0#64 sfNm (fun ec m' => Q (false, false, ec, ()) m') m2
          else cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (sfInfo, ()) (fun isC m3 =>
            if isC = 0#32 then Q (true, false, 0#32, ()) m3
            else cCall1 Γc "lk_cinfo_val" t1 i64 (sfInfo, ()) (fun cv =>
              cCall1 Γc "lk_ctor_val_induct" t1 i64 (cv, ()) (fun indNm =>
              mTcHasEta Γc tc indNm (fun ec m' => Q (false, false, ec, ()) m') (fun hasE m4 =>
                if hasE = false then Q (true, false, 0#32, ()) m4
                else cCall1 Γc "lk_tc_infer" t2 i64 (tc, t0, ()) (fun rawTt =>
                  mAdoptTcRes Γc rt tc rawTt (fun ec m' => Q (false, false, ec, ()) m') (fun tTy =>
                    cCall1 Γc "lk_tc_infer" t2 i64 (tc, s0, ()) (fun rawSt =>
                      mAdoptTcRes Γc rt tc rawSt
                        (fun ec => cDec Γc rt tTy (fun m' => Q (false, false, ec, ()) m'))
                        (fun sTy0 =>
                          cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, tTy, sTy0, ())
                            (fun (ok, eq, err, ()) m5 =>
                              if ok = false then
                                cDec Γc rt sTy0 (cDec Γc rt tTy
                                  (fun m' => Q (false, false, err, ()) m')) m5
                              else if eq = false then
                                cDec Γc rt sTy0 (cDec Γc rt tTy
                                  (fun m' => Q (true, false, 0#32, ()) m')) m5
                              else mScopedLctxEnter Γc tc (fun sh sn =>
                                cCall1 Γc "lk_ctor_val_nparams" t1 i64 (cv, ()) (fun npRaw =>
                                cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npRaw, ()) (fun nparams =>
                                cCall1 Γc "lk_ctor_val_nfields" t1 i64 (cv, ()) (fun nfRaw =>
                                cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (nfRaw, ()) (fun nfields =>
                                cInc Γc t0 (cInc Γc s0 (
                                cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (s0, ())
                                  (fun nArgs m6 =>
                                  if nArgs.ult (nparams + nfields) = true then
                                    ∃ n : Nat,
                                      leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams tTy
                                        t0 s0 Q n sTy0 0#64 0#64 0#64 m6
                                  else leanTcEtaStructPost Γc rt tc sh sn indNm nparams tTy sTy0
                                    t0 s0 Q m6)))))))) m5))))) m4))) m3) m2))) m1)) m

@[expose] def lkTcTryEtaStructCoreSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t0, s0, ()) =>
    cWrapExpB Γc "lean__tc_try_eta_struct_core" t4 tc (fun rt => (rt, tc, t0, s0, ()))

theorem lean__tc_try_eta_struct_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcTryEtaStructCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_try_eta_struct_core.body xs m Q X := by
  dsimp [lean__tc_try_eta_struct_core]; rintro ⟨rt, tc, t0, s0, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_try_eta_struct_core_body; dsimp only [leanTcTryEtaStructCoreSpec] at h
  cstep1 hsub h sf; cstep1 hsub h sft; by_cases hsf : sft ≠ 4#32
  · rw [ite_eq_left hsf] at h; sym => fsteps
  rw [ite_eq_right hsf] at h; cnot hsf; rcases h with ⟨st, Rst, hmst, h⟩
  sym => fsteps; ftactic =>
    clear hmst; cstep1 hsub h sfNm
    refine wp_tcFindCinfo_grp hsub h fun sfInfo m2 h2 => ?_
    by_cases hci : sfInfo = 0#64
    · rw [ite_eq_left hci] at h2; subst hci; sym => fsteps_nogrp; ftactic =>
        refine wp_tcFail_grp hsub h2 fun ec m' he => by sym => fsteps
    rw [ite_eq_right hci] at h2; sym => fsteps; ftactic =>
      cstep1 hsub h2 isC; by_cases hic : isC = 0#32
      · rw [ite_eq_left hic] at h2; subst hic; sym => fsteps
      rw [ite_eq_right hic] at h2; sym => fsteps; ftactic =>
        cstep1 hsub h2 cv; cstep1 hsub h2 indNm
        refine wp_tcHasEta_grp hsub h2
          (fun ec m' he => by sym => fsteps) fun hasE m4 h4 => ?_
        cases hasE
        · simp only [↓reduceIte] at h4; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at h4; sym => fsteps; ftactic =>
          cstep1 hsub h4 rawTt
          refine wp_adoptTcRes_grp hsub h4
            (fun ec m' he => by sym => fsteps) fun m' h5 => ?_
          sym => fsteps; ftactic =>
            cstep1 hsub h5 rawSt
            refine wp_adoptTcRes_grp hsub h5
              (fun ec m' he => by sym => fsteps; ftactic => cdec hsub he; sym => fsteps)
              fun m' h6 => ?_
            sym => fsteps; ftactic =>
              cstepE hsub h6 ok eq err; cases ok
              · simp only [↓reduceIte] at h6; sym => fsteps; ftactic =>
                  cdec hsub h6; cdec hsub h6; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at h6; cases eq
              · simp only [↓reduceIte] at h6; sym => fsteps; ftactic =>
                  cdec hsub h6; cdec hsub h6; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at h6
              rcases h6 with ⟨sh, sn, Rlc, hmlc, h6⟩; sym => fsteps; ftactic =>
                clear hmlc; cstep0 hsub h6; cstep1 hsub h6 npRaw; cstep1 hsub h6 nparams
                cstep1 hsub h6 nfRaw; cstep1 hsub h6 nfields; sym => fsteps; ftactic =>
                cstep0 hsub h6; cstep0 hsub h6
                refine wp_join_group (fun (sTy, ownT, ownS, ()) m7 =>
                  leanTcEtaStructPost Γc rt tc sh sn indNm nparams rawTt sTy ownT ownS Q m7) ?_ ?_
                · rintro _ ⟨sTy, ownT, ownS, ⟨⟩⟩ m7 hp
                  dsimp only [Blocks.get, leanTcEtaStructPost] at hp ⊢
                  refine wp_collectAppArgs_grp hsub hp fun sData sSz sCap sHd m8 h8 => ?_
                  by_cases hhd : sHd = 0#64
                  · rw [ite_eq_left hhd] at h8; subst hhd; sym => fsteps_nogrp; ftactic =>
                      refine wp_tcFail_grp hsub h8 fun ec m' he => ?_
                      cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                      cdec hsub he; cdec hsub he
                      refine wp_scopedLctxExit hsub he fun _ _ he => by
                        cdec hsub he; cdec hsub he; sym => fsteps
                  rw [ite_eq_right hhd] at h8; rcases h8 with ⟨n0, hn0⟩
                  sym => fsteps_nogrp; ftactic =>
                    let cleanP (res : Tup Val tExpB) :=
                      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, sData, ())
                        (leanTcEtaStructClean Γc rt tc sh sn rawTt sTy ownT ownS Q res)
                    refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
                      (fun p => (p.2, ())) (fun p => p.1)
                      (fun p ml => leanTcEtaStructFieldLoop Γc rt tc indNm nparams sData sSz ownT
                        cleanP p.1 p.2 ml)
                      (fun L hL => hL (n0, nparams) _ hn0) ?_
                    rintro L ⟨n, i⟩ ml hInv ih; dsimp only [Blocks.get]
                    cases n with | zero => exact hInv.elim | succ n =>
                    dsimp only [leanTcEtaStructFieldLoop] at hInv; cases hlt : i.ult sSz
                    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hInv
                      dsimp only [cleanP] at hInv
                      sym => fsteps; ftactic =>
                        cstep0 hsub hInv; dsimp only [leanTcEtaStructClean] at hInv
                        cdec hsub hInv; cdec hsub hInv
                        refine wp_scopedLctxExit hsub hInv fun _ _ hInv => by
                          cdec hsub hInv; cdec hsub hInv; sym => fsteps
                    simp only [hlt, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
                      cstep0 hsub hInv; sym => fsteps; ftactic =>
                        cstep1 hsub hInv bx; cstep0 hsub hInv; cstep1 hsub hInv prRaw
                        refine wp_adoptExpr_grp hsub hInv
                          (fun ec m' he => by
                            dsimp only [cleanP] at he; sym => fsteps; ftactic =>
                              cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                              cdec hsub he; cdec hsub he
                              refine wp_scopedLctxExit hsub he fun _ _ he => by
                                cdec hsub he; cdec hsub he; sym => fsteps)
                          fun m' h9 => ?_
                        rcases h9 with ⟨argI, Ra, hma, h9⟩; sym => fsteps; ftactic =>
                          clear hma; cstepE hsub h9 okA eqA errA; cases okA
                          · simp only [↓reduceIte] at h9
                            dsimp only [cleanP] at h9; sym => fsteps; ftactic =>
                              cdec hsub h9; cstep0 hsub h9; dsimp only [leanTcEtaStructClean] at h9
                              cdec hsub h9; cdec hsub h9
                              refine wp_scopedLctxExit hsub h9 fun _ _ h9 => by
                                cdec hsub h9; cdec hsub h9; sym => fsteps
                          simp only [Bool.true_eq_false, ↓reduceIte] at h9; cases eqA
                          · simp only [↓reduceIte] at h9
                            dsimp only [cleanP] at h9; sym => fsteps; ftactic =>
                              cdec hsub h9; cstep0 hsub h9; dsimp only [leanTcEtaStructClean] at h9
                              cdec hsub h9; cdec hsub h9
                              refine wp_scopedLctxExit hsub h9 fun _ _ h9 => by
                                cdec hsub h9; cdec hsub h9; sym => fsteps
                          simp only [Bool.true_eq_false, ↓reduceIte] at h9
                          sym => fsteps; ftactic =>
                            cdec hsub h9; exact ih (n, i + 1#64) _ (Nat.lt_succ_self n) h9
                · intro J6 hJ6; cstep1 hsub h6 nArgs; cases hlt : nArgs.ult (nparams + nfields)
                  · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h6
                    sym => fsteps; ftactic => exact h6
                  simp only [hlt, ↓reduceIte] at h6; rcases h6 with ⟨n0, hn0⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_while_record_mem (ts := t4)
                      (α := Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
                      (fun p => (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ())) (fun p => p.1)
                      (fun p ml => leanTcEtaStructPiLoop Γc rt tc st sh sn indNm nparams rawTt
                        t0 s0 Q p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ml)
                      (fun L hL => hL (n0, rawSt, 0#64, 0#64, 0#64) _ hn0) ?_
                    rintro L ⟨n, sTy, fd, fs, fc⟩ ml hInv ih; dsimp only [Blocks.get]
                    cases n with | zero => exact hInv.elim | succ n =>
                    dsimp only [leanTcEtaStructPiLoop] at hInv; cstep1 hsub hInv tag
                    by_cases hpi : tag = 7#32
                    · rw [ite_eq_left hpi] at hInv; subst hpi; sym => fsteps; ftactic =>
                        cstep1 hsub hInv bn; cstep1 hsub hInv bd; cstep1 hsub hInv bi
                        cstep1 hsub hInv xRaw
                        refine wp_adoptExpr_grp hsub hInv
                          (fun ec m' he => by
                            sym => fsteps; ftactic =>
                              cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                              cdec hsub he; cdec hsub he
                              refine wp_scopedLctxExit hsub he fun _ _ he => by
                                cdec hsub he; cdec hsub he; sym => fsteps)
                          fun m' h7 => ?_
                        sym => fstep; fstep; fsteps_nogrp; ftactic =>
                          refine wp_objVecPush_grp hsub h7 fun fd' fs' fc' okP m8 h8 => ?_
                          by_cases hok : okP = 0#32
                          · rw [ite_eq_left hok] at h8; subst hok; sym => fsteps_nogrp; ftactic =>
                              refine wp_tcFail_grp hsub h8 fun ec m' he => ?_
                              cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                              cdec hsub he; cdec hsub he
                              refine wp_scopedLctxExit hsub he fun _ _ he => by
                                cdec hsub he; cdec hsub he; sym => fsteps
                          rw [ite_eq_right hok] at h8; sym => fsteps; ftactic =>
                            cstep1 hsub h8 bb; rcases h8 with ⟨lx, Rlx, hmlx, h8⟩
                            sym => fsteps; ftactic =>
                              clear hmlx; cstep1 hsub h8 nxtRaw
                              refine wp_adoptExpr_grp hsub h8
                                (fun ec m' he => by
                                  sym => fsteps; ftactic =>
                                    cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                                    cdec hsub he; cdec hsub he
                                    refine wp_scopedLctxExit hsub he fun _ _ he => by
                                      cdec hsub he; cdec hsub he; sym => fsteps)
                                fun m' h9 => ?_
                              sym => fsteps; ftactic =>
                                cdec hsub h9; sym => fsteps; ftactic =>
                                  exact ih (n, nxtRaw, fd', fs', fc') _ (Nat.lt_succ_self n) h9
                    · rw [ite_eq_right hpi] at hInv; sym => fsteps; ftactic =>
                        cstep1 hsub hInv ntRaw
                        refine wp_adoptExpr_grp hsub hInv
                          (fun ec m' he => by
                            sym => fsteps; ftactic =>
                              cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                              cdec hsub he; cdec hsub he
                              refine wp_scopedLctxExit hsub he fun _ _ he => by
                                cdec hsub he; cdec hsub he; sym => fsteps)
                          fun m' h7 => ?_
                        sym => fsteps; ftactic =>
                          cdec hsub h7; sym => fsteps; ftactic =>
                            cstep1 hsub h7 nsRaw
                            refine wp_adoptExpr_grp hsub h7
                              (fun ec m' he => by
                                sym => fsteps; ftactic =>
                                  cstep0 hsub he; dsimp only [leanTcEtaStructClean] at he
                                  cdec hsub he; cdec hsub he
                                  refine wp_scopedLctxExit hsub he fun _ _ he => by
                                    cdec hsub he; cdec hsub he; sym => fsteps)
                              fun m' h8 => ?_
                            sym => fsteps; ftactic =>
                              cdec hsub h8; sym => fsteps; ftactic =>
                                cstep0 hsub h8; exact hJ6 (sTy, ntRaw, nsRaw, ()) _ h8

theorem lk_tc_try_eta_struct_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcTryEtaStructCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_try_eta_struct_core.body xs m Q X := by
  dsimp [lk_tc_try_eta_struct_core]; rintro ⟨tc, t0, s0, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_try_eta_struct_core_body
  dsimp only [lkTcTryEtaStructCoreSpec, cWrapExpB] at h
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

end

private theorem lkTcDefEqWp1_std3_bundle : True := by
  let _ := @wp_tcFail_grp; let _ := @wp_adoptExpr_grp; let _ := @wp_adoptTcRes_grp
  let _ := @wp_adoptTcOptRes_grp; let _ := @wp_collectAppArgs_grp; let _ := @wp_objVecPush_grp
  let _ := @wp_tcFindCinfo_grp; let _ := @wp_tcGetCinfo_grp; let _ := @wp_tcHasEta_grp
  let _ := @wp_tcExprEqv_grp; let _ := @wp_scopedLctxExit
  let _ := @lean__tc_is_def_eq_app_wp; let _ := @lk_tc_is_def_eq_app_wp
  let _ := @lean__tc_try_eta_expansion_core_wp; let _ := @lk_tc_try_eta_expansion_core_wp
  let _ := @lean__tc_is_def_eq_binding_wp; let _ := @lk_tc_is_def_eq_binding_wp
  let _ := @lean__tc_eta_expand_iota_reduce_recursor_wp
  let _ := @lk_tc_eta_expand_iota_reduce_recursor_wp
  let _ := @lean__tc_try_eta_struct_core_wp; let _ := @lk_tc_try_eta_struct_core_wp
  trivial

#assert_std3 lkTcDefEqWp1_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
