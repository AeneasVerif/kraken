/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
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
# `DefEq.lean` Cyclic `c0++1` FrameCalc WP Proofs — Part 2 (`8` fns)

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`) completion of `TypeChecker/DefEq.lean` FrameCalc V2.10 `Func.wp Γ` verification
closing ALL remaining `20` `DefEq.lean` functions (`36/36 = 100%` together with `EngineWpCore` +
`EngineWpCore2`):
1. `lean__tc_lazy_delta_reduction_step` + `lk_tc_lazy_delta_reduction_step`
2. `lean__tc_lazy_delta_reduction` + `lk_tc_lazy_delta_reduction`
3. `lean__tc_lazy_delta_proj_reduction` + `lk_tc_lazy_delta_proj_reduction`
4. `lean__tc_is_unit_like` + `lk_tc_is_unit_like`
5. `lean__tc_is_def_eq_core` + `lk_tc_is_def_eq_core`
6. Composable `lkTcDefEqExtStepEnv` (matching `EngineWpCore2.lkTcCoreStepEnv`), closed cyclic
   `20`-fn `LinkRec.ModuleRecOk` (`lkTcDefEqExtRecMod`), `LkTcDefEqWpCert`, concrete finite-`Mem 64`
   non-vacuity witnesses (`nv_*`), and `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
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
    throwError "TypeChecker.EngineWpDefEq2 leaked forbidden imports: {bad.toList}"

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

local macro "crexit" hs:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _, hkr⟩ := $hs; sym => fsteps; ftactic => apply hkr; framecalc))

public section

/-! ## 1. Part 2 Pure-Lean PHOAS Stepping Lemmas -/

private theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} {P R : Mem 64 → Prop}
    (h : ∀ m', P m' → R m') (hm : P m) (hk : R m → wp Γ Q X e m) : wp Γ Q X e m :=
  hk (h m hm)

/-- `lean::tc_is_prop_call(tc, e)` combinator. -/
@[expose] def mTcIsPropCall (Γc : Env) (tc e : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_is_prop" t2 i32 (tc, e, ()) (fun p m1 =>
    if p = 2#32 then mTcErrCode Γc tc 13#32 onErr m1
    else onOk (decide (p = 1#32)) m1) m

/-- `bname::eq(pool, a, b)` short-circuiting pointer/value equality combinator. -/
@[expose] def mNameEq (Γc : Env) (pool a b : BitVec 64)
    (k : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if a = b then k true m
  else cCall1 Γc "lk_name_eq" t3 i32 (pool, a, b, ()) (fun r => k (decide (r ≠ 0#32))) m

/-- Pure-Lean stepping theorem for `mTcErrCode Γc tc fallback` group. -/
theorem wp_tcErrCode_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs} {X : XPost}
    {tc : BitVec 64} {fallback : BitVec 32} {m : Mem 64} {h0 : InlineHint}
    {k : BitVec 32 → Mem 64 → Prop} {body : Tup Val [i32] → Expr Val Cont rs}
    (h : mTcErrCode Γc tc fallback k m)
    (hbody : ∀ ec m', k ec m' → wp Γ Q X (body (ec, ())) m') :
    wp Γ Q X
      (.group (sig := [[i32]]) (fun _ => .cons body .nil) fun (J, ()) =>
        .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
        .load i32 (.var a0) fun e0 =>
        .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
        .jnz (.var c0)
          (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
           .load i32 (.var a1) fun e1 => .jump J (.var e1, ()))
          (.call "lk_tc_set_err" (hint := h0) (as := [i64, i32, i64, i64, i64]) (bs := [])
            (.var tc, .imm fallback, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
            .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) => .jump J (.var ec, ())) .nil)
              fun (J2, ()) =>
              .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
              .load i32 (.var a2) fun v2 =>
              .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
              .jnz (.var c2)
                (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                 .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                (.jump J2 (.imm fallback, ())))) m := by
  refine wp_join_group (fun (ec, ()) m' => k ec m') (fun _ ⟨ec, ⟨⟩⟩ m' hk => hbody ec m' hk) ?_
  intro J hJ; dsimp only [mTcErrCode] at h
  rcases h with ⟨e0, Re0, hme0, h⟩; by_cases he0 : e0 ≠ 0#32
  · rw [ite_eq_left he0] at h; sym => fsteps
  · rw [ite_eq_right he0] at h; cnot he0; sym => fsteps; ftactic =>
      clear hme0; exact wp_tcFail_grp hsub h fun ec m' hk => hJ (ec, ()) m' hk

/-- Pure-Lean stepping theorem for `lean::tc_unfold_whnf_core(tc, e)` group. -/
theorem wp_tcUnfoldWhnfCore_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc e : BitVec 64} {m : Mem 64} {h0 h1 h2 h3 h4 h5 h6 h7 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {body : Tup Val tExpE → Expr Val Cont rs}
    (h : mTcUnfoldWhnfCore Γc rt tc e onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, 0#64, ec, ())) m')
    (hOk : ∀ w m', onOk w m' → wp Γ Q X (body (true, w, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpE]) (fun _ => .cons body .nil) fun (J, ()) =>
        .call "lk_tc_unfold_definition" (hint := h0) (as := t2) (bs := t1) (.var tc, .var e, ())
          fun (rawU, ()) =>
        .group (sig := [tExpE]) (fun _ => .cons (fun (p14, p15, p16, ()) =>
          .jnz (.var p14)
            (.group (sig := [tExpE]) (fun _ => .cons (fun _ =>
              .call "lk_tc_whnf_core" (hint := h1) (as := t2ii) (bs := t1)
                (.var tc, .var p15, .imm 0#32, .imm 1#32, ()) fun (rawW, ()) =>
              .group (sig := [tExpE]) (fun _ => .cons (fun (p21, p22, p23, ()) =>
                .call "lk_dec" (hint := h2) (as := t2) (bs := [i32]) (.var rt, .var p15, ())
                  fun _ => .jump J (.var p21, .var p22, .var p23, ())) .nil) fun (Jw, ()) =>
                .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
                .load i32 (.var a0) fun e0 =>
                .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
                .jnz (.var c0)
                  (.group (sig := [[]]) (fun _ => .cons (fun () =>
                    .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                    .load i32 (.var a1) fun e1 =>
                    .jump Jw (.imm false, .imm 0#64, .var e1, ())) .nil) fun (J1, ()) =>
                    .let_ ⟨.cmp .ne i64, (.var rawW, .imm 0#64, ())⟩ fun (cr, ()) =>
                    .jnz (.var cr)
                      (.call "lk_dec" (hint := h3) (as := t2) (bs := [i32]) (.var rt, .var rawW, ())
                        fun _ => .jump J1 ())
                      (.jump J1 ()))
                  (.let_ ⟨.cmp .eq i64, (.var rawW, .imm 0#64, ())⟩ fun (cr0, ()) =>
                    .jnz (.var cr0)
                      (.call "lk_tc_set_err" (hint := h4) (as := [i64, i32, i64, i64, i64])
                        (bs := []) (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ())
                        fun () =>
                        .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                          .jump Jw (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                          .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                          .load i32 (.var a2) fun v2 =>
                          .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
                          .jnz (.var c2)
                            (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                             .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                            (.jump J2 (.imm 15#32, ())))
                      (.jump Jw (.imm true, .var rawW, .imm 0#32, ())))) .nil) fun (Jm, ()) =>
              .jnz (.var p14) (.jump Jm (.imm false, .imm 0#64, .imm 0#32, ()))
                (.jump Jm (.var p14, .var p15, .var p16, ())))
            (.group (sig := [[]]) (fun _ => .cons (fun () =>
              .jump J (.imm false, .imm 0#64, .var p16, ())) .nil) fun (Je, ()) =>
              .jnz (.var p14)
                (.call "lk_dec" (hint := h5) (as := t2) (bs := [i32]) (.var rt, .var p15, ())
                  fun _ => .jump Je ())
                (.jump Je ()))) .nil) fun (Ju, ()) =>
          .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
          .load i32 (.var a0) fun e0 =>
          .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
          .jnz (.var c0)
            (.group (sig := [[]]) (fun _ => .cons (fun () =>
              .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
              .load i32 (.var a1) fun e1 =>
              .jump Ju (.imm false, .imm 0#64, .var e1, ())) .nil) fun (J1, ()) =>
              .let_ ⟨.cmp .ne i64, (.var rawU, .imm 0#64, ())⟩ fun (cr, ()) =>
              .jnz (.var cr)
                (.call "lk_dec" (hint := h6) (as := t2) (bs := [i32]) (.var rt, .var rawU, ())
                  fun _ => .jump J1 ())
                (.jump J1 ()))
            (.let_ ⟨.cmp .eq i64, (.var rawU, .imm 0#64, ())⟩ fun (cr0, ()) =>
              .jnz (.var cr0)
                (.call "lk_tc_set_err" (hint := h7) (as := [i64, i32, i64, i64, i64])
                  (bs := []) (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                  .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
                    .jump Ju (.imm false, .imm 0#64, .var ec, ())) .nil) fun (J2, ()) =>
                    .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                    .load i32 (.var a2) fun v2 =>
                    .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
                    .jnz (.var c2)
                      (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                       .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                      (.jump J2 (.imm 15#32, ())))
                (.jump Ju (.imm true, .var rawU, .imm 0#32, ())))) m := by
  refine wp_join_group (fun (ok, w, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk w m' else w = 0#64 ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, w, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk w m' hp
  · intro J hJ; dsimp only [mTcUnfoldWhnfCore] at h; cstep1 hsub h rawU
    refine wp_adoptTcRes_grp hsub h
      (fun ec m' he => by sym => fsteps; ftactic => exact ⟨rfl, he⟩) fun m' h1 => ?_
    sym => fsteps; ftactic =>
      cstep1 hsub h1 rawW
      refine wp_adoptTcRes_grp hsub h1
        (fun ec m' he => by cdec hsub he; exact hJ (false, 0#64, ec, ()) _ ⟨rfl, he⟩)
        fun m' h2 => by cdec hsub h2; exact hJ (true, rawW, 0#32, ()) _ ⟨rfl, h2⟩

/-- Pure-Lean stepping theorem for `lean::tc_pset_contains_call(tc, ps, a, b)`. -/
theorem wp_tcPsetContains_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc ps a b : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    {body : Tup Val tExpB → Expr Val Cont rs}
    (h : mTcPsetContains Γc rt tc ps a b onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, false, ec, ())) m')
    (hOk : ∀ r m', onOk r m' → wp Γ Q X (body (true, r, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpB]) (fun _ => .cons body .nil) fun (J, ()) =>
        .load i64 (.var tc) fun st =>
        .let_ ⟨.add i64, (.var st, .imm 8#64, ())⟩ fun (ap, ()) =>
        .load i64 (.var ap) fun pool =>
        .call "lk_expr_pset_contains" (hint := h0) (as := t5) (bs := [i32])
          (.var rt, .var pool, .var ps, .var a, .var b, ()) fun (r, ()) =>
        .let_ ⟨.cmp .eq i32, (.var r, .imm 2#32, ())⟩ fun (c2, ()) =>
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
          (.let_ ⟨.cmp .ne i32, (.var r, .imm 0#32, ())⟩ fun (cne, ()) =>
           .jump J (.imm true, .var cne, .imm 0#32, ()))) m := by
  refine wp_join_group (fun (ok, r, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk r m' else r = false ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, r, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk r m' hp
  · intro J hJ; dsimp only [mTcPsetContains] at h
    rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩; sym => fsteps; ftactic =>
      clear hm1 hm2; cstep1 hsub h r; by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h; subst hr2; sym => fsteps; ftactic =>
          exact wp_tcFail_grp hsub h fun ec m' he => hJ (false, false, ec, ()) m' ⟨rfl, he⟩
      · rw [ite_eq_right hr2] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩

/-- Pure-Lean stepping theorem for `lean::tc_pset_insert_call(tc, ps, a, b)`. -/
theorem wp_tcPsetInsert_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc ps a b : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    {body : Tup Val [.bool, i32] → Expr Val Cont rs}
    (h : mTcPsetInsert Γc rt tc ps a b onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, ec, ())) m')
    (hOk : ∀ m', onOk m' → wp Γ Q X (body (true, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [[.bool, i32]]) (fun _ => .cons body .nil) fun (J, ()) =>
        .load i64 (.var tc) fun st =>
        .let_ ⟨.add i64, (.var st, .imm 8#64, ())⟩ fun (ap, ()) =>
        .load i64 (.var ap) fun pool =>
        .call "lk_expr_pset_insert" (hint := h0) (as := t5) (bs := [i32])
          (.var rt, .var pool, .var ps, .var a, .var b, ()) fun (r, ()) =>
        .let_ ⟨.cmp .eq i32, (.var r, .imm 2#32, ())⟩ fun (c2, ()) =>
        .jnz (.var c2)
          (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
            (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
            .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
              .jump J (.imm false, .var ec, ())) .nil) fun (J2, ()) =>
              .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
              .load i32 (.var a1) fun v1 =>
              .let_ ⟨.cmp .ne i32, (.var v1, .imm 0#32, ())⟩ fun (c1, ()) =>
              .jnz (.var c1)
                (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                 .load i32 (.var a2) fun v2 => .jump J2 (.var v2, ()))
                (.jump J2 (.imm 15#32, ())))
          (.jump J (.imm true, .imm 0#32, ()))) m := by
  refine wp_join_group (fun (ok, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk m' else onErr ec m') ?_ ?_
  · rintro _ ⟨ok, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk m' hp
  · intro J hJ; dsimp only [mTcPsetInsert] at h
    rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩; sym => fsteps; ftactic =>
      clear hm1 hm2; cstep1 hsub h r; by_cases hr2 : r = 2#32
      · rw [ite_eq_left hr2] at h; subst hr2; sym => fsteps; ftactic =>
          exact wp_tcFail_grp hsub h fun ec m' he => hJ (false, ec, ()) m' he
      · rw [ite_eq_right hr2] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩

/-- Pure-Lean stepping theorem for `lean::tc_level_list_equiv_call(tc, ls1, ls2)`. -/
theorem wp_tcLevelListEquiv_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {tc ls1 ls2 : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    {body : Tup Val tExpB → Expr Val Cont rs}
    (h : mTcLevelListEquiv Γc tc ls1 ls2 onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, false, ec, ())) m')
    (hOk : ∀ eq m', onOk eq m' → wp Γ Q X (body (true, eq, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpB]) (fun _ => .cons body .nil) fun (J, ()) =>
        .call "lk_tc_level_list_equiv" (hint := h0) (as := t3) (bs := [i32])
          (.var tc, .var ls1, .var ls2, ()) fun (r, ()) =>
        .let_ ⟨.cmp .eq i32, (.var r, .imm 2#32, ())⟩ fun (c2, ()) =>
        .jnz (.var c2)
          (.group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
            .jump J (.imm false, .imm false, .var ec, ())) .nil) fun (Je, ()) =>
            .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
            .load i32 (.var a0) fun e0 =>
            .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
            .jnz (.var c0)
              (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
               .load i32 (.var a1) fun e1 => .jump Je (.var e1, ()))
              (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
                (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) => .jump Je (.var ec, ()))
                  .nil) fun (J2, ()) =>
                  .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                  .load i32 (.var a2) fun v2 =>
                  .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
                  .jnz (.var c2)
                    (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                     .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                    (.jump J2 (.imm 15#32, ()))))
          (.let_ ⟨.cmp .eq i32, (.var r, .imm 1#32, ())⟩ fun (c1, ()) =>
           .jump J (.imm true, .var c1, .imm 0#32, ()))) m := by
  refine wp_join_group (fun (ok, eq, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk eq m' else eq = false ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, eq, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk eq m' hp
  · intro J hJ; dsimp only [mTcLevelListEquiv] at h; cstep1 hsub h r; by_cases hr2 : r = 2#32
    · rw [ite_eq_left hr2] at h; subst hr2; sym => fsteps_nogrp; ftactic =>
        exact wp_tcErrCode_grp hsub h fun ec m' he => hJ (false, false, ec, ()) m' ⟨rfl, he⟩
    · rw [ite_eq_right hr2] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩

/-- Pure-Lean stepping theorem for `lean::tc_is_prop_call(tc, e)` group. -/
theorem wp_tcIsPropCall_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {tc e : BitVec 64} {m : Mem 64} {h0 h1 : InlineHint}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    {body : Tup Val tExpB → Expr Val Cont rs}
    (h : mTcIsPropCall Γc tc e onErr onOk m)
    (hErr : ∀ ec m', onErr ec m' → wp Γ Q X (body (false, false, ec, ())) m')
    (hOk : ∀ p m', onOk p m' → wp Γ Q X (body (true, p, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [tExpB]) (fun _ => .cons body .nil) fun (J, ()) =>
        .call "lk_tc_is_prop" (hint := h0) (as := t2) (bs := [i32]) (.var tc, .var e, ())
          fun (r, ()) =>
        .let_ ⟨.cmp .eq i32, (.var r, .imm 2#32, ())⟩ fun (c2, ()) =>
        .jnz (.var c2)
          (.group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
            .jump J (.imm false, .imm false, .var ec, ())) .nil) fun (Je, ()) =>
            .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
            .load i32 (.var a0) fun e0 =>
            .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (c0, ()) =>
            .jnz (.var c0)
              (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
               .load i32 (.var a1) fun e1 => .jump Je (.var e1, ()))
              (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
                (.var tc, .imm 13#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) => .jump Je (.var ec, ()))
                  .nil) fun (J2, ()) =>
                  .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                  .load i32 (.var a2) fun v2 =>
                  .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
                  .jnz (.var c2)
                    (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                     .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                    (.jump J2 (.imm 13#32, ()))))
          (.let_ ⟨.cmp .eq i32, (.var r, .imm 1#32, ())⟩ fun (c1, ()) =>
           .jump J (.imm true, .var c1, .imm 0#32, ()))) m := by
  refine wp_join_group (fun (ok, p, ec, ()) m' =>
    if ok then ec = 0#32 ∧ onOk p m' else p = false ∧ onErr ec m') ?_ ?_
  · rintro _ ⟨ok, p, ec, ⟨⟩⟩ m' hp; cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩
      exact hErr ec m' hp
    · simp only [↓reduceIte] at hp; rcases hp with ⟨rfl, hp⟩; exact hOk p m' hp
  · intro J hJ; dsimp only [mTcIsPropCall] at h; cstep1 hsub h r; by_cases hr2 : r = 2#32
    · rw [ite_eq_left hr2] at h; subst hr2; sym => fsteps_nogrp; ftactic =>
        exact wp_tcErrCode_grp hsub h fun ec m' he => hJ (false, false, ec, ()) m' ⟨rfl, he⟩
    · rw [ite_eq_right hr2] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩

/-- Pure-Lean stepping theorem for `bname::eq(pool, a, b)` group. -/
theorem wp_nameEq_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool a b : BitVec 64} {m : Mem 64} {h0 : InlineHint}
    {k : Bool → Mem 64 → Prop} {body : Tup Val [.bool] → Expr Val Cont rs}
    (h : mNameEq Γc pool a b k m)
    (hbody : ∀ eq m', k eq m' → wp Γ Q X (body (eq, ())) m') :
    wp Γ Q X
      (.group (sig := [[.bool]]) (fun _ => .cons body .nil) fun (J, ()) =>
        .let_ ⟨.cmp .eq i64, (.var a, .var b, ())⟩ fun (ceq, ()) =>
        .jnz (.var ceq)
          (.jump J (.imm true, ()))
          (.call "lk_name_eq" (hint := h0) (as := t3) (bs := [i32]) (.var pool, .var a, .var b, ())
            fun (r, ()) =>
           .let_ ⟨.cmp .ne i32, (.var r, .imm 0#32, ())⟩ fun (cne, ()) =>
           .jnz (.var cne) (.jump J (.imm true, ())) (.jump J (.imm false, ())))) m := by
  refine wp_join_group (fun (eq, ()) m' => k eq m') (fun _ ⟨eq, ⟨⟩⟩ m' hk => hbody eq m' hk) ?_
  intro J hJ; dsimp only [mNameEq] at h; by_cases hab : a = b
  · rw [ite_eq_left hab] at h; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at h; sym => fsteps; ftactic =>
      cstep1 hsub h r; by_cases hr : r ≠ 0#32
      · simp only [hr] at h; sym => fsteps
      · simp only [hr, decide_false] at h; cnot hr; sym => fsteps

/-- Pure-Lean stepping theorem for `ScopedRecDepth guard(tc); TRY_VOID(tc_expect_guard(tc, ok))`. -/
theorem wp_scopedRecDepth_grp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {tc : BitVec 64} {m : Mem 64} {h0 h1 h2 : InlineHint}
    {onFail : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    {body : Tup Val [i64, i32, i32] → Tup Val [.bool, i32] → Expr Val Cont rs}
    (h : scopedRecDepthEnter Γc tc (mTcErrCode Γc tc 14#32 onFail) onOk m)
    (hFail : ∀ ec m', onFail ec m' →
      wp Γ Q X (body (tc, 0#32, 0#32, ()) (false, ec, ())) m')
    (hOk : ∀ m', onOk m' →
      wp Γ Q X (body (tc, 1#32, 0#32, ()) (true, 0#32, ())) m') :
    wp Γ Q X
      (.group (sig := [[i64, i32, i32]]) (fun _ => .cons (fun g =>
        .group (sig := [[.bool, i32]]) (fun _ => .cons (body g) .nil) fun (J1, ()) =>
          .let_ ⟨.cmp .eq i32, (.var g.2.1, .imm 0#32, ())⟩ fun (c0, ()) =>
          .jnz (.var c0)
            (.group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) =>
              .jump J1 (.imm false, .var ec, ())) .nil) fun (Je, ()) =>
              .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
              .load i32 (.var a0) fun e0 =>
              .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (ce, ()) =>
              .jnz (.var ce)
                (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a1, ()) =>
                 .load i32 (.var a1) fun e1 => .jump Je (.var e1, ()))
                (.call "lk_tc_set_err" (hint := h0) (as := [i64, i32, i64, i64, i64]) (bs := [])
                  (.var tc, .imm 14#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                  .group (sig := [[i32]]) (fun _ => .cons (fun (ec, ()) => .jump Je (.var ec, ()))
                    .nil) fun (J2, ()) =>
                    .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a2, ()) =>
                    .load i32 (.var a2) fun v2 =>
                    .let_ ⟨.cmp .ne i32, (.var v2, .imm 0#32, ())⟩ fun (c2, ()) =>
                    .jnz (.var c2)
                      (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a3, ()) =>
                       .load i32 (.var a3) fun v3 => .jump J2 (.var v3, ()))
                      (.jump J2 (.imm 14#32, ()))))
            (.jump J1 (.imm true, .imm 0#32, ()))) .nil) fun (Jg, ()) =>
        .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun (a0, ()) =>
        .load i32 (.var a0) fun e0 =>
        .let_ ⟨.cmp .ne i32, (.var e0, .imm 0#32, ())⟩ fun (ce, ()) =>
        .jnz (.var ce)
          (.jump Jg (.var tc, .imm 0#32, .imm 0#32, ()))
          (.let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (ar, ()) =>
           .load i64 (.var ar) fun rd =>
           .let_ ⟨.add i64, (.var tc, .imm 56#64, ())⟩ fun (am, ()) =>
           .load i64 (.var am) fun mx =>
           .let_ ⟨.cmp .uge i64, (.var rd, .var mx, ())⟩ fun (cge, ()) =>
           .jnz (.var cge)
             (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
               (.var tc, .imm 14#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
               .jump Jg (.var tc, .imm 0#32, .imm 0#32, ()))
             (.let_ ⟨.add i64, (.var tc, .imm 64#64, ())⟩ fun (af, ()) =>
              .load i64 (.var af) fun fl =>
              .let_ ⟨.cmp .eq i64, (.var fl, .imm 0#64, ())⟩ fun (cf0, ()) =>
              .jnz (.var cf0)
                (.call "lk_tc_set_err" (hint := h2) (as := [i64, i32, i64, i64, i64]) (bs := [])
                  (.var tc, .imm 17#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun () =>
                  .jump Jg (.var tc, .imm 0#32, .imm 0#32, ()))
                (.let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (ar2, ()) =>
                 .load i64 (.var ar2) fun rd2 =>
                 .let_ ⟨.add i64, (.var rd2, .imm 1#64, ())⟩ fun (rd3, ()) =>
                 .let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (ar3, ()) =>
                 .store (t := i64) (.var rd3) (.var ar3)
                 (.let_ ⟨.add i64, (.var tc, .imm 64#64, ())⟩ fun (af2, ()) =>
                  .load i64 (.var af2) fun fl2 =>
                  .let_ ⟨.sub i64, (.var fl2, .imm 1#64, ())⟩ fun (fl3, ()) =>
                  .let_ ⟨.add i64, (.var tc, .imm 64#64, ())⟩ fun (af3, ()) =>
                  .store (t := i64) (.var fl3) (.var af3)
                  (.jump Jg (.var tc, .imm 1#32, .imm 0#32, ()))))))) m := by
  refine wp_join_group (fun (pTc, pOk, pPad, ()) m1 =>
    pTc = tc ∧ pPad = 0#32 ∧
    ((pOk = 0#32 ∧ mTcErrCode Γc tc 14#32 onFail m1) ∨ (pOk = 1#32 ∧ onOk m1))) ?_ ?_
  · rintro _ ⟨pTc, pOk, pPad, ⟨⟩⟩ m1 ⟨rfl, rfl, (⟨rfl, hf⟩ | ⟨rfl, ho⟩)⟩
    · refine wp_join_group (fun (ok, ec, ()) m' => ok = false ∧ onFail ec m') ?_ ?_
      · rintro _ ⟨ok, ec, ⟨⟩⟩ m' ⟨rfl, hf'⟩; exact hFail ec m' hf'
      · intro J1 hJ1; sym => fsteps_nogrp; ftactic =>
          exact wp_tcErrCode_grp hsub hf fun ec m' hf' => hJ1 (false, ec, ()) m' ⟨rfl, hf'⟩
    · refine wp_join_group (fun (ok, ec, ()) m' => ok = true ∧ ec = 0#32 ∧ onOk m') ?_ ?_
      · rintro _ ⟨ok, ec, ⟨⟩⟩ m' ⟨rfl, rfl, ho'⟩; exact hOk m' ho'
      · intro J1 hJ1; sym => fsteps; ftactic => exact ⟨rfl, rfl, ho⟩
  · intro Jg hJg; dsimp only [scopedRecDepthEnter] at h
    rcases h with ⟨err, Re, hme, h⟩; by_cases herr : err ≠ 0#32
    · rw [ite_eq_left herr] at h; sym => fsteps; ftactic => exact ⟨rfl, rfl, Or.inl ⟨rfl, h⟩⟩
    rw [ite_eq_right herr] at h; cnot herr; rcases h with ⟨rd, mx, fl, Rr, hmr, h⟩
    cases hult : rd.ult mx
    · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
        clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, rfl, Or.inl ⟨rfl, h⟩⟩
    · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h; by_cases hfl : fl = 0#64
      · rw [ite_eq_left hfl] at h; subst hfl; sym => fsteps; ftactic =>
          clear hme hmr; cstep0 hsub h
          exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, rfl, Or.inl ⟨rfl, h⟩⟩
      · rw [ite_eq_right hfl] at h; sym => fsteps; ftactic =>
          clear hme; exact ⟨rfl, rfl, Or.inr ⟨rfl, h _ (by framecalc)⟩⟩

/-! ## 2. `DefEq.lean` Part 2 Specs & FrameCalc WP Proofs (`10` fns) -/

/-- Post-unfold `tc_quick_is_def_eq` tail of `lean__tc_lazy_delta_reduction_step`. -/
@[expose] def leanTcDeltaStepQuick (Γc : Env) (rt tc a b : BitVec 64) (Q : Post tDeltaRes)
    (m : Mem 64) : Prop :=
  cCall Γc "lean__tc_quick_is_def_eq" t4 tExpU (rt, tc, a, b, ()) (fun (ok, q, err, ()) m1 =>
    if ok = false then cDec1N Γc rt 4 (fun m' => Q (a, b, 4#32, err, ()) m') m1
    else if q = 1#32 then cDec1N Γc rt 4 (fun m' => Q (a, b, 2#32, 0#32, ()) m') m1
    else if q = 0#32 then cDec1N Γc rt 4 (fun m' => Q (a, b, 3#32, 0#32, ()) m') m1
    else cDec1N Γc rt 4 (fun m' => Q (a, b, 0#32, 0#32, ()) m') m1) m

/-- Equal-hint `LK_ORD_EQ` branch of `lean__tc_lazy_delta_reduction_step`. -/
@[expose] def leanTcDeltaStepEqHints (Γc : Env) (rt tc st pool dt ds p0 p1 : BitVec 64)
    (Q : Post tDeltaRes) (m : Mem 64) : Prop :=
  let retD (a b : BitVec 64) (s e : BitVec 32) := cDec1N Γc rt 4 (fun m' => Q (a, b, s, e, ()) m')
  let unfoldBoth (a b : BitVec 64) (m1 : Mem 64) : Prop :=
    mTcUnfoldWhnfCore Γc rt tc a (fun ec => retD a b 4#32 ec) (fun wt =>
      cDec Γc rt a (cDec Γc rt 1#64 (
        mTcUnfoldWhnfCore Γc rt tc b (fun ec => retD wt b 4#32 ec) (fun ws =>
          cDec Γc rt b (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt ws Q)))))) m1
  let afterSame (sameDecl : Bool) (m1 : Mem 64) : Prop :=
    cTag Γc p0 (fun tag0 m2 =>
      if tag0 ≠ 5#32 then unfoldBoth p0 p1 m2
      else cTag Γc p1 (fun tag1 m3 =>
        if tag1 ≠ 5#32 then unfoldBoth p0 p1 m3
        else if sameDecl = false then unfoldBoth p0 p1 m3
        else cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
          cCall1 Γc "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
            if reg = 0#32 then unfoldBoth p0 p1 m4
            else mTcPsetContains Γc rt tc (st + 184#64) p0 p1
              (fun ec => retD p0 p1 4#32 ec) (fun inFail m5 =>
                if inFail = true then unfoldBoth p0 p1 m5
                else cCall1 Γc "lk_expr_get_app_fn" t1 i64 (p0, ()) (fun ft =>
                  cCall1 Γc "lk_expr_get_app_fn" t1 i64 (p1, ()) (fun fs =>
                  cGet Γc ft 1#32 (fun lt => cGet Γc fs 1#32 (fun ls =>
                  mTcLevelListEquiv Γc tc lt ls (fun ec => retD p0 p1 4#32 ec) (fun leq m6 =>
                    let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                      if okA = true then retD p0 p1 2#32 0#32 m7
                      else mTcPsetInsert Γc rt tc (st + 184#64) p0 p1
                        (fun ec => retD p0 p1 4#32 ec) (unfoldBoth p0 p1) m7
                    if leq = true then
                      cCall Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, p0, p1, ())
                        (fun (ok, aeq, err, ()) m7 =>
                          if ok = false then retD p0 p1 4#32 err m7 else afterArgs aeq m7) m6
                    else afterArgs false m6))))) m5) m4)) m3) m2) m1
  if dt = ds then afterSame true m
  else cCall1 Γc "lk_cinfo_name" t1 i64 (dt, ()) (fun nt =>
    cCall1 Γc "lk_cinfo_name" t1 i64 (ds, ()) (fun ns =>
      mNameEq Γc pool nt ns afterSame)) m

@[expose] def leanTcLazyDeltaReductionStepSpec (Γc : Env) : Spec t4 tDeltaRes :=
  fun (rt, tc, p0, p1, ()) m Q _ =>
    let retD (a b : BitVec 64) (s e : BitVec 32) := cDec1N Γc rt 4 (fun m' => Q (a, b, s, e, ()) m')
    mTcStPool tc (fun st pool =>
    cCall1 Γc "lk_tc_is_delta" t2 i64 (tc, p0, ()) (fun dt =>
    cCall1 Γc "lk_tc_is_delta" t2 i64 (tc, p1, ()) (fun ds m1 =>
      if dt = 0#64 ∧ ds = 0#64 then retD p0 p1 1#32 0#32 m1
      else if dt ≠ 0#64 ∧ ds = 0#64 then
        cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, p1, ())
          (fun (ok, hv, sn, err, ()) m2 =>
            if ok = false then retD p0 p1 4#32 err m2
            else if hv = true then
              cDec Γc rt p1 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc p0 sn Q)) m2
            else mTcUnfoldWhnfCore Γc rt tc p0 (fun ec => retD p0 p1 4#32 ec) (fun wt =>
              cDec Γc rt p0 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt p1 Q))) m2) m1
      else if dt = 0#64 ∧ ds ≠ 0#64 then
        cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, p0, ())
          (fun (ok, hv, tn, err, ()) m2 =>
            if ok = false then retD p0 p1 4#32 err m2
            else if hv = true then
              cDec Γc rt p0 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc tn p1 Q)) m2
            else mTcUnfoldWhnfCore Γc rt tc p1 (fun ec => retD p0 p1 4#32 ec) (fun ws =>
              cDec Γc rt p1 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m2) m1
      else
        cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun ht =>
        cCall1 Γc "lk_cinfo_hints" t1 i64 (ds, ()) (fun hs =>
        cCall1 Γc "lk_rh_compare" t2 i32 (ht, hs, ()) (fun cmp m2 =>
          if cmp = 0#32 then
            mTcUnfoldWhnfCore Γc rt tc p0 (fun ec => retD p0 p1 4#32 ec) (fun wt =>
              cDec Γc rt p0 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc wt p1 Q))) m2
          else if cmp = 2#32 then
            mTcUnfoldWhnfCore Γc rt tc p1 (fun ec => retD p0 p1 4#32 ec) (fun ws =>
              cDec Γc rt p1 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m2
          else leanTcDeltaStepEqHints Γc rt tc st pool dt ds p0 p1 Q m2))) m1))) m

@[expose] def lkTcLazyDeltaReductionStepSpec (Γc : Env) : Spec t2 [i32] :=
  fun (tc, pair, ()) => cWrapDeltaRes Γc "lean__tc_lazy_delta_reduction_step" 4#32 tc pair

theorem lean__tc_lazy_delta_reduction_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcLazyDeltaReductionStepSpec Γc xs m Q X →
      Func.wp Γ lean__tc_lazy_delta_reduction_step.body xs m Q X := by
  dsimp [lean__tc_lazy_delta_reduction_step]; rintro ⟨rt, tc, p0, p1, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_lazy_delta_reduction_step_body
  dsimp only [leanTcLazyDeltaReductionStepSpec] at h
  rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h dt; cstep1 hsub h ds
    refine wp_join_group (fun () m1 =>
      (dt ≠ 0#64 ∨ ds ≠ 0#64) ∧
      (if dt ≠ 0#64 ∧ ds = 0#64 then
        cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, p1, ())
          (fun (ok, hv, sn, err, ()) m2 =>
            if ok = false then cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, err, ()) m') m2
            else if hv = true then
              cDec Γc rt p1 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc p0 sn Q)) m2
            else mTcUnfoldWhnfCore Γc rt tc p0
              (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
              (fun wt => cDec Γc rt p0 (cDec Γc rt 1#64
                (leanTcDeltaStepQuick Γc rt tc wt p1 Q))) m2) m1
       else if dt = 0#64 ∧ ds ≠ 0#64 then
        cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, p0, ())
          (fun (ok, hv, tn, err, ()) m2 =>
            if ok = false then cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, err, ()) m') m2
            else if hv = true then
              cDec Γc rt p0 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc tn p1 Q)) m2
            else mTcUnfoldWhnfCore Γc rt tc p1
              (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
              (fun ws => cDec Γc rt p1 (cDec Γc rt 1#64
                (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m2) m1
       else
        cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun ht =>
        cCall1 Γc "lk_cinfo_hints" t1 i64 (ds, ()) (fun hs =>
        cCall1 Γc "lk_rh_compare" t2 i32 (ht, hs, ()) (fun cmp m2 =>
          if cmp = 0#32 then
            mTcUnfoldWhnfCore Γc rt tc p0
              (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
              (fun wt => cDec Γc rt p0 (cDec Γc rt 1#64
                (leanTcDeltaStepQuick Γc rt tc wt p1 Q))) m2
          else if cmp = 2#32 then
            mTcUnfoldWhnfCore Γc rt tc p1
              (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
              (fun ws => cDec Γc rt p1 (cDec Γc rt 1#64
                (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m2
          else leanTcDeltaStepEqHints Γc rt tc st pool dt ds p0 p1 Q m2))) m1)) ?_ ?_
    · rintro _ ⟨⟩ m1 ⟨hne, hb⟩; dsimp only [Blocks.get] at hb ⊢
      refine wp_join_group (fun (a, b, ()) m2 => leanTcDeltaStepQuick Γc rt tc a b Q m2) ?_ ?_
      · rintro _ ⟨a, b, ⟨⟩⟩ m2 hq; dsimp only [Blocks.get, leanTcDeltaStepQuick] at hq ⊢
        cstepE hsub hq ok q err; cases ok
        · simp only [↓reduceIte] at hq; dsimp only [cDec1N] at hq; sym => fsteps; ftactic =>
            cdec hsub hq; cdec hsub hq; cdec hsub hq; cdec hsub hq; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at hq; by_cases hq1 : q = 1#32
        · rw [ite_eq_left hq1] at hq; subst hq1; dsimp only [cDec1N] at hq
          sym => fsteps; ftactic =>
            cdec hsub hq; cdec hsub hq; cdec hsub hq; cdec hsub hq; sym => fsteps
        rw [ite_eq_right hq1] at hq; by_cases hq0 : q = 0#32
        · rw [ite_eq_left hq0] at hq; subst hq0; dsimp only [cDec1N] at hq
          sym => fsteps; ftactic =>
            cdec hsub hq; cdec hsub hq; cdec hsub hq; cdec hsub hq; sym => fsteps
        rw [ite_eq_right hq0] at hq; dsimp only [cDec1N] at hq; sym => fsteps; ftactic =>
          cdec hsub hq; cdec hsub hq; cdec hsub hq; cdec hsub hq; sym => fsteps
      intro Jq hJq
      refine wp_join_group (fun () m2 =>
        ¬ (dt ≠ 0#64 ∧ ds = 0#64) ∧
        (if dt = 0#64 ∧ ds ≠ 0#64 then
          cCall Γc "lean__tc_try_unfold_proj_app" t3 tExpOE (rt, tc, p0, ())
            (fun (ok, hv, tn, err, ()) m3 =>
              if ok = false then cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, err, ()) m') m3
              else if hv = true then
                cDec Γc rt p0 (cDec Γc rt 1#64 (leanTcDeltaStepQuick Γc rt tc tn p1 Q)) m3
              else mTcUnfoldWhnfCore Γc rt tc p1
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                (fun ws => cDec Γc rt p1 (cDec Γc rt 1#64
                  (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m3) m2
         else
          cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun ht =>
          cCall1 Γc "lk_cinfo_hints" t1 i64 (ds, ()) (fun hs =>
          cCall1 Γc "lk_rh_compare" t2 i32 (ht, hs, ()) (fun cmp m3 =>
            if cmp = 0#32 then
              mTcUnfoldWhnfCore Γc rt tc p0
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                (fun wt => cDec Γc rt p0 (cDec Γc rt 1#64
                  (leanTcDeltaStepQuick Γc rt tc wt p1 Q))) m3
            else if cmp = 2#32 then
              mTcUnfoldWhnfCore Γc rt tc p1
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                (fun ws => cDec Γc rt p1 (cDec Γc rt 1#64
                  (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m3
            else leanTcDeltaStepEqHints Γc rt tc st pool dt ds p0 p1 Q m3))) m2)) ?_ ?_
      · rintro _ ⟨⟩ m2 ⟨_, hb2⟩; dsimp only [Blocks.get] at hb2 ⊢
        refine wp_join_group (fun (a, b, ()) m3 => leanTcDeltaStepQuick Γc rt tc a b Q m3)
          (fun _ ⟨a, b, ⟨⟩⟩ m3 hq => hJq (a, b, ()) m3 hq) ?_
        intro Jq2 hJq2
        refine wp_join_group (fun () m3 =>
          cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun ht =>
          cCall1 Γc "lk_cinfo_hints" t1 i64 (ds, ()) (fun hs =>
          cCall1 Γc "lk_rh_compare" t2 i32 (ht, hs, ()) (fun cmp m4 =>
            if cmp = 0#32 then
              mTcUnfoldWhnfCore Γc rt tc p0
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                (fun wt => cDec Γc rt p0 (cDec Γc rt 1#64
                  (leanTcDeltaStepQuick Γc rt tc wt p1 Q))) m4
            else if cmp = 2#32 then
              mTcUnfoldWhnfCore Γc rt tc p1
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                (fun ws => cDec Γc rt p1 (cDec Γc rt 1#64
                  (leanTcDeltaStepQuick Γc rt tc p0 ws Q))) m4
            else leanTcDeltaStepEqHints Γc rt tc st pool dt ds p0 p1 Q m4))) m3) ?_ ?_
        · rintro _ ⟨⟩ m3 hb3; dsimp only [Blocks.get] at hb3 ⊢
          cstep1 hsub hb3 ht; cstep1 hsub hb3 hs; cstep1 hsub hb3 cmp
          refine wp_join_group (fun (a, b, ()) m4 => leanTcDeltaStepQuick Γc rt tc a b Q m4)
            (fun _ ⟨a, b, ⟨⟩⟩ m4 hq => hJq2 (a, b, ()) m4 hq) ?_
          intro Jq3 hJq3; by_cases hc0 : cmp = 0#32
          · rw [ite_eq_left hc0] at hb3; subst hc0; sym => fsteps_nogrp; ftactic =>
              refine wp_tcUnfoldWhnfCore_grp hsub hb3
                (fun ec m' he => by
                  dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                    cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                fun wt m' hwt => by
                  sym => fsteps; ftactic =>
                    cdec hsub hwt; cdec hsub hwt; sym => fsteps; ftactic => exact hwt
          rw [ite_eq_right hc0] at hb3; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun (a, b, ()) m4 => leanTcDeltaStepQuick Γc rt tc a b Q m4)
              (fun _ ⟨a, b, ⟨⟩⟩ m4 hq => hJq3 (a, b, ()) m4 hq) ?_
            intro Jq4 hJq4; by_cases hc2 : cmp = 2#32
            · rw [ite_eq_left hc2] at hb3; subst hc2; sym => fsteps_nogrp; ftactic =>
                refine wp_tcUnfoldWhnfCore_grp hsub hb3
                  (fun ec m' he => by
                    dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                      cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                  fun ws m' hws => by
                    sym => fsteps; ftactic =>
                      cdec hsub hws; cdec hsub hws; sym => fsteps; ftactic => exact hws
            rw [ite_eq_right hc2] at hb3; dsimp only [leanTcDeltaStepEqHints] at hb3
            sym => fsteps_nogrp; ftactic =>
              let Punf (a b : BitVec 64) (m4 : Mem 64) : Prop :=
                mTcUnfoldWhnfCore Γc rt tc a
                  (fun ec => cDec1N Γc rt 4 (fun m' => Q (a, b, 4#32, ec, ()) m'))
                  (fun wt => cDec Γc rt a (cDec Γc rt 1#64
                    (mTcUnfoldWhnfCore Γc rt tc b
                      (fun ec => cDec1N Γc rt 4 (fun m' => Q (wt, b, 4#32, ec, ()) m'))
                      (fun ws => cDec Γc rt b (cDec Γc rt 1#64
                        (leanTcDeltaStepQuick Γc rt tc wt ws Q)))))) m4
              refine wp_join_group (fun (sameDecl, ()) m4 =>
                cTag Γc p0 (fun tag0 m5 =>
                  if tag0 ≠ 5#32 then Punf p0 p1 m5
                  else cTag Γc p1 (fun tag1 m6 =>
                    if tag1 ≠ 5#32 then Punf p0 p1 m6
                    else if sameDecl = false then Punf p0 p1 m6
                    else cCall1 Γc "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
                      cCall1 Γc "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m7 =>
                        if reg = 0#32 then Punf p0 p1 m7
                        else mTcPsetContains Γc rt tc (st + 184#64) p0 p1
                          (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                          (fun inFail m8 =>
                            if inFail = true then Punf p0 p1 m8
                            else cCall1 Γc "lk_expr_get_app_fn" t1 i64 (p0, ()) (fun ft =>
                              cCall1 Γc "lk_expr_get_app_fn" t1 i64 (p1, ()) (fun fs =>
                              cGet Γc ft 1#32 (fun lt => cGet Γc fs 1#32 (fun ls =>
                              mTcLevelListEquiv Γc tc lt ls
                                (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                                (fun leq m9 =>
                                  let afterA (okA : Bool) (mA : Mem 64) : Prop :=
                                    if okA = true then
                                      cDec1N Γc rt 4 (fun m' => Q (p0, p1, 2#32, 0#32, ()) m') mA
                                    else mTcPsetInsert Γc rt tc (st + 184#64) p0 p1
                                      (fun ec => cDec1N Γc rt 4
                                        (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                                      (Punf p0 p1) mA
                                  if leq = true then
                                    cCall Γc "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, p0, p1, ())
                                      (fun (ok, aeq, err, ()) mA =>
                                        if ok = false then cDec1N Γc rt 4
                                          (fun m' => Q (p0, p1, 4#32, err, ()) m') mA
                                        else afterA aeq mA) m9
                                  else afterA false m9))))) m8) m7)) m6) m5) m4) ?_ ?_
              · rintro _ ⟨sameDecl, ⟨⟩⟩ m4 hsd; dsimp only [Blocks.get] at hsd ⊢
                refine wp_join_group (fun (a, b, ()) m5 => Punf a b m5) ?_ ?_
                · rintro _ ⟨a, b, ⟨⟩⟩ m5 hu; dsimp only [Blocks.get, Punf] at hu ⊢
                  refine wp_tcUnfoldWhnfCore_grp hsub hu
                    (fun ec m' he => by
                      dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                        cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                    fun wt m' hwt => ?_
                  sym => fsteps; ftactic =>
                    cdec hsub hwt; cdec hsub hwt
                    refine wp_tcUnfoldWhnfCore_grp hsub hwt
                      (fun ec m' he => by
                        dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                          cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                      fun ws m' hws => by
                        sym => fsteps; ftactic =>
                          cdec hsub hws; cdec hsub hws; sym => fsteps; ftactic => exact hws
                intro Ju hJu; cstep1 hsub hsd t0; by_cases ht0 : t0 ≠ 5#32
                · rw [ite_eq_left ht0] at hsd; sym => fsteps
                rw [ite_eq_right ht0] at hsd; cnot ht0; sym => fsteps; ftactic =>
                  cstep1 hsub hsd t1; by_cases ht1 : t1 ≠ 5#32
                  · rw [ite_eq_left ht1] at hsd; sym => fsteps
                  rw [ite_eq_right ht1] at hsd; cnot ht1; cases sameDecl
                  · simp only [↓reduceIte] at hsd; sym => fsteps
                  simp only [Bool.true_eq_false, ↓reduceIte] at hsd; sym => fsteps; ftactic =>
                    cstep1 hsub hsd h2; cstep1 hsub hsd reg; by_cases hrg : reg = 0#32
                    · rw [ite_eq_left hrg] at hsd; subst hrg; sym => fsteps
                    rw [ite_eq_right hrg] at hsd; sym => fsteps_nogrp; ftactic =>
                      refine wp_tcPsetContains_grp hsub hsd
                        (fun ec m' he => by
                          dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                            cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                        fun inFail m8 h8 => ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group (fun (a, b, ()) m9 => Punf a b m9)
                          (fun _ ⟨a, b, ⟨⟩⟩ m9 hu => hJu (a, b, ()) m9 hu) ?_
                        intro Ju2 hJu2; cases inFail
                        · simp only [Bool.false_eq_true, ↓reduceIte] at h8
                          sym => fsteps; ftactic =>
                            cstep1 hsub h8 ft; cstep1 hsub h8 fs; cstep1 hsub h8 lt
                            cstep1 hsub h8 ls
                            refine wp_tcLevelListEquiv_grp hsub h8
                              (fun ec m' he => by
                                dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                                  cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he
                                  sym => fsteps)
                              fun leq m9 h9 => ?_
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_join_group (fun (a, b, okA, ()) mA =>
                                a = p0 ∧ b = p1 ∧
                                if okA = true then
                                  cDec1N Γc rt 4 (fun m' => Q (p0, p1, 2#32, 0#32, ()) m') mA
                                else mTcPsetInsert Γc rt tc (st + 184#64) p0 p1
                                  (fun ec => cDec1N Γc rt 4 (fun m' => Q (p0, p1, 4#32, ec, ()) m'))
                                  (Punf p0 p1) mA) ?_ ?_
                              · rintro _ ⟨a, b, okA, ⟨⟩⟩ mA ⟨rfl, rfl, hA⟩; cases okA
                                · simp only [Bool.false_eq_true, ↓reduceIte] at hA
                                  sym => fsteps_nogrp; ftactic =>
                                    refine wp_tcPsetInsert_grp hsub hA
                                      (fun ec m' he => by
                                        dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                                          cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he
                                          sym => fsteps)
                                      fun m' ho => by sym => fsteps
                                · simp only [↓reduceIte] at hA; dsimp only [cDec1N] at hA
                                  sym => fsteps; ftactic =>
                                    cdec hsub hA; cdec hsub hA; cdec hsub hA; cdec hsub hA
                                    sym => fsteps
                              · intro Ja hJa; cases leq
                                · simp only [Bool.false_eq_true, ↓reduceIte] at h9
                                  sym => fsteps; ftactic => exact ⟨rfl, rfl, h9⟩
                                · simp only [↓reduceIte] at h9; sym => fsteps; ftactic =>
                                    cstepE hsub h9 ok aeq err; cases ok
                                    · simp only [↓reduceIte] at h9; dsimp only [cDec1N] at h9
                                      sym => fsteps; ftactic =>
                                        cdec hsub h9; cdec hsub h9; cdec hsub h9; cdec hsub h9
                                        sym => fsteps
                                    · simp only [Bool.true_eq_false, ↓reduceIte] at h9
                                      sym => fsteps; ftactic => exact ⟨rfl, rfl, h9⟩
                        · simp only [↓reduceIte] at h8; sym => fsteps
              · intro Js hJs; by_cases hds : dt = ds
                · rw [ite_eq_left hds] at hb3; subst hds; sym => fsteps; ftactic => exact hb3
                · rw [ite_eq_right hds] at hb3; sym => fsteps; ftactic =>
                    cstep1 hsub hb3 nt; cstep1 hsub hb3 ns
                    refine wp_nameEq_grp hsub hb3 fun eq m' heq => by
                      cases eq <;> (sym => fsteps; ftactic => exact heq)
        · intro J4 hJ4; by_cases hdt : dt = 0#64
          · subst hdt; have hds : ds ≠ 0#64 := hne.resolve_left (fun h => h rfl)
            rw [ite_eq_left ⟨rfl, hds⟩] at hb2; sym => fsteps; ftactic =>
              cstepOE hsub hb2 ok hv tn err; cases ok
              · simp only [↓reduceIte] at hb2; dsimp only [cDec1N] at hb2; sym => fsteps; ftactic =>
                  cdec hsub hb2; cdec hsub hb2; cdec hsub hb2; cdec hsub hb2; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at hb2; cases hv
              · simp only [Bool.false_eq_true, ↓reduceIte] at hb2
                sym => fstep; fstep; fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun (a, b, x1, x2, x3, ()) m3 =>
                    (x3 = false ∨ x1 = false) ∧ leanTcDeltaStepQuick Γc rt tc a b Q m3) ?_ ?_
                  · rintro _ ⟨a, b, x1, x2, x3, ⟨⟩⟩ m3 ⟨hx, hq⟩; cases x3
                    · sym => fsteps; ftactic => exact hq
                    · rcases hx with h | h; · cases h
                      subst h; sym => fsteps; ftactic => exact hq
                  intro J6 hJ6; sym => fsteps_nogrp; ftactic =>
                    refine wp_tcUnfoldWhnfCore_grp hsub hb2
                      (fun ec m' he => by
                        dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                          cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                      fun ws m' hws => by
                        sym => fsteps; ftactic =>
                          cdec hsub hws; cdec hsub hws
                          exact hJ6 (p0, ws, false, tn, true, ()) _ ⟨Or.inr rfl, hws⟩
              · simp only [↓reduceIte] at hb2; sym => fsteps; ftactic =>
                  cdec hsub hb2; cdec hsub hb2; sym => fsteps; ftactic => exact hb2
          · rw [ite_eq_right (fun hc => hdt hc.1)] at hb2; sym => fsteps; ftactic => exact hb2
      · intro J2 hJ2; by_cases hdt : dt = 0#64
        · rw [ite_eq_right (fun hc => hc.1 hdt)] at hb; subst hdt; sym => fsteps; ftactic =>
            exact ⟨fun hc => hc.1 rfl, hb⟩
        · by_cases hds : ds = 0#64
          · rw [ite_eq_left ⟨hdt, hds⟩] at hb; subst hds; sym => fsteps; ftactic =>
              cstepOE hsub hb ok hv sn err; cases ok
              · simp only [↓reduceIte] at hb; dsimp only [cDec1N] at hb; sym => fsteps; ftactic =>
                  cdec hsub hb; cdec hsub hb; cdec hsub hb; cdec hsub hb; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at hb; cases hv
              · simp only [Bool.false_eq_true, ↓reduceIte] at hb
                sym => fstep; fstep; fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun (a, b, x1, x2, x3, ()) m3 =>
                    (x3 = false ∨ x1 = false) ∧ leanTcDeltaStepQuick Γc rt tc a b Q m3) ?_ ?_
                  · rintro _ ⟨a, b, x1, x2, x3, ⟨⟩⟩ m3 ⟨hx, hq⟩; cases x3
                    · sym => fsteps; ftactic => exact hq
                    · rcases hx with h | h; · cases h
                      subst h; sym => fsteps; ftactic => exact hq
                  intro J4 hJ4; sym => fsteps_nogrp; ftactic =>
                    refine wp_tcUnfoldWhnfCore_grp hsub hb
                      (fun ec m' he => by
                        dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                          cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                      fun wt m' hwt => by
                        sym => fsteps; ftactic =>
                          cdec hsub hwt; cdec hsub hwt
                          exact hJ4 (wt, p1, false, sn, true, ()) _ ⟨Or.inr rfl, hwt⟩
              · simp only [↓reduceIte] at hb; sym => fsteps; ftactic =>
                  cdec hsub hb; cdec hsub hb; sym => fsteps; ftactic => exact hb
          · rw [ite_eq_right (fun hc => hds hc.2)] at hb; sym => fsteps; ftactic =>
              exact ⟨fun hc => hds hc.2, hb⟩
    · intro J0 hJ0; by_cases hdt : dt = 0#64
      · by_cases hds : ds = 0#64
        · rw [ite_eq_left ⟨hdt, hds⟩] at h; subst hdt; subst hds; dsimp only [cDec1N] at h
          sym => fsteps; ftactic =>
            cdec hsub h; cdec hsub h; cdec hsub h; cdec hsub h; sym => fsteps
        · rw [ite_eq_right (fun hc => hds hc.2)] at h; subst hdt; sym => fsteps; ftactic =>
            exact ⟨Or.inr hds, h⟩
      · rw [ite_eq_right (fun hc => hdt hc.1)] at h; sym => fsteps; ftactic =>
          exact ⟨Or.inl hdt, h⟩

theorem lk_tc_lazy_delta_reduction_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcLazyDeltaReductionStepSpec Γc xs m Q X →
      Func.wp Γ lk_tc_lazy_delta_reduction_step.body xs m Q X := by
  dsimp [lk_tc_lazy_delta_reduction_step]; rintro ⟨tc, pair, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_lazy_delta_reduction_step_body
  dsimp only [lkTcLazyDeltaReductionStepSpec, cWrapDeltaRes] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, a0, b0, Rp, hp, h⟩; sym => fsteps; ftactic =>
    refine wp_with_mem h (by framecalc) fun hcall => ?_; clear h1 h2 hp h
    cstepD hsub hcall a1 b1 status err; dsimp only [cDec1N] at hcall
    sym => fsteps; ftactic =>
      cdec hsub hcall; cdec hsub hcall; sym => fsteps; ftactic =>
        cdec hsub hcall; cdec hsub hcall; rcases hcall with ⟨x0, y0, Rp2, hp2, hcall⟩
        by_cases herr : err ≠ 0#32
        · sym => fsteps_nogrp; ftactic =>
            refine wp_with_mem hcall (by framecalc) fun hret => ?_; clear hp2 hcall
            rw [ite_eq_left herr] at hret; rcases hret with ⟨e0, Re, hme, hret⟩
            refine wp_join_group (fun () m' =>
              cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt 1#64
                (cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt 1#64
                  (fun m'' => Q (4#32, ()) m'')))))) m')
              (fun _ _ _ hd => by
                cdec hsub hd; cdec hsub hd; cdec hsub hd
                cdec hsub hd; cdec hsub hd; cdec hsub hd; sym => fsteps) ?_
            intro J2 hJ2; by_cases he0 : e0 = 0#32
            · rw [ite_eq_left ⟨he0, herr⟩] at hret; subst he0; sym => fsteps; ftactic =>
                clear hme; cstep0 hsub hret; sym => fsteps; ftactic => exact hret
            · rw [ite_eq_right (fun hc => he0 hc.1)] at hret
              sym => fsteps; ftactic => exact hret
        · cnot herr; sym => fsteps; ftactic =>
            refine wp_with_mem hcall (by framecalc) fun hret => ?_; clear hp2 hcall
            rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))] at hret
            cdec hsub hret; cdec hsub hret; cdec hsub hret
            cdec hsub hret; cdec hsub hret; cdec hsub hret; sym => fsteps

/-- Fuel-bounded `while (1)` reduction loop of `lean__tc_lazy_delta_reduction`. -/
@[expose] def leanTcLazyDeltaLoop (Γc : Env) (rt tc : BitVec 64) (Q : Post tDeltaRes) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, a, b, m =>
    let retD (x y : BitVec 64) (s e : BitVec 32) := cDec1N Γc rt 4 (fun m' => Q (x, y, s, e, ()) m')
    let doStep (x y : BitVec 64) (m1 : Mem 64) : Prop :=
      cCall Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, x, y, ())
        (fun (a', b', st, err, ()) m2 =>
          cDec1N Γc rt 4 (fun m3 =>
            if err ≠ 0#32 then
              cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 3#32, err, ()) m')) m3
            else if st = 1#32 then
              cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 2#32, 0#32, ()) m')) m3
            else if st = 2#32 then
              cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 1#32, 0#32, ()) m')) m3
            else if st = 3#32 then
              cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 0#32, 0#32, ()) m')) m3
            else cDec1N Γc rt 2 (leanTcLazyDeltaLoop Γc rt tc Q n a' b') m3) m2) m1
    let tryNat (m1 : Mem 64) : Prop :=
      cCall1 Γc "lk_tc_reduce_nat" t2 i64 (tc, a, ()) (fun tvRaw =>
        mAdoptTcOptRes Γc rt tc tvRaw (fun ec => retD a b 3#32 ec)
          (cCall1 Γc "lk_tc_reduce_nat" t2 i64 (tc, b, ()) (fun svRaw =>
            mAdoptTcOptRes Γc rt tc svRaw (fun ec => retD a b 3#32 ec) (doStep a b) (fun sv =>
              cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, sv, ())
                (fun (ok, eq, err, ()) m2 =>
                  if ok = false then
                    cDec1N Γc rt 4 (cDec Γc rt sv (fun m' => Q (a, b, 3#32, err, ()) m')) m2
                  else cDec1N Γc rt 4 (cDec Γc rt sv
                    (fun m' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))))
          (fun tv =>
            cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b, ())
              (fun (ok, eq, err, ()) m2 =>
                if ok = false then
                  cDec1N Γc rt 4 (cDec Γc rt tv (fun m' => Q (a, b, 3#32, err, ()) m')) m2
                else cDec1N Γc rt 4 (cDec Γc rt tv
                  (fun m' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))) m1
    ∃ (fl : BitVec 64) (Rfl : Mem 64 → Prop),
      (cell64 (tc + 64#64) fl ⋆ Rfl) m ∧
      if fl = 0#64 then mTcFail Γc tc 17#32 0#64 0#64 0#64 (fun ec => retD a b 3#32 ec) m
      else ∀ m1, (cell64 (tc + 64#64) (fl - 1#64) ⋆ Rfl) m1 →
        cCall Γc "lean__tc_is_def_eq_offset" t4 tExpU (rt, tc, a, b, ())
          (fun (ok, rOff, err, ()) m2 =>
            if ok = false then retD a b 3#32 err m2
            else if rOff ≠ 2#32 then retD a b rOff 0#32 m2
            else cCall1 Γc "lk_expr_has_fvar" t1 i32 (a, ()) (fun hfa m3 =>
              let chkEager (m4 : Mem 64) : Prop :=
                mRd32 (tc + 36#64) (fun er m5 => if er ≠ 0#32 then tryNat m5 else doStep a b m5) m4
              if hfa ≠ 0#32 then chkEager m3
              else cCall1 Γc "lk_expr_has_fvar" t1 i32 (b, ()) (fun hfb m4 =>
                if hfb ≠ 0#32 then chkEager m4 else tryNat m4) m3) m2) m1

@[expose] def leanTcLazyDeltaReductionSpec (Γc : Env) : Spec t4 tDeltaRes :=
  fun (rt, tc, a0, b0, ()) m Q _ => ∃ n : Nat, leanTcLazyDeltaLoop Γc rt tc Q n a0 b0 m

@[expose] def lkTcLazyDeltaReductionSpec (Γc : Env) : Spec t2 [i32] :=
  fun (tc, pair, ()) => cWrapDeltaRes Γc "lean__tc_lazy_delta_reduction" 3#32 tc pair

theorem lean__tc_lazy_delta_reduction_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcLazyDeltaReductionSpec Γc xs m Q X →
      Func.wp Γ lean__tc_lazy_delta_reduction.body xs m Q X := by
  dsimp [lean__tc_lazy_delta_reduction]; rintro ⟨rt, tc, a0, b0, ⟨⟩⟩ m Q X ⟨n0, hn0⟩
  unfold Func.wp lean__tc_lazy_delta_reduction_body
  refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun p => (p.2.1, p.2.2, ())) (fun p => p.1)
    (fun p ml => leanTcLazyDeltaLoop Γc rt tc Q p.1 p.2.1 p.2.2 ml)
    (fun L hL => hL (n0, a0, b0) _ hn0) ?_
  rintro L ⟨n, a, b⟩ ml hInv ih; dsimp only [Blocks.get]
  cases n with | zero => exact hInv.elim | succ n =>
  dsimp only [leanTcLazyDeltaLoop] at hInv; rcases hInv with ⟨fl, Rfl, hmfl, hInv⟩
  by_cases hfl : fl = 0#64
  · rw [ite_eq_left hfl] at hInv; subst hfl; sym => fsteps_nogrp; ftactic =>
      clear hmfl; refine wp_tcFail_grp hsub hInv fun ec m' he => ?_
      dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
        cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps
  rw [ite_eq_right hfl] at hInv; sym => fsteps; ftactic =>
    have h1 := hInv _ (by assumption); clear hmfl hInv
    cstepE hsub h1 ok rOff err; cases ok
    · simp only [↓reduceIte] at h1; dsimp only [cDec1N] at h1; sym => fsteps; ftactic =>
        cdec hsub h1; cdec hsub h1; cdec hsub h1; cdec hsub h1; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at h1; by_cases hro : rOff ≠ 2#32
    · rw [ite_eq_left hro] at h1; dsimp only [cDec1N] at h1; sym => fsteps; ftactic =>
        cdec hsub h1; cdec hsub h1; cdec hsub h1; cdec hsub h1; sym => fsteps
    rw [ite_eq_right hro] at h1; cnot hro; sym => fsteps_nogrp; ftactic =>
      let Pstep (x y : BitVec 64) (m2 : Mem 64) : Prop :=
        cCall Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, x, y, ())
          (fun (a', b', st, err, ()) m3 =>
            cDec1N Γc rt 4 (fun m4 =>
              if err ≠ 0#32 then
                cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 3#32, err, ()) m')) m4
              else if st = 1#32 then
                cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 2#32, 0#32, ()) m')) m4
              else if st = 2#32 then
                cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 1#32, 0#32, ()) m')) m4
              else if st = 3#32 then
                cDec1N Γc rt 4 (cDec1N Γc rt 2 (fun m' => Q (a', b', 0#32, 0#32, ()) m')) m4
              else cDec1N Γc rt 2 (leanTcLazyDeltaLoop Γc rt tc Q n a' b') m4) m3) m2
      refine wp_join_group (fun (x, y, ()) m2 => Pstep x y m2) ?_ ?_
      · rintro _ ⟨x, y, ⟨⟩⟩ m2 hs; dsimp only [Blocks.get, Pstep] at hs ⊢
        cstepD hsub hs a' b' st err; dsimp only [cDec1N] at hs
        sym => fsteps; ftactic =>
          cdec hsub hs; cdec hsub hs; sym => fsteps; ftactic =>
            cdec hsub hs; cdec hsub hs; by_cases he : err ≠ 0#32
            · rw [ite_eq_left he] at hs; sym => fsteps; ftactic =>
                cdec hsub hs; cdec hsub hs; cdec hsub hs; cdec hsub hs
                sym => fsteps; ftactic => cdec hsub hs; cdec hsub hs; sym => fsteps
            rw [ite_eq_right he] at hs; cnot he; by_cases hs1 : st = 1#32
            · rw [ite_eq_left hs1] at hs; subst hs1; sym => fsteps; ftactic =>
                cdec hsub hs; cdec hsub hs; cdec hsub hs; cdec hsub hs
                sym => fsteps; ftactic => cdec hsub hs; cdec hsub hs; sym => fsteps
            rw [ite_eq_right hs1] at hs; by_cases hs2 : st = 2#32
            · rw [ite_eq_left hs2] at hs; subst hs2; sym => fsteps; ftactic =>
                cdec hsub hs; cdec hsub hs; cdec hsub hs; cdec hsub hs
                sym => fsteps; ftactic => cdec hsub hs; cdec hsub hs; sym => fsteps
            rw [ite_eq_right hs2] at hs; by_cases hs3 : st = 3#32
            · rw [ite_eq_left hs3] at hs; subst hs3; sym => fsteps; ftactic =>
                cdec hsub hs; cdec hsub hs; cdec hsub hs; cdec hsub hs
                sym => fsteps; ftactic => cdec hsub hs; cdec hsub hs; sym => fsteps
            rw [ite_eq_right hs3] at hs; sym => fsteps; ftactic =>
              cdec hsub hs; cdec hsub hs; exact ih (n, a', b') _ (Nat.lt_succ_self n) hs
      intro Jstep hJstep
      let Pnat (m2 : Mem 64) : Prop :=
        cCall1 Γc "lk_tc_reduce_nat" t2 i64 (tc, a, ()) (fun tvRaw =>
          mAdoptTcOptRes Γc rt tc tvRaw
            (fun ec => cDec1N Γc rt 4 (fun m' => Q (a, b, 3#32, ec, ()) m'))
            (cCall1 Γc "lk_tc_reduce_nat" t2 i64 (tc, b, ()) (fun svRaw =>
              mAdoptTcOptRes Γc rt tc svRaw
                (fun ec => cDec1N Γc rt 4 (fun m' => Q (a, b, 3#32, ec, ()) m'))
                (Pstep a b) (fun sv =>
                  cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a, sv, ())
                    (fun (ok, eq, err, ()) m3 =>
                      if ok = false then
                        cDec1N Γc rt 4 (cDec Γc rt sv (fun m' => Q (a, b, 3#32, err, ()) m')) m3
                      else cDec1N Γc rt 4 (cDec Γc rt sv
                        (fun m' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m')) m3))))
            (fun tv =>
              cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b, ())
                (fun (ok, eq, err, ()) m3 =>
                  if ok = false then
                    cDec1N Γc rt 4 (cDec Γc rt tv (fun m' => Q (a, b, 3#32, err, ()) m')) m3
                  else cDec1N Γc rt 4 (cDec Γc rt tv
                    (fun m' => Q (a, b, if eq then 1#32 else 0#32, 0#32, ()) m')) m3))) m2
      refine wp_join_group (fun () m2 => Pnat m2) ?_ ?_
      · rintro _ ⟨⟩ m2 hn; dsimp only [Blocks.get, Pnat] at hn ⊢
        cstep1 hsub hn tvRaw
        refine wp_adoptTcOptRes_grp hsub hn
          (fun ec m' he => by
            dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
              cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
          (fun m' hnone => by
            sym => fsteps; ftactic =>
              cstep1 hsub hnone svRaw
              refine wp_adoptTcOptRes_grp hsub hnone
                (fun ec m' he => by
                  dsimp only [cDec1N] at he; sym => fsteps; ftactic =>
                    cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                (fun m' hnn => by sym => fsteps)
                fun m' hsv => by
                  sym => fsteps; ftactic =>
                    cstepE hsub hsv ok eq err; cases ok
                    · simp only [↓reduceIte] at hsv; dsimp only [cDec1N] at hsv
                      sym => fsteps; ftactic =>
                        cdec hsub hsv; cdec hsub hsv; cdec hsub hsv; cdec hsub hsv
                        sym => fsteps; ftactic => cdec hsub hsv; sym => fsteps
                    simp only [Bool.true_eq_false, ↓reduceIte] at hsv; dsimp only [cDec1N] at hsv
                    cases eq <;> (sym => fsteps; ftactic =>
                      cdec hsub hsv; cdec hsub hsv; cdec hsub hsv; cdec hsub hsv
                      sym => fsteps; ftactic => cdec hsub hsv; sym => fsteps))
          fun m' htv => by
            sym => fsteps; ftactic =>
              cstepE hsub htv ok eq err; cases ok
              · simp only [↓reduceIte] at htv; dsimp only [cDec1N] at htv
                sym => fsteps; ftactic =>
                  cdec hsub htv; cdec hsub htv; cdec hsub htv; cdec hsub htv
                  sym => fsteps; ftactic => cdec hsub htv; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at htv; dsimp only [cDec1N] at htv
              cases eq <;> (sym => fsteps; ftactic =>
                cdec hsub htv; cdec hsub htv; cdec hsub htv; cdec hsub htv
                sym => fsteps; ftactic => cdec hsub htv; sym => fsteps)
      intro Jnat hJnat
      refine wp_join_group (fun () m2 =>
        mRd32 (tc + 36#64) (fun er m3 => if er ≠ 0#32 then Pnat m3 else Pstep a b m3) m2) ?_ ?_
      · rintro _ ⟨⟩ m2 ⟨er, Rer, hmer, he⟩; by_cases her : er ≠ 0#32
        · rw [ite_eq_left her] at he; sym => fsteps
        · rw [ite_eq_right her] at he; cnot her; sym => fsteps
      intro Jeager hJeager; cstep1 hsub h1 hfa; by_cases ha : hfa ≠ 0#32
      · rw [ite_eq_left ha] at h1; sym => fsteps; ftactic => exact h1
      rw [ite_eq_right ha] at h1; cnot ha; sym => fsteps; ftactic =>
        cstep1 hsub h1 hfb; by_cases hb : hfb ≠ 0#32
        · rw [ite_eq_left hb] at h1; sym => fsteps; ftactic => exact h1
        · rw [ite_eq_right hb] at h1; cnot hb; sym => fsteps; ftactic => exact h1

theorem lk_tc_lazy_delta_reduction_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcLazyDeltaReductionSpec Γc xs m Q X →
      Func.wp Γ lk_tc_lazy_delta_reduction.body xs m Q X := by
  dsimp [lk_tc_lazy_delta_reduction]; rintro ⟨tc, pair, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_lazy_delta_reduction_body
  dsimp only [lkTcLazyDeltaReductionSpec, cWrapDeltaRes] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, a0, b0, Rp, hp, h⟩; sym => fsteps; ftactic =>
    refine wp_with_mem h (by framecalc) fun hcall => ?_; clear h1 h2 hp h
    cstepD hsub hcall a1 b1 status err; dsimp only [cDec1N] at hcall
    sym => fsteps; ftactic =>
      cdec hsub hcall; cdec hsub hcall; sym => fsteps; ftactic =>
        cdec hsub hcall; cdec hsub hcall; rcases hcall with ⟨x0, y0, Rp2, hp2, hcall⟩
        by_cases herr : err ≠ 0#32
        · sym => fsteps_nogrp; ftactic =>
            refine wp_with_mem hcall (by framecalc) fun hret => ?_; clear hp2 hcall
            rw [ite_eq_left herr] at hret; rcases hret with ⟨e0, Re, hme, hret⟩
            refine wp_join_group (fun () m' =>
              cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt 1#64
                (cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt 1#64
                  (fun m'' => Q (3#32, ()) m'')))))) m')
              (fun _ _ _ hd => by
                cdec hsub hd; cdec hsub hd; cdec hsub hd
                cdec hsub hd; cdec hsub hd; cdec hsub hd; sym => fsteps) ?_
            intro J2 hJ2; by_cases he0 : e0 = 0#32
            · rw [ite_eq_left ⟨he0, herr⟩] at hret; subst he0; sym => fsteps; ftactic =>
                clear hme; cstep0 hsub hret; sym => fsteps; ftactic => exact hret
            · rw [ite_eq_right (fun hc => he0 hc.1)] at hret
              sym => fsteps; ftactic => exact hret
        · cnot herr; sym => fsteps; ftactic =>
            refine wp_with_mem hcall (by framecalc) fun hret => ?_; clear hp2 hcall
            rw [ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32))] at hret
            cdec hsub hret; cdec hsub hret; cdec hsub hret
            cdec hsub hret; cdec hsub hret; cdec hsub hret; sym => fsteps

/-- Fuel-bounded `while (1)` loop of `lean__tc_lazy_delta_proj_reduction`. -/
@[expose] def leanTcLazyDeltaProjLoop (Γc : Env) (rt tc sname idxNat : BitVec 64)
    (Q : Post tExpB) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, a, b, m =>
    ∃ (fl : BitVec 64) (Rfl : Mem 64 → Prop),
      (cell64 (tc + 64#64) fl ⋆ Rfl) m ∧
      if fl = 0#64 then
        mTcFail Γc tc 17#32 0#64 0#64 0#64
          (fun ec => cDec Γc rt a (cDec Γc rt b (fun m' => Q (false, false, ec, ()) m'))) m
      else ∀ m1, (cell64 (tc + 64#64) (fl - 1#64) ⋆ Rfl) m1 →
        cCall Γc "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a, b, ())
          (fun (a', b', st, err, ()) m2 =>
            let decPair (res : Tup Val tExpB) :=
              cDec1N Γc rt 2 (cDec Γc rt a' (cDec Γc rt b' (fun m' => Q res m')))
            cDec1N Γc rt 4 (fun m3 =>
              if err ≠ 0#32 then decPair (false, false, err, ()) m3
              else if st = 2#32 then decPair (true, true, 0#32, ()) m3
              else if st = 1#32 ∨ st = 3#32 then
                let fallback (m4 : Mem 64) : Prop :=
                  cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a', b', ()) decPair m4
                cCall1 Γc "lk_tc_to_proj_idx" t1 i64 (idxNat, ()) (fun idx m4 =>
                  if idx = 0xFFFFFFFFFFFFFFFF#64 then fallback m4
                  else cCall1 Γc "lk_tc_reduce_proj_core" t4 i64 (tc, a', sname, idx, ())
                    (fun rawPt =>
                      mAdoptTcOptRes Γc rt tc rawPt (fun ec => decPair (false, false, ec, ()))
                        fallback (fun pt =>
                          cCall1 Γc "lk_tc_reduce_proj_core" t4 i64 (tc, b', sname, idx, ())
                            (fun rawPs =>
                              mAdoptTcOptRes Γc rt tc rawPs
                                (fun ec => cDec Γc rt pt (decPair (false, false, ec, ())))
                                (cDec Γc rt pt fallback) (fun ps =>
                                  cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, pt, ps, ())
                                    (fun res => cDec Γc rt ps (cDec Γc rt pt (decPair res)))))))
                    m4) m3
              else cDec1N Γc rt 2 (leanTcLazyDeltaProjLoop Γc rt tc sname idxNat Q n a' b') m3) m2)
          m1

@[expose] def leanTcLazyDeltaProjReductionSpec (Γc : Env) : Spec t6 tExpB :=
  fun (rt, tc, tc0, sc0, sname, idxNat, ()) m Q _ =>
    cInc Γc tc0 (cInc Γc sc0 (fun m1 =>
      ∃ n : Nat, leanTcLazyDeltaProjLoop Γc rt tc sname idxNat Q n tc0 sc0 m1)) m

@[expose] def lkTcLazyDeltaProjReductionSpec (Γc : Env) : Spec t5 [i32] :=
  fun (tc, tc0, sc0, sname, idxNat, ()) =>
    cWrapExpB Γc "lean__tc_lazy_delta_proj_reduction" t6 tc
      (fun rt => (rt, tc, tc0, sc0, sname, idxNat, ()))

theorem lean__tc_lazy_delta_proj_reduction_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcLazyDeltaProjReductionSpec Γc xs m Q X →
      Func.wp Γ lean__tc_lazy_delta_proj_reduction.body xs m Q X := by
  dsimp [lean__tc_lazy_delta_proj_reduction]; rintro ⟨rt, tc, tc0, sc0, sname, idxNat, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_lazy_delta_proj_reduction_body
  dsimp only [leanTcLazyDeltaProjReductionSpec] at h
  cstep0 hsub h; cstep0 hsub h; rcases h with ⟨n0, hn0⟩
  refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun p => (p.2.1, p.2.2, ())) (fun p => p.1)
    (fun p ml => leanTcLazyDeltaProjLoop Γc rt tc sname idxNat Q p.1 p.2.1 p.2.2 ml)
    (fun L hL => hL (n0, tc0, sc0) _ hn0) ?_
  rintro L ⟨n, a, b⟩ ml hInv ih; dsimp only [Blocks.get]
  cases n with | zero => exact hInv.elim | succ n =>
  dsimp only [leanTcLazyDeltaProjLoop] at hInv; rcases hInv with ⟨fl, Rfl, hmfl, hInv⟩
  by_cases hfl : fl = 0#64
  · rw [ite_eq_left hfl] at hInv; subst hfl; sym => fsteps_nogrp; ftactic =>
      clear hmfl; refine wp_tcFail_grp hsub hInv fun ec m' he => ?_
      cdec hsub he; cdec hsub he; sym => fsteps
  rw [ite_eq_right hfl] at hInv; sym => fsteps; ftactic =>
    have h1 := hInv _ (by assumption); clear hmfl hInv
    cstepD hsub h1 a' b' st err; dsimp only [cDec1N] at h1
    sym => fsteps; ftactic =>
      cdec hsub h1; cdec hsub h1; sym => fsteps; ftactic =>
        cdec hsub h1; cdec hsub h1; by_cases he : err ≠ 0#32
        · rw [ite_eq_left he] at h1; sym => fsteps; ftactic =>
            cdec hsub h1; cdec hsub h1; cdec hsub h1; cdec hsub h1; sym => fsteps
        rw [ite_eq_right he] at h1; cnot he; by_cases hs2 : st = 2#32
        · rw [ite_eq_left hs2] at h1; subst hs2; sym => fsteps; ftactic =>
            cdec hsub h1; cdec hsub h1; cdec hsub h1; cdec hsub h1; sym => fsteps
        rw [ite_eq_right hs2] at h1; sym => fsteps_nogrp; ftactic =>
          let decP (res : Tup Val tExpB) :=
            cDec Γc rt 1#64 (cDec Γc rt 1#64 (cDec Γc rt a' (cDec Γc rt b' (fun m' => Q res m'))))
          let Pfb (m4 : Mem 64) : Prop :=
            cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a', b', ()) decP m4
          refine wp_join_group (fun () m3 =>
            cCall1 Γc "lk_tc_to_proj_idx" t1 i64 (idxNat, ()) (fun idx m4 =>
              if idx = 0xFFFFFFFFFFFFFFFF#64 then Pfb m4
              else cCall1 Γc "lk_tc_reduce_proj_core" t4 i64 (tc, a', sname, idx, ()) (fun rawPt =>
                mAdoptTcOptRes Γc rt tc rawPt (fun ec => decP (false, false, ec, ())) Pfb (fun pt =>
                  cCall1 Γc "lk_tc_reduce_proj_core" t4 i64 (tc, b', sname, idx, ()) (fun rawPs =>
                    mAdoptTcOptRes Γc rt tc rawPs
                      (fun ec => cDec Γc rt pt (decP (false, false, ec, ())))
                      (cDec Γc rt pt Pfb) (fun ps =>
                        cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, pt, ps, ())
                          (fun res => cDec Γc rt ps (cDec Γc rt pt (decP res))))))) m4) m3) ?_ ?_
          · rintro _ ⟨⟩ m3 hp; dsimp only [Blocks.get] at hp ⊢
            cstep1 hsub hp idx
            refine wp_join_group (fun () m4 => Pfb m4)
              (fun _ _ _ hf => by
                dsimp only [Blocks.get, Pfb, decP] at hf ⊢
                cstepE hsub hf ok eq err; cdec hsub hf; cdec hsub hf; cdec hsub hf; cdec hsub hf
                sym => fsteps) ?_
            intro Jfb hJfb; by_cases hidx : idx = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hidx] at hp; subst hidx; sym => fsteps
            rw [ite_eq_right hidx] at hp; sym => fsteps; ftactic =>
              cstep1 hsub hp rawPt
              refine wp_adoptTcOptRes_grp hsub hp
                (fun ec m' he => by
                  dsimp only [decP] at he; sym => fsteps; ftactic =>
                    cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; sym => fsteps)
                (fun m' hn => by sym => fsteps)
                fun m' hpt => ?_
              sym => fsteps; ftactic =>
                cstep1 hsub hpt rawPs
                refine wp_adoptTcOptRes_grp hsub hpt
                  (fun ec m' he => by
                    dsimp only [decP] at he; sym => fsteps; ftactic =>
                      cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he; cdec hsub he
                      sym => fsteps)
                  (fun m' hn => by sym => fsteps; ftactic => cdec hsub hn; sym => fsteps)
                  fun m' hps => by
                    sym => fsteps; ftactic =>
                      cstepE hsub hps ok eq err; dsimp only [decP] at hps
                      cdec hsub hps; cdec hsub hps; cdec hsub hps; cdec hsub hps
                      cdec hsub hps; cdec hsub hps; sym => fsteps
          · intro J3 hJ3; by_cases hs1 : st = 1#32
            · rw [ite_eq_left (Or.inl hs1)] at h1; subst hs1; sym => fsteps; ftactic => exact h1
            · by_cases hs3 : st = 3#32
              · rw [ite_eq_left (Or.inr hs3)] at h1; subst hs3; sym => fsteps; ftactic => exact h1
              · rw [ite_eq_right (fun hc => hc.elim hs1 hs3)] at h1; sym => fsteps; ftactic =>
                  cdec hsub h1; cdec hsub h1; exact ih (n, a', b') _ (Nat.lt_succ_self n) h1

theorem lk_tc_lazy_delta_proj_reduction_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcLazyDeltaProjReductionSpec Γc xs m Q X →
      Func.wp Γ lk_tc_lazy_delta_proj_reduction.body xs m Q X := by
  dsimp [lk_tc_lazy_delta_proj_reduction]; rintro ⟨tc, tc0, sc0, sname, idxNat, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_lazy_delta_proj_reduction_body
  dsimp only [lkTcLazyDeltaProjReductionSpec, cWrapExpB] at h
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

/-- Cleanup tail for `lean__tc_is_unit_like` inside `ScopedU64Vec` + `ScopedLctxCtx` +
`ScopedRecDepth`. -/
@[expose] def leanTcUnitClean (Γc : Env) (rt tc sh sn ind aData : BitVec 64)
    (Q : Post tExpB) (res : Tup Val tExpB) (m : Mem 64) : Prop :=
  cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, aData, ())
    (cDec Γc rt ind (mScopedLctxExit Γc rt tc sh sn
      (scopedRecDepthExit tc (fun m' => Q res m')))) m

/-- Single field-peel step inside `leanTcUnitFieldLoop`. -/
@[expose] def leanTcUnitFieldStep (Γc : Env) (rt tc st sh sn ind aData cTy hdDom : BitVec 64)
    (Q : Post tExpB) (kNext : BitVec 64 → Mem 64 → Prop) (m2 : Mem 64) : Prop :=
  let cl (res : Tup Val tExpB) := leanTcUnitClean Γc rt tc sh sn ind aData Q res
  cGet Γc cTy 0#32 (fun bn =>
  cCall1 Γc "lk_expr_binder_info" t1 i32 (cTy, ()) (fun bi =>
  cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
    (rt, tc + 8#64, st + 24#64, bn, hdDom, bi, ()) (fun xRaw =>
      mAdoptExpr Γc tc xRaw (fun ec => cDec Γc rt cTy (cl (false, false, ec, ())))
        (fun x => cGet Γc cTy 2#32 (fun bb =>
          cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, bb, x, ()) (fun nxt0Raw =>
            mAdoptExpr Γc tc nxt0Raw
              (fun ec => cDec Γc rt x (cDec Γc rt cTy (cl (false, false, ec, ()))))
              (fun nxt0 =>
                cCall1 Γc "lk_tc_whnf" t2 i64 (tc, nxt0, ()) (fun nxtRaw =>
                  mAdoptTcRes Γc rt tc nxtRaw
                    (fun ec => cDec Γc rt nxt0 (cDec Γc rt x (cDec Γc rt cTy
                      (cl (false, false, ec, ())))))
                    (fun nxt => cDec Γc rt cTy (cDec Γc rt nxt0 (cDec Γc rt x
                      (kNext nxt)))))))))))) m2

/-- Field-checking `while (ctor_ty.is_pi())` loop (Loop 3) of `lean__tc_is_unit_like`. -/
@[expose] def leanTcUnitFieldLoop (Γc : Env) (rt tc st sh sn ind aData : BitVec 64)
    (Q : Post tExpB) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cTy, m =>
    let cl (res : Tup Val tExpB) := leanTcUnitClean Γc rt tc sh sn ind aData Q res
    let nextDom :=
      leanTcUnitFieldStep Γc rt tc st sh sn ind aData cTy
    cTag Γc cTy (fun tag m1 =>
      if tag ≠ 7#32 then cDec Γc rt cTy (cl (true, true, 0#32, ())) m1
      else cGet Γc cTy 1#32 (fun hdDom =>
        mTcIsPropCall Γc tc hdDom (fun ec => cDec Γc rt cTy (cl (false, false, ec, ())))
          (fun hp m2 =>
            if hp = true then
              nextDom hdDom Q (leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q n) m2
            else cCall Γc "lean__tc_is_unit_like" t3 tExpB (rt, tc, hdDom, ())
              (fun (ok, hu, err, ()) m3 =>
                if ok = false then cDec Γc rt cTy (cl (false, false, err, ())) m3
                else if hu = false then cDec Γc rt cTy (cl (true, false, 0#32, ())) m3
                else nextDom hdDom Q (leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q n) m3)
              m2)) m1) m

/-- Parameter-stripping `while (i < args.size())` loop (Loop 2) of `lean__tc_is_unit_like`. -/
@[expose] def leanTcUnitParamLoop (Γc : Env) (rt tc st sh sn ind aData aSz : BitVec 64)
    (Q : Post tExpB) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, cTy, i, m =>
    let cl (res : Tup Val tExpB) := leanTcUnitClean Γc rt tc sh sn ind aData Q res
    if i.ult aSz = true then
      cTag Γc cTy (fun tag m1 =>
        if tag ≠ 7#32 then cDec Γc rt cTy (cl (true, false, 0#32, ())) m1
        else cGet Γc cTy 2#32 (fun bb =>
          cInc Γc bb (cDec Γc rt cTy
            (leanTcUnitParamLoop Γc rt tc st sh sn ind aData aSz Q n bb (i + 1#64)))) m1) m
    else
      cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, cTy, aSz, aData, ()) (fun cty1Raw =>
        mAdoptExpr Γc tc cty1Raw (fun ec => cDec Γc rt cTy (cl (false, false, ec, ())))
          (fun cty1 => cDec Γc rt cTy (fun m1 =>
            ∃ n3 : Nat, leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q n3 cty1 m1))) m

/-- Constructor-body tail of `lean__tc_is_unit_like` once `ctors` is non-empty. -/
@[expose] def leanTcUnitAfterCtors (Γc : Env)
    (rt tc st pool t sh sn ind aData aSz hd ctors : BitVec 64) (Q : Post tExpB)
    (m : Mem 64) : Prop :=
  let cl (res : Tup Val tExpB) := leanTcUnitClean Γc rt tc sh sn ind aData Q res
  cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun ctorNm =>
    mTcFindCinfo Γc tc ctorNm (fun ctorCi m6 =>
      if ctorCi = 0#64 then
        mTcFail Γc tc 1#32 t 0#64 ctorNm (fun ec => cl (false, false, ec, ())) m6
      else cCall1 Γc "lk_cinfo_type" t1 i64 (ctorCi, ()) (fun cTy0 =>
        cCall1 Γc "lk_cinfo_lparams" t1 i64 (ctorCi, ()) (fun cLps =>
        cGet Γc hd 1#32 (fun hLvls =>
        cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cTy0, cLps, hLvls, ())
          (fun ctRaw => mAdoptExpr Γc tc ctRaw (fun ec => cl (false, false, ec, ()))
            (fun ct m7 => ∃ n2 : Nat,
              leanTcUnitParamLoop Γc rt tc st sh sn ind aData aSz Q n2 ct 0#64 m7))))) m6)) m

/-- Post-`while (ind.is_pi())` body of `lean__tc_is_unit_like`. -/
@[expose] def leanTcUnitAfterPi (Γc : Env) (rt tc st pool t sh sn ind : BitVec 64)
    (Q : Post tExpB) (m : Mem 64) : Prop :=
  collectAppArgsSpec Γc rt ind (fun aData aSz hd m1 =>
    let cl (res : Tup Val tExpB) := leanTcUnitClean Γc rt tc sh sn ind aData Q res
    if hd = 0#64 then mTcFailOom Γc tc (fun ec => cl (false, false, ec, ())) m1
    else cTag Γc hd (fun ht m2 =>
      if ht ≠ 4#32 then cl (true, false, 0#32, ()) m2
      else cGet Γc hd 0#32 (fun iNm =>
        mTcHasEta Γc tc iNm (fun ec => cl (false, false, ec, ())) (fun hasE m3 =>
          if hasE = false then cl (true, false, 0#32, ()) m3
          else mTcGetCinfo Γc tc iNm (fun ec => cl (false, false, ec, ())) (fun iInfo =>
            cCall1 Γc "lk_cinfo_is_induct" t1 i32 (iInfo, ()) (fun isI m4 =>
              if isI = 0#32 then cl (true, false, 0#32, ()) m4
              else cCall1 Γc "lk_cinfo_val" t1 i64 (iInfo, ()) (fun iv =>
                cCall1 Γc "lk_induct_val_ctors" t1 i64 (iv, ()) (fun ctors m5 =>
                  if ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64 then cl (true, false, 0#32, ()) m5
                  else leanTcUnitAfterCtors Γc rt tc st pool t sh sn ind aData aSz hd ctors Q m5)
                ) m4)) m3)) m2) m1) m

/-- Leading `while (ind.is_pi())` peeling loop (Loop 1) of `lean__tc_is_unit_like`. -/
@[expose] def leanTcUnitPiLoop (Γc : Env) (rt tc st pool t sh sn : BitVec 64)
    (Q : Post tExpB) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, ind, m =>
    let cl0 (res : Tup Val tExpB) :=
      cDec Γc rt ind (mScopedLctxExit Γc rt tc sh sn (scopedRecDepthExit tc (fun m' => Q res m')))
    cTag Γc ind (fun tag m1 =>
      if tag = 7#32 then
        cGet Γc ind 0#32 (fun bn => cGet Γc ind 1#32 (fun bd =>
        cCall1 Γc "lk_expr_binder_info" t1 i32 (ind, ()) (fun bi =>
        cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
          (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) (fun xRaw =>
            mAdoptExpr Γc tc xRaw (fun ec => cl0 (false, false, ec, ())) (fun x =>
              cGet Γc ind 2#32 (fun bb =>
              cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, bb, x, ()) (fun nxt0Raw =>
                mAdoptExpr Γc tc nxt0Raw (fun ec => cDec Γc rt x (cl0 (false, false, ec, ())))
                  (fun nxt0 =>
                    cCall1 Γc "lk_tc_whnf" t2 i64 (tc, nxt0, ()) (fun nxtRaw =>
                      mAdoptTcRes Γc rt tc nxtRaw
                        (fun ec => cDec Γc rt nxt0 (cDec Γc rt x (cl0 (false, false, ec, ()))))
                        (fun nxt => cDec Γc rt ind (cDec Γc rt nxt0 (cDec Γc rt x
                          (leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n nxt))))))))))))) m1
      else leanTcUnitAfterPi Γc rt tc st pool t sh sn ind Q m1) m

@[expose] def leanTcIsUnitLikeSpec (Γc : Env) : Spec t3 tExpB :=
  fun (rt, tc, t, ()) m Q _ =>
    scopedRecDepthEnter Γc tc
      (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, false, ec, ()) m')) (
      mTcStPool tc (fun st pool =>
      mScopedLctxEnter Γc tc (fun sh sn =>
      cCall1 Γc "lk_tc_whnf" t2 i64 (tc, t, ()) (fun rawInd =>
        mAdoptTcRes Γc rt tc rawInd
          (fun ec => mScopedLctxExit Γc rt tc sh sn
            (scopedRecDepthExit tc (fun m' => Q (false, false, ec, ()) m')))
          (fun ind0 m1 => ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 ind0 m1))))) m

@[expose] def lkTcIsUnitLikeSpec (Γc : Env) : Spec t2 [i32] :=
  fun (tc, t, ()) => cWrapExpB Γc "lean__tc_is_unit_like" t3 tc (fun rt => (rt, tc, t, ()))

private theorem wp_unitLctxRecExit {Γ Γc : Env} (hsub : EnvSub Γc Γ)
    {rt tc sh sn : BitVec 64} {Q : Post tExpB} {X : XPost} {res : Tup Val tExpB}
    {m : Mem 64} {h0 : InlineHint} {r1 r2 : Arg Val .bool} {r3 : Arg Val i32}
    (hres : res = (r1.val, r2.val, r3.val, ()))
    (h : mScopedLctxExit Γc rt tc sh sn (scopedRecDepthExit tc (fun m' => Q res m')) m) :
    wp Γ Q X
      (.load i64 (.var (tc + 8#64)) fun cur =>
       .store (t := i64) (.var sh) (.var (tc + 8#64))
       (.let_ ⟨.add i64, (.var (tc + 8#64), .imm 8#64, ())⟩ fun (a1, ()) =>
        .store (t := i64) (.var sn) (.var a1)
        (.call "lk_dec" (hint := h0) (as := t2) (bs := [i32]) (.var rt, .var cur, ()) fun _ =>
         .group (sig := [[]]) (fun _ => .cons (fun () => .ret (r1, r2, r3, ())) .nil)
           fun (Jr, ()) =>
           .let_ ⟨.cmp .ne i32, (.var 1#32, .imm 0#32, ())⟩ fun (c, ()) =>
           .jnz (.var c)
             (.let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (a1, ()) =>
              .load i64 (.var a1) fun rd =>
              .let_ ⟨.sub i64, (.var rd, .imm 1#64, ())⟩ fun (rd1, ()) =>
              .let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (a2, ()) =>
              .store (t := i64) (.var rd1) (.var a2) (.jump Jr ()))
             (.jump Jr ())))) m := by
  subst hres
  exact wp_scopedLctxExit hsub h fun _ _ hr => by crexit hr

private theorem wp_unitClean {Γ Γc : Env} (hsub : EnvSub Γc Γ)
    {rt tc sh sn ind aData : BitVec 64} {Q : Post tExpB} {X : XPost} {res : Tup Val tExpB}
    {m : Mem 64} {h0 h1 h2 : InlineHint} {r1 r2 : Arg Val .bool} {r3 : Arg Val i32}
    (hres : res = (r1.val, r2.val, r3.val, ()))
    (h : leanTcUnitClean Γc rt tc sh sn ind aData Q res m) :
    wp Γ Q X
      (.call "lk_tc_u64_vec_free" (hint := h0) (as := t2) (bs := []) (.var rt, .var aData, ())
        fun () =>
       .call "lk_dec" (hint := h1) (as := t2) (bs := [i32]) (.var rt, .var ind, ()) fun _ =>
       .load i64 (.var (tc + 8#64)) fun cur =>
       .store (t := i64) (.var sh) (.var (tc + 8#64))
       (.let_ ⟨.add i64, (.var (tc + 8#64), .imm 8#64, ())⟩ fun (a1, ()) =>
        .store (t := i64) (.var sn) (.var a1)
        (.call "lk_dec" (hint := h2) (as := t2) (bs := [i32]) (.var rt, .var cur, ()) fun _ =>
         .group (sig := [[]]) (fun _ => .cons (fun () => .ret (r1, r2, r3, ())) .nil)
           fun (Jr, ()) =>
           .let_ ⟨.cmp .ne i32, (.var 1#32, .imm 0#32, ())⟩ fun (c, ()) =>
           .jnz (.var c)
             (.let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (a1, ()) =>
              .load i64 (.var a1) fun rd =>
              .let_ ⟨.sub i64, (.var rd, .imm 1#64, ())⟩ fun (rd1, ()) =>
              .let_ ⟨.add i64, (.var tc, .imm 48#64, ())⟩ fun (a2, ()) =>
              .store (t := i64) (.var rd1) (.var a2) (.jump Jr ()))
             (.jump Jr ())))) m := by
  dsimp only [leanTcUnitClean] at h; cstep0 hsub h; cdec hsub h
  exact wp_unitLctxRecExit hsub hres h

private abbrev adoptExprTerm {rs : List Ty} (tc raw : BitVec 64) (h0 : InlineHint)
    (body : Tup Val tExpE → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [tExpE]) (fun _ => .cons body .nil) fun Js =>
    .let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun p =>
    .jnz (.var p.fst)
      (.call "lk_tc_set_err" (hint := h0) (as := [i64, i32, i64, i64, i64]) (bs := [])
        (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun _ =>
        .group (sig := [[i32]]) (fun _ => .cons (fun p =>
          .jump Js.fst (.imm false, .imm 0#64, .var p.fst, ())) .nil) fun Js2 =>
          .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun p =>
          .load i32 (.var p.fst) fun ld =>
          .let_ ⟨.cmp .ne i32, (.var ld, .imm 0#32, ())⟩ fun p =>
          .jnz (.var p.fst)
            (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun p =>
             .load i32 (.var p.fst) fun ld => .jump Js2.fst (.var ld, ()))
            (.jump Js2.fst (.imm 15#32, ())))
      (.jump Js.fst (.imm true, .var raw, .imm 0#32, ()))

private abbrev adoptTcResTerm {rs : List Ty} (rt tc raw : BitVec 64) (h0 h1 : InlineHint)
    (body : Tup Val tExpE → Expr Val Cont rs) : Expr Val Cont rs :=
  .group (sig := [tExpE]) (fun _ => .cons body .nil) fun Js =>
    .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun p =>
    .load i32 (.var p.fst) fun ld =>
    .let_ ⟨.cmp .ne i32, (.var ld, .imm 0#32, ())⟩ fun p =>
    .jnz (.var p.fst)
      (.group (sig := [[]]) (fun _ => .cons (fun _ =>
        .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun p =>
        .load i32 (.var p.fst) fun ld =>
        .jump Js.fst (.imm false, .imm 0#64, .var ld, ())) .nil) fun Js1 =>
        .let_ ⟨.cmp .ne i64, (.var raw, .imm 0#64, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.call "lk_dec" (hint := h0) (as := t2) (bs := [i32]) (.var rt, .var raw, ())
            fun _ => .jump Js1.fst ())
          (.jump Js1.fst ()))
      (.let_ ⟨.cmp .eq i64, (.var raw, .imm 0#64, ())⟩ fun p =>
        .jnz (.var p.fst)
          (.call "lk_tc_set_err" (hint := h1) (as := [i64, i32, i64, i64, i64]) (bs := [])
            (.var tc, .imm 15#32, .imm 0#64, .imm 0#64, .imm 0#64, ()) fun _ =>
            .group (sig := [[i32]]) (fun _ => .cons (fun p =>
              .jump Js.fst (.imm false, .imm 0#64, .var p.fst, ())) .nil) fun Js2 =>
              .let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun p =>
              .load i32 (.var p.fst) fun ld =>
              .let_ ⟨.cmp .ne i32, (.var ld, .imm 0#32, ())⟩ fun p =>
              .jnz (.var p.fst)
                (.let_ ⟨.add i64, (.var tc, .imm 72#64, ())⟩ fun p =>
                 .load i32 (.var p.fst) fun ld => .jump Js2.fst (.var ld, ()))
                (.jump Js2.fst (.imm 15#32, ())))
          (.jump Js.fst (.imm true, .var raw, .imm 0#32, ())))

private theorem wp_unitPeelStep {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs}
    {X : XPost} {rt tc e xRaw : BitVec 64} {m : Mem 64}
    {h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 : InlineHint}
    {kErr1 : BitVec 32 → Mem 64 → Prop}
    {kErr2 : BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {kErr3 : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop}
    {kOk : BitVec 64 → Mem 64 → Prop}
    {err1 : Tup Val tExpE → Expr Val Cont rs}
    {err2 : Tup Val tExpE → Tup Val tExpE → Expr Val Cont rs}
    {err3 : Tup Val tExpE → Tup Val tExpE → Tup Val tExpE → Expr Val Cont rs}
    {cont : Tup Val t2 → Expr Val Cont rs}
    (h : mAdoptExpr Γc tc xRaw kErr1 (fun x =>
      cGet Γc e 2#32 (fun bb =>
      cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, bb, x, ()) (fun nxt0Raw =>
        mAdoptExpr Γc tc nxt0Raw (kErr2 x) (fun nxt0 =>
          cCall1 Γc "lk_tc_whnf" t2 i64 (tc, nxt0, ()) (fun nxtRaw =>
            mAdoptTcRes Γc rt tc nxtRaw (kErr3 x nxt0) (fun nxt =>
              cDec Γc rt e (cDec Γc rt nxt0 (cDec Γc rt x (kOk nxt))))))))) m)
    (he1 : ∀ ec m', kErr1 ec m' → wp Γ Q X (err1 (false, 0#64, ec, ())) m')
    (he2 : ∀ x ec m', kErr2 x ec m' →
      wp Γ Q X (err2 (true, x, 0#32, ()) (false, 0#64, ec, ())) m')
    (he3 : ∀ x nxt0 ec m', kErr3 x nxt0 ec m' →
      wp Γ Q X (err3 (true, x, 0#32, ()) (true, nxt0, 0#32, ()) (false, 0#64, ec, ())) m')
    (hok : ∀ nxt m', kOk nxt m' → wp Γ Q X (cont (nxt, 1#64, ())) m') :
    wp Γ Q X
      (adoptExprTerm tc xRaw h0 fun p =>
        .jnz (.var p.fst)
          (.group (sig := [tExpE]) (fun _ => .cons (fun _ =>
            .call "lk_ctor_get" (hint := h1) (as := [i64, i32]) (bs := t1)
              (.var e, .imm 2#32, ()) fun p2 =>
            .call "lk_expr_instantiate1" (hint := h2) (as := t3) (bs := t1)
              (.var rt, .var p2.fst, .var p.snd.fst, ()) fun p3 =>
            adoptExprTerm tc p3.fst h3 fun p4 =>
              .jnz (.var p4.fst)
                (.group (sig := [tExpE]) (fun _ => .cons (fun _ =>
                  .call "lk_tc_whnf" (hint := h4) (as := t2) (bs := t1)
                    (.var tc, .var p4.snd.fst, ()) fun p6 =>
                  adoptTcResTerm rt tc p6.fst h5 h6 fun p7 =>
                    .jnz (.var p7.fst)
                      (.group (sig := [tExpE]) (fun _ => .cons (fun _ =>
                        .group (sig := [t2]) (fun _ => .cons (fun p9 =>
                          .call "lk_dec" (hint := h7) (as := t2) (bs := [i32])
                            (.var rt, .var p4.snd.fst, ()) fun _ =>
                          .call "lk_dec" (hint := h8) (as := t2) (bs := [i32])
                            (.var rt, .var p.snd.fst, ()) fun _ =>
                          cont p9) .nil) fun Ju =>
                        .jnz (.imm true)
                          (.call "lk_dec" (hint := h9) (as := t2) (bs := [i32])
                            (.var rt, .var e, ()) fun _ =>
                            .jump Ju.fst (.var p7.snd.fst, .imm 1#64, ()))
                          (.jump Ju.fst (.var e, .var p7.snd.fst, ()))) .nil) fun Jr =>
                        .jnz (.var p7.fst)
                          (.jump Jr.fst (.imm false, .imm 0#64, .imm 0#32, ()))
                          (.jump Jr.fst (.var p7.fst, .var p7.snd.fst, .var p7.snd.snd.fst, ())))
                      (err3 p p4 p7)) .nil) fun Jq =>
                  .jnz (.var p4.fst)
                    (.jump Jq.fst (.imm false, .imm 0#64, .imm 0#32, ()))
                    (.jump Jq.fst (.var p4.fst, .var p4.snd.fst, .var p4.snd.snd.fst, ())))
                (err2 p p4)) .nil) fun Jp =>
            .jnz (.var p.fst)
              (.jump Jp.fst (.imm false, .imm 0#64, .imm 0#32, ()))
              (.jump Jp.fst (.var p.fst, .var p.snd.fst, .var p.snd.snd.fst, ())))
          (err1 p)) m := by
  refine wp_adoptExpr_grp hsub h (fun ec m' he => by sym => fsteps; ftactic => exact he1 ec m' he)
    fun m' h2 => ?_
  sym => fsteps; ftactic =>
    cstep1 hsub h2 bb; cstep1 hsub h2 nxt0Raw
    refine wp_adoptExpr_grp hsub h2
      (fun ec m' he => by sym => fsteps; ftactic => exact he2 xRaw ec m' he) fun m' h3 => ?_
    sym => fsteps; ftactic =>
      cstep1 hsub h3 nxtRaw
      refine wp_adoptTcRes_grp hsub h3
        (fun ec m' he => by sym => fsteps; ftactic => exact he3 xRaw nxt0Raw ec m' he)
        fun m' h4 => ?_
      sym => fsteps; ftactic =>
        cdec hsub h4; sym => fsteps; ftactic =>
          cdec hsub h4; cdec hsub h4; exact hok nxtRaw _ h4

theorem lean__tc_is_unit_like_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsUnitLikeSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_unit_like.body xs m Q X := by
  dsimp [lean__tc_is_unit_like]; rintro ⟨rt, tc, t, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_unit_like_body; dsimp only [leanTcIsUnitLikeSpec] at h
  refine wp_scopedRecDepth_grp hsub h (fun ec m' hf => by sym => fsteps) fun m0 h0 => ?_
  rcases h0 with ⟨st, R1, hm1, pool, R2, hm2, sh, sn, Rlc, hmlc, h0⟩
  sym => fsteps; ftactic =>
    clear hm1 hm2 hmlc; cstep0 hsub h0; cstep1 hsub h0 rawInd
    refine wp_adoptTcRes_grp hsub h0
      (fun ec m' he => by sym => fsteps; ftactic => exact wp_unitLctxRecExit hsub rfl he)
      fun m' h1 => ?_
    refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
    refine wp_join_group (fun _ m1 =>
      ∃ n1 : Nat, leanTcUnitPiLoop Γc rt tc st pool t sh sn Q n1 rawInd m1)
      ?_ (fun _ hJ => ⟨fun _ => hJ _ _ h1, fun hc => nomatch hc⟩)
    rintro _ _ m1 ⟨n1, hn1⟩
    refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
      (fun p => (p.2, ())) (fun p => p.1)
      (fun p ml => leanTcUnitPiLoop Γc rt tc st pool t sh sn Q p.1 p.2 ml)
      (fun L hL => hL (n1, rawInd) _ hn1) ?_
    rintro L ⟨n, ind⟩ ml hInv ih; dsimp only [Blocks.get]
    cases n with | zero => exact hInv.elim | succ n =>
    dsimp only [leanTcUnitPiLoop] at hInv; cstep1 hsub hInv tag; by_cases hpi : tag = 7#32
    · rw [ite_eq_left hpi] at hInv; subst hpi; sym => fsteps; ftactic =>
        cstep1 hsub hInv bn; cstep1 hsub hInv bd; cstep1 hsub hInv bi; cstep1 hsub hInv xRaw
        refine wp_unitPeelStep hsub hInv ?_ ?_ ?_ ?_
        · intro ec m' he; sym => fsteps; ftactic =>
            cdec hsub he; exact wp_unitLctxRecExit hsub rfl he
        · intro _ ec m' he; sym => fsteps; ftactic =>
            cdec hsub he; cdec hsub he; exact wp_unitLctxRecExit hsub rfl he
        · intro _ _ ec m' he; sym => fsteps; ftactic =>
            cdec hsub he; cdec hsub he; cdec hsub he; exact wp_unitLctxRecExit hsub rfl he
        · intro nxt m' h4; exact ih (n, nxt) m' (Nat.lt_succ_self n) h4
    rw [ite_eq_right hpi] at hInv; clear ih; dsimp only [leanTcUnitAfterPi] at hInv
    sym => fsteps_nogrp; ftactic =>
      refine wp_collectAppArgs_grp hsub hInv fun aData aSz aCap hd m2 h2 => ?_
      by_cases hhd : hd = 0#64
      · rw [ite_eq_left hhd] at h2; subst hhd; sym => fsteps_nogrp; ftactic =>
          refine wp_tcFail_grp hsub h2 fun ec m' he => wp_unitClean hsub rfl he
      rw [ite_eq_right hhd] at h2; sym => fsteps; ftactic =>
        cstep1 hsub h2 ht; by_cases hht : ht ≠ 4#32
        · rw [ite_eq_left hht] at h2; sym => fsteps; ftactic => exact wp_unitClean hsub rfl h2
        rw [ite_eq_right hht] at h2; cnot hht; sym => fsteps; ftactic =>
          cstep1 hsub h2 iNm
          refine wp_tcHasEta_grp hsub h2
            (fun ec m' he => by sym => fsteps; ftactic => exact wp_unitClean hsub rfl he)
            fun hasE m3 h3 => ?_
          cases hasE
          · rw [ite_eq_left rfl] at h3; sym => fsteps; ftactic => exact wp_unitClean hsub rfl h3
          rw [ite_eq_right (by decide : ¬ (true = false))] at h3
          refine ⟨fun _ => ⟨fun _ => ?_, fun hc => nomatch hc⟩, fun hc => nomatch hc⟩
          refine wp_tcGetCinfo_grp hsub h3
            (fun ec m' he => by sym => fsteps; ftactic => exact wp_unitClean hsub rfl he)
            fun iInfo m4 h4 => ?_
          refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
          cstep1 hsub h4 isI; by_cases hii : isI = 0#32
          · rw [ite_eq_left hii] at h4; subst hii; sym => fsteps; ftactic =>
              exact wp_unitClean hsub rfl h4
          rw [ite_eq_right hii] at h4; sym => fsteps; ftactic =>
            cstep1 hsub h4 iv; cstep1 hsub h4 ctors
            refine wp_join_group (fun (okC, ()) m5 =>
              (okC = true → ctors ≠ 0#64 ∧ (ctors &&& 1#64) = 0#64) ∧
              (if okC = false then
                leanTcUnitClean Γc rt tc sh sn ind aData Q (true, false, 0#32, ()) m5
               else leanTcUnitAfterCtors Γc rt tc st pool t sh sn ind aData aSz hd ctors
                Q m5)) ?_ ?_
            · rintro _ ⟨okC, ⟨⟩⟩ m5 ⟨_, h5⟩; cases okC
              · rw [ite_eq_left rfl] at h5; sym => fsteps; ftactic =>
                  exact wp_unitClean hsub rfl h5
              rw [ite_eq_right (by decide : ¬ (true = false))] at h5
              dsimp only [leanTcUnitAfterCtors] at h5
              refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
              cstep1 hsub h5 ctorNm
              refine wp_tcFindCinfo_grp hsub h5 fun ctorCi m6 h6 => ?_
              by_cases hcc : ctorCi = 0#64
              · rw [ite_eq_left hcc] at h6; subst hcc; sym => fsteps_nogrp; ftactic =>
                  refine wp_tcFail_grp hsub h6 fun ec m' he => wp_unitClean hsub rfl he
              rw [ite_eq_right hcc] at h6; sym => fsteps; ftactic =>
                cstep1 hsub h6 cTy0; cstep1 hsub h6 cLps; cstep1 hsub h6 hLvls
                cstep1 hsub h6 ctRaw
                refine wp_adoptExpr_grp hsub h6
                  (fun ec m' he => by
                    sym => fsteps; ftactic => exact wp_unitClean hsub rfl he)
                  fun m' h7 => ?_
                refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
                refine wp_join_group (fun _ m1 =>
                  ∃ n2 : Nat, leanTcUnitParamLoop Γc rt tc st sh sn ind aData aSz Q n2 ctRaw 0#64
                    m1) ?_ (fun _ hJ => ⟨fun _ => hJ _ _ h7, fun hc => nomatch hc⟩)
                rintro _ _ m1 ⟨n2, hn2⟩
                refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
                  (fun p => (p.2.1, p.2.2, ())) (fun p => p.1)
                  (fun p ml => leanTcUnitParamLoop Γc rt tc st sh sn ind aData aSz Q
                    p.1 p.2.1 p.2.2 ml)
                  (fun L2 hL2 => hL2 (n2, ctRaw, 0#64) _ hn2) ?_
                rintro L2 ⟨m2n, cTy, i⟩ ml2 hInv2 ih2; dsimp only [Blocks.get]
                cases m2n with | zero => exact hInv2.elim | succ m2n =>
                dsimp only [leanTcUnitParamLoop] at hInv2; cases hlt : i.ult aSz
                · rw [ite_eq_right (by rw [hlt]; decide)] at hInv2; clear ih2
                  sym => fsteps; ftactic =>
                    cstep1 hsub hInv2 cty1Raw
                    refine wp_adoptExpr_grp hsub hInv2
                      (fun ec m' he => by
                        sym => fsteps; ftactic =>
                          cdec hsub he; exact wp_unitClean hsub rfl he)
                      fun m' h8 => ?_
                    refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
                    refine wp_join_group (fun _ m1 => cDec Γc rt cTy (fun m2 =>
                      ∃ n3 : Nat, leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q
                        n3 cty1Raw m2) m1) ?_
                      (fun _ hJ => ⟨fun _ => hJ _ _ h8, fun hc => nomatch hc⟩)
                    rintro _ _ m1 h8'
                    refine wp_join_group (fun (cTy1, _, ()) m2 =>
                      ∃ n3 : Nat, leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q
                        n3 cTy1 m2) ?_ ?_
                    · rintro _ ⟨cTy1, _, ⟨⟩⟩ m2 ⟨n3, hn3⟩
                      refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
                        (fun p => (p.2, ())) (fun p => p.1)
                        (fun p ml => leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q
                          p.1 p.2 ml)
                        (fun L3 hL3 => hL3 (n3, cTy1) _ hn3) ?_
                      rintro L3 ⟨m3n, cTy3⟩ ml3 hInv3 ih3; dsimp only [Blocks.get]
                      cases m3n with | zero => exact hInv3.elim | succ m3n =>
                      dsimp only [leanTcUnitFieldLoop] at hInv3
                      cstep1 hsub hInv3 tag3; by_cases hpi3 : tag3 ≠ 7#32
                      · rw [ite_eq_left hpi3] at hInv3; sym => fsteps; ftactic =>
                          cdec hsub hInv3; exact wp_unitClean hsub rfl hInv3
                      rw [ite_eq_right hpi3] at hInv3; cnot hpi3
                      sym => fsteps; ftactic =>
                        cstep1 hsub hInv3 hdDom
                        refine wp_tcIsPropCall_grp hsub hInv3
                          (fun ec m' he => by
                            sym => fsteps; ftactic =>
                              cdec hsub he; exact wp_unitClean hsub rfl he)
                          fun hp m9 h9 => ?_
                        refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
                        refine wp_join_group (fun () mA =>
                          leanTcUnitFieldStep Γc rt tc st sh sn ind aData cTy3 hdDom
                            Q (leanTcUnitFieldLoop Γc rt tc st sh sn ind aData Q
                              m3n) mA) ?_ ?_
                        · rintro _ ⟨⟩ mA hA
                          dsimp only [Blocks.get, leanTcUnitFieldStep] at hA ⊢
                          sym => fsteps; ftactic =>
                            cstep1 hsub hA bn; cstep1 hsub hA bi
                            cstep1 hsub hA xRaw
                            refine wp_unitPeelStep hsub hA ?_ ?_ ?_ ?_
                            · intro ec m' he; sym => fsteps; ftactic =>
                                cdec hsub he; exact wp_unitClean hsub rfl he
                            · intro _ ec m' he; sym => fsteps; ftactic =>
                                cdec hsub he; cdec hsub he
                                exact wp_unitClean hsub rfl he
                            · intro _ _ ec m' he; sym => fsteps; ftactic =>
                                cdec hsub he; cdec hsub he; cdec hsub he
                                exact wp_unitClean hsub rfl he
                            · intro nxt m' hD
                              exact ih3 (m3n, nxt) m' (Nat.lt_succ_self m3n) hD
                        · intro J18 hJ18; cases hp
                          · rw [ite_eq_right (by decide : ¬ (false = true))] at h9
                            sym => fsteps; ftactic =>
                              cstepE hsub h9 okU hu errU; cases okU
                              · rw [ite_eq_left rfl] at h9
                                sym => fsteps; ftactic =>
                                  cdec hsub h9; exact wp_unitClean hsub rfl h9
                              rw [ite_eq_right (by decide : ¬ (true = false))] at h9
                              cases hu
                              · rw [ite_eq_left rfl] at h9
                                sym => fsteps; ftactic =>
                                  cdec hsub h9; exact wp_unitClean hsub rfl h9
                              rw [ite_eq_right (by decide : ¬ (true = false))] at h9
                              sym => fsteps; ftactic => exact h9
                          · rw [ite_eq_left rfl] at h9
                            sym => fsteps; ftactic => exact h9
                    · intro J15 hJ15; sym => fsteps; ftactic =>
                        cdec hsub h8'; exact hJ15 (cty1Raw, 1#64, ()) _ h8'
                · rw [ite_eq_left hlt] at hInv2; sym => fsteps; ftactic =>
                    cstep1 hsub hInv2 tag2; by_cases hpi2 : tag2 ≠ 7#32
                    · rw [ite_eq_left hpi2] at hInv2; sym => fsteps; ftactic =>
                        cdec hsub hInv2; exact wp_unitClean hsub rfl hInv2
                    rw [ite_eq_right hpi2] at hInv2; cnot hpi2
                    sym => fsteps; ftactic =>
                      cstep1 hsub hInv2 bb; cstep0 hsub hInv2; cdec hsub hInv2
                      sym => fsteps; ftactic =>
                        exact ih2 (m2n, bb, i + 1#64) _ (Nat.lt_succ_self m2n) hInv2
            · intro Jc hJc; by_cases hcn : ctors = 0#64
              · rw [ite_eq_left (Or.inl hcn)] at h4; subst hcn; sym => fsteps; ftactic =>
                  exact ⟨(fun hc => nomatch hc), h4⟩
              by_cases hsc : (ctors &&& 1#64) ≠ 0#64
              · rw [ite_eq_left (Or.inr hsc)] at h4; sym => fsteps; ftactic =>
                  exact ⟨(fun hc => nomatch hc), h4⟩
              rw [ite_eq_right (fun hc => hc.elim hcn hsc)] at h4
              have hsc0 : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not hsc
              sym => fsteps; ftactic => exact ⟨fun _ => ⟨hcn, hsc0⟩, h4⟩

theorem lk_tc_is_unit_like_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsUnitLikeSpec Γc xs m Q X → Func.wp Γ lk_tc_is_unit_like.body xs m Q X := by
  dsimp [lk_tc_is_unit_like]; rintro ⟨tc, t, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_unit_like_body; dsimp only [lkTcIsUnitLikeSpec, cWrapExpB] at h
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

private theorem lkTcDefEqWp2_std3_bundle : True := by
  let _ := @wp_tcErrCode_grp; let _ := @wp_tcUnfoldWhnfCore_grp
  let _ := @wp_tcPsetContains_grp; let _ := @wp_tcPsetInsert_grp
  let _ := @wp_tcLevelListEquiv_grp; let _ := @wp_tcIsPropCall_grp
  let _ := @wp_nameEq_grp; let _ := @wp_scopedRecDepth_grp
  let _ := @lean__tc_lazy_delta_reduction_step_wp; let _ := @lk_tc_lazy_delta_reduction_step_wp
  let _ := @lean__tc_lazy_delta_reduction_wp; let _ := @lk_tc_lazy_delta_reduction_wp
  let _ := @lean__tc_lazy_delta_proj_reduction_wp; let _ := @lk_tc_lazy_delta_proj_reduction_wp
  let _ := @lean__tc_is_unit_like_wp; let _ := @lk_tc_is_unit_like_wp
  trivial

#assert_std3 lkTcDefEqWp2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
