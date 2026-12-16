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
# Remaining `Recursor.lean` FrameCalc WP Proofs (`8` Fns → `14/14 = 100%`)

Architecture-free (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`) FrameCalc `Func.wp Γ` verification completing `100%` (`14/14`) of
`TypeChecker/Recursor.lean`:
1. `lean__tc_to_cnstr_when_K` & `lk_tc_to_cnstr_when_k`
2. `lean__tc_expand_eta_struct` (including `while (i < nfields)` loop) & `lk_tc_expand_eta_struct`
3. `lean__tc_to_cnstr_when_structure` & `lk_tc_to_cnstr_when_structure`
4. `lean__tc_inductive_reduce_rec` & `lk_tc_inductive_reduce_rec`
5. Composable `lkTcRecursorRemStepEnv` (`8` fns) & `lkTcRecursorAllStepEnv` (`14/14` fns) with
   `lkTcRecursorRem_step_wp` and `lkTcRecursorAll_step_wp` for Wave 4f `EngineWpFullRec.lean`.
6. Concrete finite-`Mem 64` non-vacuity witnesses (`nvRecMemBytes.At nvRecTc`, zero abstract
   `Mem 64` hypotheses) stepping end-to-end through compiled `*_body` (including multi-field
   `expand_eta_struct` loop and full `inductive_reduce_rec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "TypeChecker.EngineWpRecursor leaked forbidden imports: {bad.toList}"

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

public section

/-! ## 1. Prefixed `Recursor` CPS Combinators (Collision-Free for Wave 4f) -/

abbrev recT5i : List Ty := [i64, i64, i64, i64, i64, i32]
abbrev recT4i : List Ty := [i64, i64, i64, i64, i32]
abbrev recT4ii : List Ty := [i64, i64, i64, i64, i32, i32]
abbrev recT3ii : List Ty := [i64, i64, i64, i32, i32]

/-- Pack `(cheap_rec, cheap_proj)` booleans into `TC_CHEAP_REC | TC_CHEAP_PROJ` bitmask. -/
@[expose] def recPackCheap (cr cp : Bool) : BitVec 32 :=
  (if cr then 1#32 else 0#32) ||| (if cp then 2#32 else 0#32)

/-- `lean::tc_find_cinfo(tc, decl_name)`: looks up `decl_name` in `tc->st->env` if non-null. -/
@[expose] def recTcFindCinfo (Γc : Env) (tc nm : BitVec 64)
    (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 (st + 16#64) (fun env m0 =>
    if env ≠ 0#64 then
      mRd64 st (fun rt2 => mRd64 (st + 8#64) (fun pool2 =>
        cCall1 Γc "lk_env_find_rt" t4 i64 (rt2, pool2, env, nm, ()) k)) m0
    else k 0#64 m0)) m

/-- `lean::tc_get_cinfo(tc, decl_name)`: `tc_find_cinfo` with `LK_ERR_UNKNOWN_CONSTANT` on null. -/
@[expose] def recTcGetCinfo (Γc : Env) (tc nm : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  recTcFindCinfo Γc tc nm (fun ci m1 =>
    if ci = 0#64 then mTcFail Γc tc 1#32 0#64 0#64 nm onErr m1
    else onOk ci m1) m

/-- `bname::eq(pool, other)`: pointer-equality fast path before `lk_name_eq`. -/
@[expose] def recNameEq (Γc : Env) (pool a b : BitVec 64)
    (k : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if a = b then k true m
  else cCall1 Γc "lk_name_eq" t3 i32 (pool, a, b, ()) (fun r => k (decide (r ≠ 0#32))) m

/-- `lean::tc_infer_ext(tc, e)`: calls `lk_tc_infer` and adopts via `mAdoptTcRes`. -/
@[expose] def recInferExt (Γc : Env) (rt tc e : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_infer" t2 i64 (tc, e, ())
    (fun raw => mAdoptTcRes Γc rt tc raw onErr onOk) m

/-- `lean::tc_whnf_major_ext(tc, e, cheap_flags)`: `whnf_core` when bit 0 set, else `whnf`. -/
@[expose] def recWhnfMajor (Γc : Env) (rt tc e : BitVec 64) (flags : BitVec 32)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  if (flags &&& 1#32) ≠ 0#32 then
    let cp : BitVec 32 := if (flags &&& 2#32) ≠ 0#32 then 1#32 else 0#32
    cCall1 Γc "lk_tc_whnf_core" t2ii i64 (tc, e, 1#32, cp, ())
      (fun raw => mAdoptTcRes Γc rt tc raw onErr onOk) m
  else
    cCall1 Γc "lk_tc_whnf" t2 i64 (tc, e, ())
      (fun raw => mAdoptTcRes Γc rt tc raw onErr onOk) m

/-- `lean::tc_is_def_eq_ext(tc, t, s)`: calls `lk_tc_is_def_eq`, failing on `LK_TC_ERR = 2`. -/
@[expose] def recIsDefEqExt (Γc : Env) (tc t s : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_is_def_eq" t3 i32 (tc, t, s, ()) (fun r m1 =>
    if r = 2#32 then mTcErrCode Γc tc 13#32 onErr m1
    else onOk (decide (r ≠ 0#32)) m1) m

/-- `lean::tc_is_prop_ext(tc, e)`: calls `lk_tc_is_prop`, failing on `LK_TC_ERR = 2`. -/
@[expose] def recIsPropExt (Γc : Env) (tc e : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_is_prop" t2 i32 (tc, e, ()) (fun r m1 =>
    if r = 2#32 then mTcErrCode Γc tc 13#32 onErr m1
    else onOk (decide (r ≠ 0#32)) m1) m

/-- Check `fn.is_const() && fn.const_name().eq(tc->st->pool, induct_val.name())`. -/
@[expose] def recIsInductConst (Γc : Env) (tc inductVal fn : BitVec 64)
    (onNo : Mem 64 → Prop) (onYes : Mem 64 → Prop) (m : Mem 64) : Prop :=
  cTag Γc fn (fun ft m1 =>
    if ft ≠ 4#32 then onNo m1
    else cGet Γc fn 0#32 (fun fnNm =>
      mTcStPool tc (fun _ pool =>
      cGet Γc inductVal 0#32 (fun cval =>
      cCall1 Γc "lk_cval_name" t1 i64 (cval, ()) (fun indNm =>
      recNameEq Γc pool fnNm indNm (fun eq m2 =>
        if eq = false then onNo m2 else onYes m2))))) m1) m

private abbrev recFindCinfoEntry {rs : List Ty} (tc nm : BitVec 64)
    (Js : Tup Cont [[i64]]) : Expr Val Cont rs :=
  Expr.load i64 (Arg.var tc) fun ld =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var ld, Arg.imm 16, ())⟩ fun p1 =>
  Expr.load i64 (Arg.var p1.1) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide), (Arg.var ld, Arg.imm 0, ())⟩ fun p2 =>
  Expr.jnz (Arg.var p2.1) (Expr.jump Js.1 (Arg.imm 0, ()))
    (Expr.load i64 (Arg.var tc) fun ld1 =>
     Expr.load i64 (Arg.var ld1) fun ld2 =>
     Expr.load i64 (Arg.var tc) fun ld3 =>
     Expr.let_ ⟨OpCode.add i64, (Arg.var ld3, Arg.imm 8, ())⟩ fun p3 =>
     Expr.load i64 (Arg.var p3.1) fun ld4 =>
     Expr.call (as := t4) (bs := [i64]) "lk_env_find_rt"
       (Arg.var ld2, Arg.var ld4, Arg.var ld, Arg.var nm, ()) fun p =>
       Expr.jump Js.1 (Arg.var p.1, ()))

private theorem rec_wp_find_cinfo {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {tc nm : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {cont : BitVec 64 → Mem 64 → Prop}
    {k : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    (h : recTcFindCinfo Γc tc nm cont m)
    (hk : ∀ J (ci : BitVec 64) m', cont ci m' →
      wp Γ Q X (Blocks.get (k (J, ())) .here (ci, ())) m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) k (recFindCinfoEntry tc nm)) m := by
  refine wp_join_group (fun (ci, ()) m' => cont ci m') ?_ ?_; rotate_left
  · intro J hJ; rcases h with ⟨st, R1, hm1, env, R2, hm2, h⟩; by_cases henv : env ≠ 0#64
    · rw [ite_eq_left henv] at h; sym => fsteps; ftactic =>
        clear hm2; rcases h with ⟨rt2, Rrt, hmrt, pool2, Rp, hmp, h⟩
        sym => fsteps; ftactic => clear hm1 hmrt hmp; cstep1 hsub h ci; exact hJ (ci, ()) _ h
    · rw [ite_eq_right henv] at h; cnot henv; sym => fsteps
  rintro J ⟨ci, ⟨⟩⟩ m' hci; exact hk J ci m' hci

private abbrev recCollectArgsEntry {rs : List Ty} (rt e : BitVec 64)
    (Js : Tup Cont [t4]) : Expr Val Cont rs :=
  Expr.call (as := t1) (bs := [i64]) "lk_expr_get_app_num_args" (Arg.var e, ()) fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide), (Arg.var p.1, Arg.imm 0, ())⟩ fun p1 =>
  Expr.jnz (Arg.var p1.1) (Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.var e, ()))
    (Expr.group (sig := [t2])
      (fun _ => Blocks.cons (fun p2 =>
        Expr.call (as := t3) (bs := [i64]) "lk_tc_u64_vec_fill_fwd"
          (Arg.var e, Arg.var p2.1, Arg.var p.1, ()) fun p3 =>
        Expr.jump Js.1 (Arg.var p2.1, Arg.var p.1, Arg.var p2.2.1, Arg.var p3.1, ())) Blocks.nil)
      (fun Js1 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 .bool (by decide),
          (Arg.var p.1, Arg.imm 0, ())⟩ fun p2 =>
        Expr.jnz (Arg.var p2.1)
          (Expr.call (as := t3) (bs := [i64]) "lk_tc_u64_vec_alloc"
            (Arg.var rt, Arg.imm 0, Arg.var p.1, ()) fun p3 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
            (Arg.var p3.1, Arg.imm 0, ())⟩ fun p4 =>
          Expr.jnz (Arg.var p4.1)
            (Expr.jump Js.1 (Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))
            (Expr.jump Js1.1 (Arg.var p3.1, Arg.var p.1, ())))
          (Expr.jump Js1.1 (Arg.imm 0, Arg.imm 0, ()))))

private theorem rec_wp_collect_args {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {rt e : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {k : Tup Cont [t4] → Blocks Val Cont rs [t4]}
    (h : collectAppArgsSpec Γc rt e cont m)
    (hk : ∀ J (data sz cap hd : BitVec 64) m', cont data sz hd m' →
      wp Γ Q X (Blocks.get (k (J, ())) .here (data, sz, cap, hd, ())) m') :
    wp Γ Q X (Expr.group (sig := [t4]) k (recCollectArgsEntry rt e)) m := by
  refine wp_join_group (fun (x : Tup Val t4) m' => cont x.1 x.2.1 x.2.2.2.1 m') ?_ ?_; rotate_left
  · intro Jc hJc; cstep1 hsub h n; by_cases hn : n = 0#64
    · rw [ite_eq_left hn] at h; subst hn; sym => fsteps
    · rw [ite_eq_right hn] at h
      have hgt : (0#64 : BitVec 64).ult n = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
        have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
      sym => fsteps; ftactic =>
        cstep1 hsub h raw; by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h; subst hr; sym => fsteps
        · rw [ite_eq_right hr] at h; sym => fsteps; ftactic =>
            cstep1 hsub h hd; exact hJc (raw, n, n, hd, ()) _ h
  rintro J ⟨data, sz, cap, hd, ⟨⟩⟩ m' hcont; exact hk J data sz cap hd m' hcont

private abbrev recPackCheapExpr {rs : List Ty} (cr cp : Bool)
    (k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p1 =>
    Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p2 =>
      k p1 p2) Blocks.nil)
      (fun Js => Expr.jnz (Arg.var cp) (Expr.jump Js.1 (Arg.imm 2, ()))
        (Expr.jump Js.1 (Arg.imm 0, ())))) Blocks.nil)
    (fun Js => Expr.jnz (Arg.var cr) (Expr.jump Js.1 (Arg.imm 1, ()))
      (Expr.jump Js.1 (Arg.imm 0, ())))

private theorem rec_wp_pack_cheap {Γ : Env} {rs : List Ty} {cr cp : Bool}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i32] → Tup Val [i32] → Expr Val Cont rs}
    (hk : ∀ fl1 fl2 : BitVec 32, fl1 ||| fl2 = recPackCheap cr cp →
      wp Γ Q X (k (fl1, ()) (fl2, ())) m) :
    wp Γ Q X (recPackCheapExpr cr cp k) m := by
  refine wp_join_group (fun (fl1, ()) m1 => fl1 = (if cr then 1#32 else 0#32) ∧ m = m1)
    ?_ ?_; rotate_left
  · intro J1 hJ1; cases cr <;> (sym => fsteps; ftactic => exact ⟨rfl, rfl⟩)
  rintro _ ⟨fl1, ⟨⟩⟩ _ ⟨hfl1, rfl⟩
  refine wp_join_group (fun (fl2, ()) m2 => fl2 = (if cp then 2#32 else 0#32) ∧ m = m2)
    ?_ ?_; rotate_left
  · intro J2 hJ2; cases cp <;> (sym => fsteps; ftactic => exact ⟨rfl, rfl⟩)
  rintro _ ⟨fl2, ⟨⟩⟩ _ ⟨hfl2, rfl⟩
  exact hk fl1 fl2 (by dsimp only [recPackCheap]; rw [hfl1, hfl2])

private abbrev recFailCodeExpr {rs : List Ty} (tc : BitVec 64) (code : BitVec 32)
    (k : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]) : Expr Val Cont rs :=
  Expr.call (as := [i64, i32, i64, i64, i64]) (bs := []) "lk_tc_set_err"
    (Arg.var tc, Arg.imm code, Arg.imm 0, Arg.imm 0, Arg.imm 0, ())
    fun _ => Expr.group (sig := [[i32]]) k
      (fun Js2 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var tc, Arg.imm 72, ())⟩ fun p =>
        Expr.load i32 (Arg.var p.1) fun ld =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
          (Arg.var ld, Arg.imm 0, ())⟩ fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var tc, Arg.imm 72, ())⟩ fun p =>
            Expr.load i32 (Arg.var p.1) fun ld => Expr.jump Js2.1 (Arg.var ld, ()))
          (Expr.jump Js2.1 (Arg.imm code, ())))

private abbrev recFailOomExpr {rs : List Ty} (tc : BitVec 64)
    (k : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]) : Expr Val Cont rs :=
  recFailCodeExpr tc 15#32 k

private abbrev recIsPropExtEntry {rs : List Ty} (tc e : BitVec 64)
    (Js : Tup Cont [[.bool, .bool, i32]]) : Expr Val Cont rs :=
  Expr.call (as := t2) (bs := [i32]) "lk_tc_is_prop" (Arg.var tc, Arg.var e, ()) fun p =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 .bool (by decide), (Arg.var p.1, Arg.imm 2, ())⟩ fun p9 =>
  Expr.jnz (Arg.var p9.1)
    (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun pc =>
      Expr.jump Js.1 (Arg.imm false, Arg.imm false, Arg.var pc.1, ())) Blocks.nil)
      (fun Js1 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var tc, Arg.imm 72, ())⟩ fun p1 =>
        Expr.load i32 (Arg.var p1.1) fun ld =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
          (Arg.var ld, Arg.imm 0, ())⟩ fun p2 =>
        Expr.jnz (Arg.var p2.1)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var tc, Arg.imm 72, ())⟩ fun p3 =>
            Expr.load i32 (Arg.var p3.1) fun ld2 => Expr.jump Js1.1 (Arg.var ld2, ()))
          (recFailCodeExpr tc 13#32 (fun _ => Blocks.cons (fun pc =>
            Expr.jump Js1.1 (Arg.var pc.1, ())) Blocks.nil))))
    (Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
      (Arg.var p.1, Arg.imm 0, ())⟩ fun p3 =>
      Expr.jump Js.1 (Arg.imm true, Arg.var p3.1, Arg.imm 0, ()))

private theorem rec_wp_is_prop_ext {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {tc e : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    {k : Tup Cont [[.bool, .bool, i32]] → Blocks Val Cont rs [[.bool, .bool, i32]]}
    (h : recIsPropExt Γc tc e onErr onOk m)
    (hk : ∀ J (ok b : Bool) (ec : BitVec 32) m',
      (if ok = false then onErr ec m' else onOk b m') →
      wp Γ Q X (Blocks.get (k (J, ())) .here (ok, b, ec, ())) m') :
    wp Γ Q X (Expr.group (sig := [[.bool, .bool, i32]]) k (recIsPropExtEntry tc e)) m := by
  refine wp_join_group (fun (x : Tup Val [.bool, .bool, i32]) m1 =>
    if x.1 = false then onErr x.2.2.1 m1 else onOk x.2.1 m1) ?_ ?_; rotate_left
  · intro Jp hJp; dsimp only [recIsPropExt] at h; cstep1 hsub h pr; by_cases hpr : pr = 2#32
    · rw [ite_eq_left hpr] at h; subst hpr; rcases h with ⟨e1, Re1, hme1, h⟩
      by_cases he1 : e1 ≠ 0#32
      · rw [ite_eq_left he1] at h; sym => fsteps; ftactic => clear hme1; exact h
      · rw [ite_eq_right he1] at h; cnot he1; sym => fsteps; ftactic =>
          clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
          all_goals
            (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
            sym => fsteps; ftactic => clear hme2; exact h
    · rw [ite_eq_right hpr] at h; by_cases hp0 : pr = 0#32
      · subst hp0; sym => fsteps; ftactic => exact h
      · have hbt : decide (pr ≠ 0#32) = true := decide_eq_true hp0
        have hne : (pr != (0 : BitVec 32)) = true := bne_iff_ne.mpr hp0
        rw [hbt] at h; sym => fsteps; ftactic => rw [ite_eq_right Bool.noConfusion, hne]; exact h
  rintro J ⟨ok, b, ec, ⟨⟩⟩ m1 hres; exact hk J ok b ec m1 hres

private abbrev recIndKEntry (rt tc recVal inductVal recData ld : BitVec 64) (fl : BitVec 32)
    (Js : Tup Cont [[i64]]) : Expr Val Cont tExpOE :=
  Expr.call (as := t1) (bs := [i32]) "lk_rec_val_k" (Arg.var recVal, ()) fun p5 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide), (Arg.var p5.1, Arg.imm 0, ())⟩ fun p6 =>
  Expr.jnz (Arg.var p6.1)
    (Expr.call (as := t1) (bs := [i64]) "lk_rec_val_nparams" (Arg.var recVal, ()) fun p7 =>
     Expr.call (as := t1) (bs := [i64]) "lk_nat_to_u64_sat" (Arg.var p7.1, ()) fun p8 =>
     Expr.call (as := recT5i) (bs := tExpE) "lean__tc_to_cnstr_when_K"
       (Arg.var rt, Arg.var tc, Arg.var inductVal, Arg.var p8.1, Arg.var ld, Arg.var fl, ())
       fun p =>
       Expr.jnz (Arg.var p.1)
         (Expr.group (sig := [tExpE]) (fun _ => Blocks.cons (fun _ =>
           Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var ld, ()) fun _ =>
           Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.imm 1, ()) fun _ =>
           Expr.jump Js.1 (Arg.var p.2.1, ())) Blocks.nil)
           (fun Js1 => Expr.jnz (Arg.var p.1)
             (Expr.jump Js1.1 (Arg.imm false, Arg.imm 0, Arg.imm 0, ()))
             (Expr.jump Js1.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, ()))))
         (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
           Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var ld, ()) fun _ =>
           Expr.call (as := t2) (bs := []) "lk_tc_u64_vec_free"
             (Arg.var rt, Arg.var recData, ()) fun _ =>
           Expr.ret (Arg.imm false, Arg.imm false, Arg.imm 0, Arg.var p.2.2.1, ())) Blocks.nil)
           (fun Js1 => Expr.jnz (Arg.var p.1)
             (Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var p.2.1, ())
               fun _ => Expr.jump Js1.1 ())
             (Expr.jump Js1.1 ()))))
    (Expr.jump Js.1 (Arg.var ld, ()))

private theorem rec_wp_ind_k {Γ Γc : Env} (hsub : EnvSub Γc Γ)
    {rt tc recVal inductVal recData maj0 : BitVec 64} {fl : BitVec 32}
    {m : Mem 64} {Q : Post tExpOE} {X : XPost}
    {cont : BitVec 64 → Mem 64 → Prop}
    {k : Tup Cont [[i64]] → Blocks Val Cont tExpOE [[i64]]}
    (h : cCall1 Γc "lk_rec_val_k" t1 i32 (recVal, ()) (fun isK m2 =>
      if isK ≠ 0#32 then
        cCall1 Γc "lk_rec_val_nparams" t1 i64 (recVal, ()) (fun npR =>
        cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npR, ()) (fun nparams =>
        cCall Γc "lean__tc_to_cnstr_when_K" recT5i tExpE
          (rt, tc, inductVal, nparams, maj0, fl, ()) (fun x m3 =>
            if x.1 = false then
              cDec Γc rt maj0 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
                (fun m'' => Q (false, false, 0#64, x.2.2.1, ()) m'')) m3
            else cDec Γc rt maj0 (cDec Γc rt 1#64 (cont x.2.1)) m3))) m2
      else cont maj0 m2) m)
    (hk : ∀ J (maj1 : BitVec 64) m', cont maj1 m' →
      wp Γ Q X (Blocks.get (k (J, ())) .here (maj1, ())) m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) k
      (recIndKEntry rt tc recVal inductVal recData maj0 fl)) m := by
  refine wp_join_group (fun (maj1, ()) m' => cont maj1 m') ?_ ?_; rotate_left
  · intro Jk hJk; cstep1 hsub h isK; by_cases hk0 : isK ≠ 0#32
    · rw [ite_eq_left hk0] at h; sym => fsteps; ftactic =>
        cstep1 hsub h npR; cstep1 hsub h nparams
        cstepE hsub h ok mkV err; cases ok
        · rw [ite_eq_left rfl] at h; sym => fsteps; ftactic =>
            cdec hsub h; cstep0 hsub h; sym => fsteps
        rw [ite_eq_right Bool.noConfusion] at h; sym => fsteps; ftactic =>
          cdec hsub h; cdec hsub h; exact hJk (mkV, ()) _ h
    · rw [ite_eq_right hk0] at h; cnot hk0; sym => fsteps
  rintro J ⟨maj1, ⟨⟩⟩ m' hcont; exact hk J maj1 m' hcont

private abbrev recAdoptExprEntry {rs : List Ty} (tc raw : BitVec 64)
    (Js : Tup Cont [tExpE]) : Expr Val Cont rs :=
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide), (Arg.var raw, Arg.imm 0, ())⟩ fun p4 =>
  Expr.jnz (Arg.var p4.1)
    (recFailOomExpr tc (fun _ => Blocks.cons (fun p =>
      Expr.jump Js.1 (Arg.imm false, Arg.imm 0, Arg.var p.1, ())) Blocks.nil))
    (Expr.jump Js.1 (Arg.imm true, Arg.var raw, Arg.imm 0, ()))

private abbrev recAdoptTcResEntry {rs : List Ty} (rt tc raw : BitVec 64)
    (Js : Tup Cont [tExpE]) : Expr Val Cont rs :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var tc, Arg.imm 72, ())⟩ fun p2 =>
  Expr.load i32 (Arg.var p2.1) fun ld =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide), (Arg.var ld, Arg.imm 0, ())⟩ fun p3 =>
  Expr.jnz (Arg.var p3.1)
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var tc, Arg.imm 72, ())⟩ fun p =>
      Expr.load i32 (Arg.var p.1) fun ld =>
        Expr.jump Js.1 (Arg.imm false, Arg.imm 0, Arg.var ld, ())) Blocks.nil)
      (fun Js1 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ne i64 .bool (by decide),
          (Arg.var raw, Arg.imm 0, ())⟩ fun p4 =>
        Expr.jnz (Arg.var p4.1)
          (Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var raw, ()) fun _ =>
            Expr.jump Js1.1 ())
          (Expr.jump Js1.1 ())))
    (recAdoptExprEntry tc raw Js)

private abbrev recWhnfMajorExpr {rs : List Ty} (rt tc e : BitVec 64) (fl : BitVec 32)
    (k : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]) : Expr Val Cont rs :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
    Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p1 =>
      Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p2 =>
        Expr.group (sig := [tExpE]) k (recAdoptTcResEntry rt tc p2.1)) Blocks.nil)
        (fun Js =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
            (Arg.var p.1, Arg.imm 0, ())⟩ fun p2 =>
          Expr.jnz (Arg.var p2.1)
            (Expr.call (as := t2ii) (bs := [i64]) "lk_tc_whnf_core"
              (Arg.var tc, Arg.var e, Arg.var p.1, Arg.var p1.1, ())
              fun p => Expr.jump Js.1 (Arg.var p.1, ()))
            (Expr.call (as := t2) (bs := [i64]) "lk_tc_whnf" (Arg.var tc, Arg.var e, ())
              fun p => Expr.jump Js.1 (Arg.var p.1, ())))) Blocks.nil)
      (fun Js =>
        Expr.let_ ⟨OpCode.and i32, (Arg.var fl, Arg.imm 2, ())⟩ fun p =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
          (Arg.var p.1, Arg.imm 0, ())⟩ fun p =>
        Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 1, ())) (Expr.jump Js.1 (Arg.imm 0, ()))))
    Blocks.nil)
    (fun Js =>
      Expr.let_ ⟨OpCode.and i32, (Arg.var fl, Arg.imm 1, ())⟩ fun p =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 .bool (by decide),
        (Arg.var p.1, Arg.imm 0, ())⟩ fun p =>
      Expr.jnz (Arg.var p.1) (Expr.jump Js.1 (Arg.imm 1, ())) (Expr.jump Js.1 (Arg.imm 0, ())))

private theorem rec_wp_adopt_expr {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {tc raw : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {k : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    (h : mAdoptExpr Γc tc raw onErr onOk m)
    (hk : ∀ J (ok : Bool) (v : BitVec 64) (err : BitVec 32) m',
      (if ok = false then onErr err m' else onOk v m') →
      wp Γ Q X (Blocks.get (k (J, ())) .here (ok, v, err, ())) m') :
    wp Γ Q X (Expr.group (sig := [tExpE]) k (recAdoptExprEntry tc raw)) m := by
  refine wp_join_group (fun (x : Tup Val tExpE) m1 =>
    if x.1 = false then onErr x.2.2.1 m1 else onOk x.2.1 m1) ?_ ?_; rotate_left
  · intro Ja hJa; dsimp only [mAdoptExpr] at h; by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
        cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
        all_goals
          (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
          sym => fsteps; ftactic => clear hme2; exact h
    · rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => exact h
  rintro J ⟨ok, v, err, ⟨⟩⟩ m1 hres; exact hk J ok v err m1 hres

private theorem rec_wp_oom_fail {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {tc : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {cont : BitVec 32 → Mem 64 → Prop}
    {k : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (h : mTcFailOom Γc tc cont m)
    (hk : ∀ J (ec : BitVec 32) m', cont ec m' →
      wp Γ Q X (Blocks.get (k (J, ())) .here (ec, ())) m') :
    wp Γ Q X (recFailOomExpr tc k) m := by
  dsimp only [mTcFailOom, mTcFail] at h
  cstep0 hsub h
  refine wp_join_group (fun (ec, ()) m' => cont ec m') ?_ ?_; rotate_left
  · intro J hJ; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
    all_goals
      (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
      sym => fsteps
  rintro J ⟨ec, ⟨⟩⟩ m' hcont; exact hk J ec m' hcont

private theorem rec_wp_adopt_tc_res {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {rt tc raw : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {k : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    (h : mAdoptTcRes Γc rt tc raw onErr onOk m)
    (hk : ∀ J (ok : Bool) (v : BitVec 64) (err : BitVec 32) m',
      (if ok = false then onErr err m' else onOk v m') →
      wp Γ Q X (Blocks.get (k (J, ())) .here (ok, v, err, ())) m') :
    wp Γ Q X (Expr.group (sig := [tExpE]) k (recAdoptTcResEntry rt tc raw)) m := by
  refine wp_join_group (fun (x : Tup Val tExpE) m1 =>
    if x.1 = false then onErr x.2.2.1 m1 else onOk x.2.1 m1) ?_ ?_; rotate_left
  · intro Ja hJa; dsimp only [mAdoptTcRes] at h
    rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h; by_cases hrw : raw ≠ 0#64
      · rw [ite_eq_left hrw] at h; sym => fsteps; ftactic =>
          clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
          sym => fsteps; ftactic => clear hme2; exact h
      · rw [ite_eq_right hrw] at h; cnot hrw; sym => fsteps; ftactic => clear hme1; exact h
    rw [ite_eq_right he1] at h; cnot he1; by_cases hrw : raw = 0#64
    · rw [ite_eq_left hrw] at h; subst hrw; sym => fsteps; ftactic =>
        clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
        all_goals
          (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
          sym => fsteps; ftactic => clear hme2; exact h
    rw [ite_eq_right hrw] at h; sym => fsteps; ftactic => clear hme1; exact h
  rintro J ⟨ok, v, err, ⟨⟩⟩ m1 hres; exact hk J ok v err m1 hres

private theorem rec_wp_whnf_major {Γ Γc : Env} {rs : List Ty} (hsub : EnvSub Γc Γ)
    {rt tc e : BitVec 64} {fl : BitVec 32} {m : Mem 64} {Q : Post rs} {X : XPost}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {k : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    (h : recWhnfMajor Γc rt tc e fl onErr onOk m)
    (hk : ∀ J (ok : Bool) (v : BitVec 64) (err : BitVec 32) m',
      (if ok = false then onErr err m' else onOk v m') →
      wp Γ Q X (Blocks.get (k (J, ())) .here (ok, v, err, ())) m') :
    wp Γ Q X (recWhnfMajorExpr rt tc e fl k) m := by
  refine wp_join_group (fun (crV, ()) m1 =>
    crV = (if (fl &&& 1#32) ≠ 0#32 then 1#32 else 0#32) ∧
    recWhnfMajor Γc rt tc e fl onErr onOk m1) ?_ ?_; rotate_left
  · intro Jcr hJcr; by_cases hcr : (fl &&& 1#32) ≠ 0#32
    · sym => fsteps; ftactic => exact ⟨(ite_eq_left hcr).symm, h⟩
    · have := Decidable.of_not_not hcr; sym => fsteps; ftactic => exact ⟨(ite_eq_right hcr).symm, h⟩
  rintro _ ⟨crV, ⟨⟩⟩ m1 ⟨hcrEq, h⟩
  refine wp_join_group (fun (cpV, ()) m1 =>
    cpV = (if (fl &&& 2#32) ≠ 0#32 then 1#32 else 0#32) ∧
    recWhnfMajor Γc rt tc e fl onErr onOk m1) ?_ ?_; rotate_left
  · intro Jcp hJcp; by_cases hcp : (fl &&& 2#32) ≠ 0#32
    · sym => fsteps; ftactic => exact ⟨(ite_eq_left hcp).symm, h⟩
    · have := Decidable.of_not_not hcp; sym => fsteps; ftactic => exact ⟨(ite_eq_right hcp).symm, h⟩
  rintro _ ⟨cpV, ⟨⟩⟩ m1 ⟨hcpEq, h⟩
  refine wp_join_group (fun (rawW, ()) m1 => mAdoptTcRes Γc rt tc rawW onErr onOk m1)
    ?_ ?_; rotate_left
  · intro Jrw hJrw; dsimp only [recWhnfMajor] at h; subst hcrEq hcpEq
    by_cases hcr : (fl &&& 1#32) ≠ 0#32
    · rw [ite_eq_left hcr] at h; rw [ite_eq_left hcr]
      sym => fsteps; ftactic => cstep1 hsub h rawW; exact hJrw (rawW, ()) _ h
    · rw [ite_eq_right hcr] at h; rw [ite_eq_right hcr]
      sym => fsteps; ftactic => cstep1 hsub h rawW; exact hJrw (rawW, ()) _ h
  rintro _ ⟨rawW, ⟨⟩⟩ m1 h
  exact rec_wp_adopt_tc_res hsub h hk

/-! ## 2. `lean__tc_to_cnstr_when_K` & `lk_tc_to_cnstr_when_k` -/

/-- Continuation of `lean__tc_to_cnstr_when_K` once `app_type` heads `induct_val`. -/
@[expose] def recKAfterIndConst (Γc : Env) (rt tc inductVal numParams e eTy appType : BitVec 64)
    (Q : Post tExpE) (m : Mem 64) : Prop :=
  let retOrig (m' : Mem 64) : Prop :=
    cInc Γc e (cDec Γc rt appType (cDec Γc rt eTy (fun m'' => Q (true, e, 0#32, ()) m''))) m'
  cCall Γc "lean__tc_mk_nullary_cnstr" t5 tExpOE (rt, tc, inductVal, appType, numParams, ())
    (fun (ok, hasV, nc, err, ()) m2 =>
      if ok = false then
        cDec Γc rt appType (cDec Γc rt eTy (fun m' => Q (false, 0#64, err, ()) m')) m2
      else if hasV = false then retOrig m2
      else recInferExt Γc rt tc nc
        (fun ec => cDec Γc rt nc (cDec Γc rt appType (cDec Γc rt eTy
          (fun m' => Q (false, 0#64, ec, ()) m'))))
        (fun newTy => recIsDefEqExt Γc tc appType newTy
          (fun ec => cDec Γc rt newTy (cDec Γc rt nc (cDec Γc rt appType
            (cDec Γc rt eTy (fun m' => Q (false, 0#64, ec, ()) m')))))
          (fun deq m3 =>
            if deq = false then
              cInc Γc e (cDec Γc rt newTy (cDec Γc rt nc (cDec Γc rt appType
                (cDec Γc rt eTy (fun m' => Q (true, e, 0#32, ()) m'))))) m3
            else
              cDec Γc rt newTy (cDec Γc rt appType (cDec Γc rt eTy
                (fun m' => Q (true, nc, 0#32, ()) m'))) m3)) m2) m

/-- Continuation of `lean__tc_to_cnstr_when_K` after `app_type` is computed. -/
@[expose] def recKAfterAppType (Γc : Env) (rt tc inductVal numParams e eTy appType : BitVec 64)
    (Q : Post tExpE) (m : Mem 64) : Prop :=
  let retOrig (m' : Mem 64) : Prop :=
    cInc Γc e (cDec Γc rt appType (cDec Γc rt eTy (fun m'' => Q (true, e, 0#32, ()) m''))) m'
  cCall1 Γc "lk_expr_get_app_fn" t1 i64 (appType, ()) (fun appTypeI =>
    recIsInductConst Γc tc inductVal appTypeI retOrig
      (recKAfterIndConst Γc rt tc inductVal numParams e eTy appType Q)) m

@[expose] def leanTcToCnstrWhenKSpec (Γc : Env) : Spec recT5i tExpE :=
  fun (rt, tc, inductVal, numParams, e, flags, ()) m Q _ =>
    recInferExt Γc rt tc e (fun ec m' => Q (false, 0#64, ec, ()) m') (fun eTy =>
      recWhnfMajor Γc rt tc eTy flags
        (fun ec => cDec Γc rt eTy (fun m' => Q (false, 0#64, ec, ()) m'))
        (fun appType => recKAfterAppType Γc rt tc inductVal numParams e eTy appType Q)) m

@[expose] def lkTcToCnstrWhenKSpec (Γc : Env) : Spec recT4ii [i64] :=
  fun (tc, iv, np, e, cr, cp, ()) =>
    cWrapExpE Γc "lean__tc_to_cnstr_when_K" recT5i tc (fun rt =>
      (rt, tc, iv, np, e, recPackCheap (decide (cr ≠ 0#32)) (decide (cp ≠ 0#32)), ()))

theorem lean__tc_to_cnstr_when_K_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcToCnstrWhenKSpec Γc xs m Q X →
      Func.wp Γ lean__tc_to_cnstr_when_K.body xs m Q X := by
  dsimp [lean__tc_to_cnstr_when_K]
  rintro ⟨rt, tc, inductVal, numParams, e, flags, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_to_cnstr_when_K_body
  dsimp only [leanTcToCnstrWhenKSpec, recInferExt, mAdoptTcRes] at h
  sym =>
    ftactic => cstep1 hsub h rawTy
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (x : Tup Val tExpE) m0 =>
        if x.1 = false then Q (false, 0#64, x.2.2.1, ()) m0
        else recWhnfMajor Γc rt tc x.2.1 flags
          (fun ec => cDec Γc rt x.2.1 (fun m' => Q (false, 0#64, ec, ()) m'))
          (fun appType => recKAfterAppType Γc rt tc inductVal numParams e x.2.1 appType Q) m0)
        ?_ ?_; rotate_left
    · ftactic =>
        intro Jt hJt; rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at h; by_cases hr0 : rawTy ≠ 0#64
          · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
              clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
              sym => fsteps; ftactic => clear hme2; exact h
          · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps; ftactic => clear hme1; exact h
        rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : rawTy = 0#64
        · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
            all_goals
              (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
              sym => fsteps; ftactic => clear hme2; exact h
        rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => clear hme1; exact h
    ftactic => rintro _ ⟨okT, rawTy, errT, ⟨⟩⟩ m0 h; cases okT
    · ftactic => simp only [↓reduceIte] at h; sym => fsteps
    ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at h
    fsteps_nogrp; fstep; fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (crV, ()) m1 =>
        crV = (if (flags &&& 1#32) ≠ 0#32 then 1#32 else 0#32) ∧
        recWhnfMajor Γc rt tc rawTy flags
          (fun ec => cDec Γc rt rawTy (fun m' => Q (false, 0#64, ec, ()) m'))
          (fun appType => recKAfterAppType Γc rt tc inductVal numParams e rawTy appType Q) m1)
        ?_ ?_; rotate_left
    · ftactic =>
        intro Jcr hJcr; by_cases hcr : (flags &&& 1#32) ≠ 0#32
        · sym => fsteps; ftactic => exact ⟨(ite_eq_left hcr).symm, h⟩
        · have hcr0 := Decidable.of_not_not hcr
          sym => fsteps; ftactic => exact ⟨(ite_eq_right hcr).symm, h⟩
    ftactic => rintro _ ⟨crV, ⟨⟩⟩ m1 ⟨hcrEq, h⟩
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (cpV, ()) m1 =>
        cpV = (if (flags &&& 2#32) ≠ 0#32 then 1#32 else 0#32) ∧
        recWhnfMajor Γc rt tc rawTy flags
          (fun ec => cDec Γc rt rawTy (fun m' => Q (false, 0#64, ec, ()) m'))
          (fun appType => recKAfterAppType Γc rt tc inductVal numParams e rawTy appType Q) m1)
        ?_ ?_; rotate_left
    · ftactic =>
        intro Jcp hJcp; by_cases hcp : (flags &&& 2#32) ≠ 0#32
        · sym => fsteps; ftactic => exact ⟨(ite_eq_left hcp).symm, h⟩
        · have hcp0 := Decidable.of_not_not hcp
          sym => fsteps; ftactic => exact ⟨(ite_eq_right hcp).symm, h⟩
    ftactic => rintro _ ⟨cpV, ⟨⟩⟩ m1 ⟨hcpEq, h⟩
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (rawApp, ()) m1 =>
        mAdoptTcRes Γc rt tc rawApp
          (fun ec => cDec Γc rt rawTy (fun m' => Q (false, 0#64, ec, ()) m'))
          (fun appType => recKAfterAppType Γc rt tc inductVal numParams e rawTy appType Q) m1)
        ?_ ?_; rotate_left
    · ftactic =>
        intro Jrw hJrw; dsimp only [recWhnfMajor] at h; subst hcrEq hcpEq
        by_cases hcr : (flags &&& 1#32) ≠ 0#32
        · rw [ite_eq_left hcr] at h; rw [ite_eq_left hcr]
          sym => fsteps; ftactic => cstep1 hsub h rawApp; exact hJrw (rawApp, ()) _ h
        · rw [ite_eq_right hcr] at h; rw [ite_eq_right hcr]
          sym => fsteps; ftactic => cstep1 hsub h rawApp; exact hJrw (rawApp, ()) _ h
    ftactic => rintro _ ⟨rawApp, ⟨⟩⟩ m1 h
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (x : Tup Val tExpE) m1 =>
        if x.1 = false then cDec Γc rt rawTy (fun m' => Q (false, 0#64, x.2.2.1, ()) m') m1
        else recKAfterAppType Γc rt tc inductVal numParams e rawTy x.2.1 Q m1) ?_ ?_; rotate_left
    · ftactic =>
        intro Ja hJa; dsimp only [mAdoptTcRes] at h; rcases h with ⟨e1, Re1, hme1, h⟩
        by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at h; by_cases hra : rawApp ≠ 0#64
          · rw [ite_eq_left hra] at h; sym => fsteps; ftactic =>
              clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
              sym => fsteps; ftactic => clear hme2; exact h
          · rw [ite_eq_right hra] at h; cnot hra; sym => fsteps; ftactic => clear hme1; exact h
        rw [ite_eq_right he1] at h; cnot he1; by_cases hra : rawApp = 0#64
        · rw [ite_eq_left hra] at h; subst hra; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
            all_goals
              (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
              sym => fsteps; ftactic => clear hme2; exact h
        rw [ite_eq_right hra] at h; sym => fsteps; ftactic => clear hme1; exact h
    ftactic => rintro _ ⟨okW, appType, errW, ⟨⟩⟩ m1 ha; cases okW
    · ftactic => simp only [↓reduceIte] at ha; sym => fsteps; ftactic => cdec hsub ha; sym => fsteps
    ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at ha; dsimp only [recKAfterAppType] at ha
    fsteps; ftactic => cstep1 hsub ha appTypeI; dsimp only [recIsInductConst] at ha
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun () m2 =>
        cInc Γc e (cDec Γc rt appType (cDec Γc rt rawTy
          (fun m' => Q (true, e, 0#32, ()) m'))) m2) ?_ ?_
    · ftactic =>
        rintro _ ⟨⟩ m2 hret; cstep0 hsub hret; sym => fsteps; ftactic =>
          cdec hsub hret; cdec hsub hret; sym => fsteps
    ftactic => intro Jr hJr; cstep1 hsub ha ft; by_cases hft : ft ≠ 4#32
    · ftactic => rw [ite_eq_left hft] at ha; sym => fsteps; ftactic => exact ha
    ftactic => rw [ite_eq_right hft] at ha; cnot hft
    fsteps; ftactic => cstep1 hsub ha fnNm; rcases ha with ⟨st, R1, hm1, pool, R2, hm2, ha⟩
    fsteps; ftactic =>
      clear hm1 hm2; cstep1 hsub ha cval; cstep1 hsub ha indNm; dsimp only [recNameEq] at ha
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (eq, ()) m2 =>
        if eq = false then
          cInc Γc e (cDec Γc rt appType (cDec Γc rt rawTy (fun m' => Q (true, e, 0#32, ()) m'))) m2
        else recKAfterIndConst Γc rt tc inductVal numParams e rawTy appType Q m2) ?_ ?_; rotate_left
    · ftactic =>
        intro Jeq hJeq; by_cases hnm : fnNm = indNm
        · rw [ite_eq_left hnm] at ha; subst hnm; sym => fsteps; ftactic => exact ha
        · rw [ite_eq_right hnm] at ha; sym => fsteps; ftactic =>
            cstep1 hsub ha nr; by_cases hnr : nr = 0#32
            · subst hnr; rw [ite_eq_left (by decide)] at ha; sym => fsteps; ftactic => exact ha
            · rw [ite_eq_right (by simp [hnr])] at ha; sym => fsteps; ftactic => exact ha
    ftactic => rintro _ ⟨eq, ⟨⟩⟩ m2 heq; cases eq
    · ftactic => simp only [↓reduceIte] at heq; sym => fsteps; ftactic => exact heq
    ftactic =>
      simp only [Bool.true_eq_false, ↓reduceIte] at heq; dsimp only [recKAfterIndConst] at heq
    fsteps; ftactic => cstepOE hsub heq ok hasV nc err; cases ok
    · ftactic =>
        simp only [↓reduceIte] at heq; sym => fsteps; ftactic =>
          cdec hsub heq; cdec hsub heq; sym => fsteps
    ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at heq; cases hasV
    · ftactic =>
        simp only [↓reduceIte] at heq; sym => fsteps; ftactic =>
          cstep0 hsub heq; sym => fsteps; ftactic => cdec hsub heq; cdec hsub heq; sym => fsteps
    ftactic =>
      simp only [Bool.true_eq_false, ↓reduceIte] at heq
      dsimp only [recInferExt, mAdoptTcRes] at heq
    fsteps; ftactic =>
      cstep1 hsub heq rawNt; rcases heq with ⟨e1, Re1, hme1, heq⟩; by_cases he1 : e1 ≠ 0#32
    · ftactic =>
        rw [ite_eq_left he1] at heq; by_cases hrn : rawNt ≠ 0#64
        · rw [ite_eq_left hrn] at heq; sym => fsteps; ftactic =>
            clear hme1; cdec hsub heq; rcases heq with ⟨e2, Re2, hme2, heq⟩
            sym => fsteps; ftactic =>
              clear hme2; cdec hsub heq; cdec hsub heq; cdec hsub heq; sym => fsteps
        · rw [ite_eq_right hrn] at heq; cnot hrn; sym => fsteps; ftactic =>
            clear hme1; cdec hsub heq; cdec hsub heq; cdec hsub heq; sym => fsteps
    ftactic => rw [ite_eq_right he1] at heq; cnot he1; by_cases hrn : rawNt = 0#64
    · ftactic =>
        rw [ite_eq_left hrn] at heq; subst hrn; sym => fsteps; ftactic =>
          clear hme1; cstep0 hsub heq; rcases heq with ⟨e2, Re2, hme2, heq⟩
          by_cases he2 : e2 ≠ 0#32
          all_goals
            (try rw [ite_eq_left he2] at heq); (try (rw [ite_eq_right he2] at heq; cnot he2))
            sym => fsteps; ftactic =>
              clear hme2; cdec hsub heq; cdec hsub heq; cdec hsub heq; sym => fsteps
    ftactic => rw [ite_eq_right hrn] at heq; dsimp only [recIsDefEqExt] at heq
    fsteps; ftactic => clear hme1; cstep1 hsub heq dr; by_cases hdr : dr = 2#32
    · ftactic =>
        rw [ite_eq_left hdr] at heq; subst hdr; rcases heq with ⟨e1, Re1, hme1, heq⟩
        by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at heq; sym => fsteps; ftactic =>
            clear hme1; cdec hsub heq; cdec hsub heq; cdec hsub heq; cdec hsub heq; sym => fsteps
        · rw [ite_eq_right he1] at heq; cnot he1; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub heq; rcases heq with ⟨e2, Re2, hme2, heq⟩
            by_cases he2 : e2 ≠ 0#32
            all_goals
              (try rw [ite_eq_left he2] at heq); (try (rw [ite_eq_right he2] at heq; cnot he2))
              sym => fsteps; ftactic =>
                clear hme2; cdec hsub heq; cdec hsub heq; cdec hsub heq; cdec hsub heq
                sym => fsteps
    ftactic =>
      rw [ite_eq_right hdr] at heq; by_cases hd0 : dr = 0#32
      · subst hd0; rw [ite_eq_left (by decide)] at heq; sym => fsteps; ftactic =>
          cstep0 hsub heq; sym => fsteps; ftactic =>
            cdec hsub heq; cdec hsub heq; cdec hsub heq; cdec hsub heq; sym => fsteps
      · rw [ite_eq_right (by simp [hd0])] at heq; sym => fsteps; ftactic =>
          cdec hsub heq; cdec hsub heq; cdec hsub heq; sym => fsteps

theorem lk_tc_to_cnstr_when_k_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcToCnstrWhenKSpec Γc xs m Q X →
      Func.wp Γ lk_tc_to_cnstr_when_k.body xs m Q X := by
  dsimp [lk_tc_to_cnstr_when_k]; rintro ⟨tc, iv, np, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_to_cnstr_when_k_body; dsimp only [lkTcToCnstrWhenKSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; dsimp only [recPackCheap] at h
  by_cases hcr : cr = 0#32 <;> by_cases hcp : cp = 0#32
  all_goals
    first
    | (subst hcr; subst hcp; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h)
    | (subst hcr; rw [ite_eq_right (by decide), ite_eq_left (by simp [hcp])] at h)
    | (subst hcp; rw [ite_eq_left (by simp [hcr]), ite_eq_right (by decide)] at h)
    | (rw [ite_eq_left (by simp [hcr]), ite_eq_left (by simp [hcp])] at h)
    sym => fsteps; ftactic =>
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

/-! ## 3. `lean__tc_expand_eta_struct` (with `while` Loop) & `lk_tc_expand_eta_struct` -/

/-- Exact `rem`-step recursion for `while (i < nfields)` of `lean__tc_expand_eta_struct`. -/
@[expose] def recExpandEtaLoop (Γc : Env) (rt tc iName e data : BitVec 64)
    (Q : Post tExpE) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, result, m =>
    cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
      (fun m' => Q (true, result, 0#32, ()) m')) m
  | rem + 1, i, result, m =>
    cInc Γc iName (
    cCall1 Γc "lk_box" t1 i64 (i, ()) (fun boxI =>
    cInc Γc e (
    cCall1 Γc "lk_expr_mk_proj" t4 i64 (rt, iName, boxI, e, ()) (fun prRaw =>
      mAdoptExpr Γc tc prRaw
        (fun ec => cDec Γc rt result (cDec Γc rt 1#64
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m' => Q (false, 0#64, ec, ()) m'))))
        (fun pr =>
          cCall1 Γc "lk_expr_mk_app" t3 i64 (rt, result, pr, ()) (fun nxt m2 =>
            if nxt = 0#64 then
              mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64 (cDec Γc rt 1#64
                (cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                  (fun m' => Q (false, 0#64, ec, ()) m'))))) m2
            else
              cDec Γc rt 1#64 (cDec Γc rt 1#64
                (recExpandEtaLoop Γc rt tc iName e data Q rem (i + 1#64) nxt)) m2)))))) m

/-- Continuation of `lean__tc_expand_eta_struct` after `tc_find_cinfo(tc, ctor_name)`. -/
@[expose] def recEtaAfterCtorCi (Γc : Env) (rt tc e data sz ind ctorNm ctorCi : BitVec 64)
    (Q : Post tExpE) (m : Mem 64) : Prop :=
  let freeRet (res : Tup Val tExpE) (m2 : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m' => Q res m') m2
  if ctorCi = 0#64 then
    mTcFail Γc tc 1#32 0#64 0#64 ctorNm (fun ec => freeRet (false, 0#64, ec, ())) m
  else cCall1 Γc "lk_cinfo_is_ctor" t1 i32 (ctorCi, ()) (fun isC m4 =>
    if isC = 0#32 then cInc Γc e (freeRet (true, e, 0#32, ())) m4
    else cCall1 Γc "lk_cinfo_val" t1 i64 (ctorCi, ()) (fun ctorVal =>
      cCall1 Γc "lk_ctor_val_nparams" t1 i64 (ctorVal, ()) (fun npRaw =>
      cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npRaw, ()) (fun nparams =>
      cCall1 Γc "lk_ctor_val_nfields" t1 i64 (ctorVal, ()) (fun nfRaw =>
      cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (nfRaw, ()) (fun nfields =>
      cGet Γc ind 0#32 (fun iName =>
      cGet Γc ind 1#32 (fun lvls =>
      cInc Γc ctorNm (cInc Γc lvls (
      cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, ctorNm, lvls, ()) (fun cRaw =>
        mAdoptExpr Γc tc cRaw (fun ec => freeRet (false, 0#64, ec, ())) (fun c =>
          let cnt := if nparams.ult sz = true then nparams else sz
          cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, c, data, 0#64, cnt, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw (fun ec => cDec Γc rt 1#64 (freeRet (false, 0#64, ec, ())))
              (fun res0 => recExpandEtaLoop Γc rt tc iName e data Q nfields.toNat 0#64 res0)
          )))))))))))) m4) m

/-- Continuation of `lean__tc_expand_eta_struct` after `args.collect_app_args(e_type)`. -/
@[expose] def recEtaAfterCollect (Γc : Env) (rt tc inductVal e data sz ind : BitVec 64)
    (Q : Post tExpE) (m : Mem 64) : Prop :=
  let freeRet (res : Tup Val tExpE) (m2 : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m' => Q res m') m2
  let retOrig (m2 : Mem 64) : Prop := cInc Γc e (freeRet (true, e, 0#32, ())) m2
  if ind = 0#64 then mTcFailOom Γc tc (fun ec => freeRet (false, 0#64, ec, ())) m
  else cTag Γc ind (fun it m2 =>
    if it ≠ 4#32 then retOrig m2
    else cCall1 Γc "lk_induct_val_ctors" t1 i64 (inductVal, ()) (fun ctors m3 =>
      if ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64 then retOrig m3
      else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun ctorNm =>
        recTcFindCinfo Γc tc ctorNm (fun ctorCi =>
          recEtaAfterCtorCi Γc rt tc e data sz ind ctorNm ctorCi Q)) m3) m2) m

@[expose] def leanTcExpandEtaStructSpec (Γc : Env) : Spec t5 tExpE :=
  fun (rt, tc, inductVal, eType, e, ()) m Q _ =>
    collectAppArgsSpec Γc rt eType (fun data sz ind =>
      recEtaAfterCollect Γc rt tc inductVal e data sz ind Q) m

@[expose] def lkTcExpandEtaStructSpec (Γc : Env) : Spec t4 [i64] :=
  fun (tc, iv, eType, e, ()) =>
    cWrapExpE Γc "lean__tc_expand_eta_struct" t5 tc (fun rt => (rt, tc, iv, eType, e, ()))

private theorem rec_bv64_ult_of_add {i nfields : BitVec 64} {rem : Nat}
    (h : i.toNat + (rem + 1) = nfields.toNat) : i.ult nfields = true := by
  simp only [BitVec.ult, decide_eq_true_eq]; omega

private theorem rec_bv64_ult_false_of_eq {i nfields : BitVec 64}
    (h : i.toNat = nfields.toNat) : i.ult nfields = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not]; omega

private theorem rec_bv64_add1_toNat {i nfields : BitVec 64} {rem : Nat}
    (h : i.toNat + (rem + 1) = nfields.toNat) : (i + 1#64).toNat + rem = nfields.toNat := by
  have hlt : i.toNat + 1 < 2 ^ 64 := by have := nfields.isLt; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.one_mod, Nat.mod_eq_of_lt hlt]; omega

theorem lean__tc_expand_eta_struct_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcExpandEtaStructSpec Γc xs m Q X →
      Func.wp Γ lean__tc_expand_eta_struct.body xs m Q X := by
  dsimp [lean__tc_expand_eta_struct]; rintro ⟨rt, tc, inductVal, eType, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_expand_eta_struct_body; dsimp only [leanTcExpandEtaStructSpec] at h
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (x : Tup Val t4) m1 =>
        recEtaAfterCollect Γc rt tc inductVal e x.1 x.2.1 x.2.2.2.1 Q m1) ?_ ?_; rotate_left
    · ftactic =>
        intro Jc hJc; cstep1 hsub h n; by_cases hn : n = 0#64
        · rw [ite_eq_left hn] at h; subst hn; sym => fsteps; ftactic => exact h
        · rw [ite_eq_right hn] at h
          have hgt : (0#64 : BitVec 64).ult n = true := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
            have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
          sym => fsteps; ftactic =>
            cstep1 hsub h raw; by_cases hr : raw = 0#64
            · rw [ite_eq_left hr] at h; subst hr; sym => fsteps; ftactic => exact h
            · rw [ite_eq_right hr] at h; sym => fsteps; ftactic =>
                cstep1 hsub h hd; exact hJc (raw, n, n, hd, ()) _ h
    ftactic =>
      rintro _ ⟨data, sz, cap, ind, ⟨⟩⟩ m1 hd; dsimp only [Blocks.get, recEtaAfterCollect] at hd ⊢
    ftactic => by_cases hi0 : ind = 0#64
    · ftactic =>
        rw [ite_eq_left hi0] at hd; subst hi0; sym => fsteps; ftactic =>
          cstep0 hsub hd; rcases hd with ⟨e2, Re2, hme2, hd⟩; by_cases he2 : e2 ≠ 0#32
          all_goals
            (try rw [ite_eq_left he2] at hd); (try (rw [ite_eq_right he2] at hd; cnot he2))
            sym => fsteps; ftactic => clear hme2; cstep0 hsub hd; sym => fsteps
    ftactic => rw [ite_eq_right hi0] at hd
    fsteps; ftactic => cstep1 hsub hd it; by_cases hit : it ≠ 4#32
    · ftactic =>
        rw [ite_eq_left hit] at hd; sym => fsteps; ftactic =>
          cstep0 hsub hd; cstep0 hsub hd; sym => fsteps
    ftactic => rw [ite_eq_right hit] at hd; cnot hit
    fsteps; ftactic => cstep1 hsub hd ctors
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (okC, ()) m3 =>
        if okC = false then
          cInc Γc e (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m' => Q (true, e, 0#32, ()) m')) m3
        else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun ctorNm =>
          recTcFindCinfo Γc tc ctorNm (fun ctorCi =>
            recEtaAfterCtorCi Γc rt tc e data sz ind ctorNm ctorCi Q)) m3) ?_ ?_; rotate_left
    · ftactic =>
        intro Jc2 hJc2; by_cases hcn : ctors = 0#64
        · rw [ite_eq_left (Or.inl hcn)] at hd; subst hcn; sym => fsteps; ftactic => exact hd
        by_cases hsc : (ctors &&& 1#64) ≠ 0#64
        · rw [ite_eq_left (Or.inr hsc)] at hd; sym => fsteps; ftactic => exact hd
        rw [ite_eq_right (fun hc => hc.elim hcn hsc)] at hd
        have hsc0 := Decidable.of_not_not hsc; sym => fsteps; ftactic => exact hd
    ftactic => rintro _ ⟨okC, ⟨⟩⟩ m3 hd; cases okC
    · ftactic =>
        simp only [↓reduceIte] at hd; sym => fsteps; ftactic =>
          cstep0 hsub hd; cstep0 hsub hd; sym => fsteps
    ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at hd
    fsteps; ftactic => cstep1 hsub hd ctorNm; dsimp only [recTcFindCinfo] at hd
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (x : Tup Val tExpE) m4 =>
        if x.1 = false then
          cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m' => Q (false, 0#64, x.2.2.1, ()) m') m4
        else x.2.1 ≠ 0#64 ∧
          recEtaAfterCtorCi Γc rt tc e data sz ind ctorNm x.2.1 Q m4) ?_ ?_; rotate_left
    · ftactic =>
        intro Jg hJg; sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun (ctorCi, ()) m4 =>
            recEtaAfterCtorCi Γc rt tc e data sz ind ctorNm ctorCi Q m4) ?_ ?_; rotate_left
          · intro Jf hJf; rcases hd with ⟨st, R1, hm1, env, R2, hm2, hd⟩; by_cases henv : env ≠ 0#64
            · rw [ite_eq_left henv] at hd; sym => fsteps; ftactic =>
                clear hm2; rcases hd with ⟨rt2, Rrt, hmrt, pool2, Rp, hmp, hd⟩
                sym => fsteps; ftactic =>
                  clear hm1 hmrt hmp; cstep1 hsub hd ci; exact hJf (ci, ()) _ hd
            · rw [ite_eq_right henv] at hd; cnot henv; sym => fsteps; ftactic =>
                clear hm1 hm2; exact hd
          · rintro _ ⟨ctorCi, ⟨⟩⟩ m4 hci; dsimp only [Blocks.get, recEtaAfterCtorCi] at hci ⊢
            by_cases hci0 : ctorCi = 0#64
            · rw [ite_eq_left hci0] at hci; subst hci0; sym => fsteps; ftactic =>
                cstep0 hsub hci; rcases hci with ⟨e2, Re2, hme2, hci⟩; by_cases he2 : e2 ≠ 0#32
                all_goals
                  (try rw [ite_eq_left he2] at hci); (try (rw [ite_eq_right he2] at hci; cnot he2))
                  sym => fsteps; ftactic => clear hme2; exact hci
            · rw [ite_eq_right hci0] at hci; sym => fsteps; ftactic =>
                exact ⟨hci0, by unfold recEtaAfterCtorCi; rw [ite_eq_right hci0]; exact hci⟩
    ftactic => rintro _ ⟨okG, ctorCi, errG, ⟨⟩⟩ m4 hci; cases okG
    · ftactic =>
        simp only [↓reduceIte] at hci; sym => fsteps; ftactic => cstep0 hsub hci; sym => fsteps
    ftactic =>
      simp only [Bool.true_eq_false, ↓reduceIte] at hci
      rcases hci with ⟨hci0, hci⟩; dsimp only [recEtaAfterCtorCi] at hci
      rw [ite_eq_right hci0] at hci
    fsteps; ftactic => cstep1 hsub hci isC; by_cases hisC : isC = 0#32
    · ftactic =>
        rw [ite_eq_left hisC] at hci; subst hisC; sym => fsteps; ftactic =>
          cstep0 hsub hci; cstep0 hsub hci; sym => fsteps
    ftactic => rw [ite_eq_right hisC] at hci
    fsteps; ftactic =>
      cstep1 hsub hci ctorVal; cstep1 hsub hci npRaw; cstep1 hsub hci nparams
      cstep1 hsub hci nfRaw; cstep1 hsub hci nfields; cstep1 hsub hci iName; cstep1 hsub hci lvls
      cstep0 hsub hci; cstep0 hsub hci; cstep1 hsub hci cRaw; dsimp only [mAdoptExpr] at hci
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (x : Tup Val tExpE) m5 =>
        if x.1 = false then
          cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m' => Q (false, 0#64, x.2.2.1, ()) m') m5
        else
          let cnt := if nparams.ult sz = true then nparams else sz
          cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, x.2.1, data, 0#64, cnt, ()) (fun rRaw =>
            mAdoptExpr Γc tc rRaw
              (fun ec => cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                (fun m' => Q (false, 0#64, ec, ()) m')))
              (fun res0 => recExpandEtaLoop Γc rt tc iName e data Q nfields.toNat 0#64 res0)) m5)
        ?_ ?_; rotate_left
    · ftactic =>
        intro Ja hJa; by_cases hc0 : cRaw = 0#64
        · rw [ite_eq_left hc0] at hci; subst hc0; sym => fsteps; ftactic =>
            cstep0 hsub hci; rcases hci with ⟨e2, Re2, hme2, hci⟩; by_cases he2 : e2 ≠ 0#32
            all_goals
              (try rw [ite_eq_left he2] at hci); (try (rw [ite_eq_right he2] at hci; cnot he2))
              sym => fsteps; ftactic => clear hme2; exact hci
        · rw [ite_eq_right hc0] at hci; sym => fsteps; ftactic => exact hci
    ftactic => rintro _ ⟨ok, c, ec, ⟨⟩⟩ m5 hconst; cases ok
    · ftactic =>
        simp only [↓reduceIte] at hconst; sym => fsteps; ftactic =>
          cstep0 hsub hconst; sym => fsteps
    ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at hconst; cases hlt : nparams.ult sz
    all_goals
      ftactic =>
        (try simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hconst)
        (try simp only [hlt, ↓reduceIte] at hconst)
      fsteps; ftactic => cstep1 hsub hconst rRaw; dsimp only [mAdoptExpr] at hconst
      fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (x : Tup Val tExpE) m7 =>
          if x.1 = false then
            cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
              (fun m' => Q (false, 0#64, x.2.2.1, ()) m')) m7
          else recExpandEtaLoop Γc rt tc iName e data Q nfields.toNat 0#64 x.2.1 m7)
          ?_ ?_; rotate_left
      · ftactic =>
          intro Jr2 hJr2; by_cases hr0 : rRaw = 0#64
          · rw [ite_eq_left hr0] at hconst; subst hr0; sym => fsteps; ftactic =>
              cstep0 hsub hconst; rcases hconst with ⟨e2, Re2, hme2, hconst⟩
              by_cases he2 : e2 ≠ 0#32
              all_goals
                (try rw [ite_eq_left he2] at hconst)
                (try (rw [ite_eq_right he2] at hconst; cnot he2))
                sym => fsteps; ftactic => clear hme2; exact hconst
          · rw [ite_eq_right hr0] at hconst; sym => fsteps; ftactic => exact hconst
      ftactic => rintro _ ⟨okR, res0, ecR, ⟨⟩⟩ m7 hlp; cases okR
      · ftactic =>
          simp only [↓reduceIte] at hlp; sym => fsteps; ftactic =>
            cdec hsub hlp; cstep0 hsub hlp; sym => fsteps
      ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at hlp
      fsteps_nogrp; fstep; fsteps_nogrp; ftactic =>
        refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
          (fun s => (s.2.2, s.2.1, ())) (fun s => s.1)
          (fun s ml => s.2.1.toNat + s.1 = nfields.toNat ∧
            recExpandEtaLoop Γc rt tc iName e data Q s.1 s.2.1 s.2.2 ml) ?_ ?_
        · intro L hL; sym => fsteps; ftactic =>
            exact hL (nfields.toNat, 0#64, res0) _ ⟨by simp, hlp⟩
        rintro L ⟨rem, i, res⟩ ml ⟨hsum, hInv⟩ ih; dsimp only [Blocks.get]
        cases rem with
        | zero =>
          have hlt := rec_bv64_ult_false_of_eq (by omega)
          dsimp only [recExpandEtaLoop] at hInv
          sym => fsteps; ftactic => cdec hsub hInv; cstep0 hsub hInv; sym => fsteps
        | succ rem =>
          have hlt := rec_bv64_ult_of_add hsum
          dsimp only [recExpandEtaLoop] at hInv
          sym =>
            fsteps; ftactic =>
              cstep0 hsub hInv; cstep1 hsub hInv boxI; cstep0 hsub hInv; cstep1 hsub hInv prRaw
              dsimp only [mAdoptExpr] at hInv
            fsteps_nogrp; ftactic =>
              refine wp_join_group (fun (x : Tup Val tExpE) m8 =>
                if x.1 = false then
                  cDec Γc rt res (cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                    (fun m' => Q (false, 0#64, x.2.2.1, ()) m'))) m8
                else cCall1 Γc "lk_expr_mk_app" t3 i64 (rt, res, x.2.1, ()) (fun nxt m9 =>
                  if nxt = 0#64 then mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64 (cDec Γc rt 1#64
                    (cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                      (fun m' => Q (false, 0#64, ec, ()) m'))))) m9
                  else cDec Γc rt 1#64 (cDec Γc rt 1#64
                    (recExpandEtaLoop Γc rt tc iName e data Q rem (i + 1#64) nxt)) m9) m8)
                ?_ ?_; rotate_left
            · ftactic =>
                intro Jp hJp; by_cases hp0 : prRaw = 0#64
                · rw [ite_eq_left hp0] at hInv; subst hp0; sym => fsteps; ftactic =>
                    cstep0 hsub hInv; rcases hInv with ⟨e2, Re2, hme2, hInv⟩
                    by_cases he2 : e2 ≠ 0#32
                    all_goals
                      (try rw [ite_eq_left he2] at hInv)
                      (try (rw [ite_eq_right he2] at hInv; cnot he2))
                      sym => fsteps; ftactic => clear hme2; exact hInv
                · rw [ite_eq_right hp0] at hInv; sym => fsteps; ftactic => exact hInv
            ftactic => rintro _ ⟨okP, pr, ecP, ⟨⟩⟩ m8 hp; cases okP
            · ftactic =>
                simp only [↓reduceIte] at hp; sym => fsteps; ftactic =>
                  cdec hsub hp; cdec hsub hp; cstep0 hsub hp; sym => fsteps
            ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at hp
            fsteps; ftactic => cstep1 hsub hp nxt; by_cases hn0 : nxt = 0#64
            · ftactic =>
                rw [ite_eq_left hn0] at hp; subst hn0; sym => fsteps; ftactic =>
                  cstep0 hsub hp; rcases hp with ⟨e2, Re2, hme2, hp⟩; by_cases he2 : e2 ≠ 0#32
                  all_goals
                    (try rw [ite_eq_left he2] at hp); (try (rw [ite_eq_right he2] at hp; cnot he2))
                    sym => fsteps; ftactic =>
                      clear hme2; cdec hsub hp; cdec hsub hp; cdec hsub hp; cstep0 hsub hp
                      sym => fsteps
            ftactic => rw [ite_eq_right hn0] at hp
            fsteps; ftactic => cdec hsub hp
            fsteps; ftactic =>
              cdec hsub hp
              exact ih (rem, i + 1#64, nxt) _ (Nat.lt_succ_self rem) ⟨rec_bv64_add1_toNat hsum, hp⟩

theorem lk_tc_expand_eta_struct_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcExpandEtaStructSpec Γc xs m Q X →
      Func.wp Γ lk_tc_expand_eta_struct.body xs m Q X := by
  dsimp [lk_tc_expand_eta_struct]; rintro ⟨tc, iv, eType, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_expand_eta_struct_body
  dsimp only [lkTcExpandEtaStructSpec, cWrapExpE] at h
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

/-! ## 4. `lean__tc_to_cnstr_when_structure` & `lk_tc_to_cnstr_when_structure` -/

/-- Continuation of `lean__tc_to_cnstr_when_structure` after `e_type` is computed. -/
@[expose] def recStructAfterEType (Γc : Env) (rt tc inductVal e eTy0 eType : BitVec 64)
    (Q : Post tExpE) (m : Mem 64) : Prop :=
  let retOrig (m' : Mem 64) : Prop :=
    cInc Γc e (cDec Γc rt eType (cDec Γc rt eTy0 (fun m'' => Q (true, e, 0#32, ()) m''))) m'
  cCall1 Γc "lk_expr_get_app_fn" t1 i64 (eType, ()) (fun fn =>
    recIsInductConst Γc tc inductVal fn retOrig (
      cCall Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, inductVal, eType, e, ())
        (fun res => cDec Γc rt eType (cDec Γc rt eTy0 (fun m' => Q res m'))))) m

@[expose] def leanTcToCnstrWhenStructureSpec (Γc : Env) : Spec recT4i tExpE :=
  fun (rt, tc, inductVal, e, flags, ()) m Q _ =>
    let retE (m' : Mem 64) : Prop := cInc Γc e (fun m'' => Q (true, e, 0#32, ()) m'') m'
    cCall1 Γc "lk_induct_val_has_eta" t1 i32 (inductVal, ()) (fun heta m1 =>
      if heta = 0#32 then retE m1
      else cCall1 Γc "lk_tc_is_constructor_app" t2 i32 (tc, e, ()) (fun ica m2 =>
        if ica ≠ 0#32 then retE m2
        else recInferExt Γc rt tc e (fun ec m' => Q (false, 0#64, ec, ()) m') (fun eTy0 =>
          recWhnfMajor Γc rt tc eTy0 flags
            (fun ec => cDec Γc rt eTy0 (fun m' => Q (false, 0#64, ec, ()) m'))
            (fun eType => recStructAfterEType Γc rt tc inductVal e eTy0 eType Q)) m2) m1) m

@[expose] def lkTcToCnstrWhenStructureSpec (Γc : Env) : Spec recT3ii [i64] :=
  fun (tc, iv, e, cr, cp, ()) =>
    cWrapExpE Γc "lean__tc_to_cnstr_when_structure" recT4i tc (fun rt =>
      (rt, tc, iv, e, recPackCheap (decide (cr ≠ 0#32)) (decide (cp ≠ 0#32)), ()))

theorem lean__tc_to_cnstr_when_structure_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcToCnstrWhenStructureSpec Γc xs m Q X →
      Func.wp Γ lean__tc_to_cnstr_when_structure.body xs m Q X := by
  dsimp [lean__tc_to_cnstr_when_structure]
  rintro ⟨rt, tc, inductVal, e, flags, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_to_cnstr_when_structure_body
  dsimp only [leanTcToCnstrWhenStructureSpec] at h
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun () m1 =>
        cInc Γc e (fun m' => Q (true, e, 0#32, ()) m') m1) ?_ ?_
    · ftactic => rintro _ ⟨⟩ m1 hret; cstep0 hsub hret
      fsteps
    ftactic => intro Jret hJret; cstep1 hsub h heta; by_cases hhe : heta = 0#32
    · ftactic => rw [ite_eq_left hhe] at h; subst hhe; sym => fsteps; ftactic => exact h
    ftactic => rw [ite_eq_right hhe] at h
    fsteps; ftactic => cstep1 hsub h ica; by_cases hica : ica ≠ 0#32
    · ftactic => rw [ite_eq_left hica] at h; sym => fsteps; ftactic => exact h
    ftactic => rw [ite_eq_right hica] at h; cnot hica; dsimp only [recInferExt, mAdoptTcRes] at h
    fsteps; ftactic => cstep1 hsub h rawTy0
    fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (x : Tup Val tExpE) m1 =>
        if x.1 = false then Q (false, 0#64, x.2.2.1, ()) m1
        else recWhnfMajor Γc rt tc x.2.1 flags
          (fun ec => cDec Γc rt x.2.1 (fun m' => Q (false, 0#64, ec, ()) m'))
          (fun eType => recStructAfterEType Γc rt tc inductVal e x.2.1 eType Q) m1)
        ?_ ?_; rotate_left
    · ftactic =>
        intro Jt hJt; rcases h with ⟨e1, Re1, hme1, h⟩; by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at h; by_cases hr0 : rawTy0 ≠ 0#64
          · rw [ite_eq_left hr0] at h; sym => fsteps; ftactic =>
              clear hme1; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
              sym => fsteps; ftactic => clear hme2; exact h
          · rw [ite_eq_right hr0] at h; cnot hr0; sym => fsteps; ftactic => clear hme1; exact h
        rw [ite_eq_right he1] at h; cnot he1; by_cases hr0 : rawTy0 = 0#64
        · rw [ite_eq_left hr0] at h; subst hr0; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
            all_goals
              (try rw [ite_eq_left he2] at h); (try (rw [ite_eq_right he2] at h; cnot he2))
              sym => fsteps; ftactic => clear hme2; exact h
        rw [ite_eq_right hr0] at h; sym => fsteps; ftactic => clear hme1; exact h
    ftactic => rintro _ ⟨okT, rawTy0, errT, ⟨⟩⟩ m1 h; cases okT
    · ftactic => simp only [↓reduceIte] at h; sym => fsteps
    ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at h
    fsteps_nogrp; fstep; fsteps_nogrp; ftactic =>
      refine rec_wp_whnf_major hsub h ?_
      intro _ okW eType errW m2 ha; cases okW
      · rw [ite_eq_left rfl] at ha; sym => fsteps; ftactic => cdec hsub ha; sym => fsteps
      rw [ite_eq_right Bool.noConfusion] at ha; dsimp only [recStructAfterEType] at ha
      sym =>
        fsteps; ftactic => cstep1 hsub ha fn; dsimp only [recIsInductConst] at ha
        fsteps_nogrp; ftactic =>
          refine wp_join_group (fun () m3 =>
            cInc Γc e (cDec Γc rt eType (cDec Γc rt rawTy0
              (fun m' => Q (true, e, 0#32, ()) m'))) m3) ?_ ?_
        · ftactic =>
            rintro _ ⟨⟩ m3 ho; cstep0 hsub ho; sym => fsteps; ftactic =>
              cdec hsub ho; cdec hsub ho; sym => fsteps
        ftactic => intro Jo hJo; cstep1 hsub ha ft; by_cases hft : ft ≠ 4#32
        · ftactic => rw [ite_eq_left hft] at ha; sym => fsteps; ftactic => exact ha
        ftactic => rw [ite_eq_right hft] at ha; cnot hft
        fsteps; ftactic => cstep1 hsub ha fnNm; rcases ha with ⟨st, R1, hm1, pool, R2, hm2, ha⟩
        fsteps; ftactic =>
          clear hm1 hm2; cstep1 hsub ha cval; cstep1 hsub ha indNm; dsimp only [recNameEq] at ha
        fsteps_nogrp; ftactic =>
          refine wp_join_group (fun (eq, ()) m3 =>
            if eq = false then
              cInc Γc e (cDec Γc rt eType (cDec Γc rt rawTy0
                (fun m' => Q (true, e, 0#32, ()) m'))) m3
            else cCall Γc "lean__tc_expand_eta_struct" t5 tExpE (rt, tc, inductVal, eType, e, ())
              (fun res => cDec Γc rt eType (cDec Γc rt rawTy0 (fun m' => Q res m'))) m3)
            ?_ ?_; rotate_left
        · ftactic =>
            intro Jeq hJeq; by_cases hnm : fnNm = indNm
            · rw [ite_eq_left hnm] at ha; subst hnm; sym => fsteps; ftactic => exact ha
            · rw [ite_eq_right hnm] at ha; sym => fsteps; ftactic =>
                cstep1 hsub ha nr; by_cases hnr : nr = 0#32
                · subst hnr; rw [ite_eq_left (by decide)] at ha; sym => fsteps; ftactic => exact ha
                · rw [ite_eq_right (by simp [hnr])] at ha; sym => fsteps; ftactic => exact ha
        ftactic => rintro _ ⟨eq, ⟨⟩⟩ m3 heq; cases eq
        · ftactic => simp only [↓reduceIte] at heq; sym => fsteps; ftactic => exact heq
        ftactic => simp only [Bool.true_eq_false, ↓reduceIte] at heq
        fsteps; ftactic => cstepE hsub heq ok v err; cdec hsub heq; cdec hsub heq
        fsteps

theorem lk_tc_to_cnstr_when_structure_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcToCnstrWhenStructureSpec Γc xs m Q X →
      Func.wp Γ lk_tc_to_cnstr_when_structure.body xs m Q X := by
  dsimp [lk_tc_to_cnstr_when_structure]; rintro ⟨tc, iv, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_to_cnstr_when_structure_body
  dsimp only [lkTcToCnstrWhenStructureSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; dsimp only [recPackCheap] at h
  by_cases hcr : cr = 0#32 <;> by_cases hcp : cp = 0#32
  all_goals
    first
    | (subst hcr; subst hcp; rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h)
    | (subst hcr; rw [ite_eq_right (by decide), ite_eq_left (by simp [hcp])] at h)
    | (subst hcp; rw [ite_eq_left (by simp [hcr]), ite_eq_right (by decide)] at h)
    | (rw [ite_eq_left (by simp [hcr]), ite_eq_left (by simp [hcp])] at h)
    sym => fsteps; ftactic =>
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

/-! ## 5. `lean__tc_inductive_reduce_rec` & `lk_tc_inductive_reduce_rec` -/

/-- Stage 4c of `lean__tc_inductive_reduce_rec`: 3 `mk_app_slice` applications after `rhs`. -/
@[expose] def recIndAfterRhs (Γc : Env) (rt tc recVal recData recSz majorIdx major majData majSz
    ruleNf rhs0 : BitVec 64) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  let freeAll (res : Tup Val tExpOE) (m' : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, majData, ())
      (cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m'' => Q res m''))) m'
  cCall1 Γc "lk_rec_val_nparams" t1 i64 (recVal, ()) (fun npR =>
  cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npR, ()) (fun np =>
  cCall1 Γc "lk_rec_val_nmotives" t1 i64 (recVal, ()) (fun nmR =>
  cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (nmR, ()) (fun nm =>
  cCall1 Γc "lk_rec_val_nminors" t1 i64 (recVal, ()) (fun nmiR =>
  cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (nmiR, ()) (fun nmi =>
  cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, rhs0, recData, 0#64, np + nm + nmi, ()) (fun r1 m3 =>
    if r1 = 0#64 then
      mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64 (freeAll (false, false, 0#64, ec, ()))) m3
    else cDec Γc rt 1#64 (
      cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, r1, majData, majSz - ruleNf, ruleNf, ())
        (fun r2 m4 =>
          if r2 = 0#64 then
            mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64 (freeAll (false, false, 0#64, ec, ()))) m4
          else cDec Γc rt 1#64 (fun m5 =>
            if (majorIdx + 1#64).ult recSz = true then
              cCall1 Γc "lk_tc_mk_app_slice" t5 i64
                (rt, r2, recData, majorIdx + 1#64, recSz - majorIdx - 1#64, ()) (fun r3 m6 =>
                  if r3 = 0#64 then
                    mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64
                      (freeAll (false, false, 0#64, ec, ()))) m6
                  else cDec Γc rt 1#64 (freeAll (true, true, r3, 0#32, ())) m6) m5
            else freeAll (true, true, r2, 0#32, ()) m5) m4)) m3))))))) m

/-- Stage 4b of `lean__tc_inductive_reduce_rec`: after `major_args.collect_app_args(major)`. -/
@[expose] def recIndAfterMajorArgs (Γc : Env) (rt tc recFn recInfo recVal recData recSz majorIdx
    major rule majData majSz majHd : BitVec 64) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  let freeAll (res : Tup Val tExpOE) (m' : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, majData, ())
      (cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m'' => Q res m''))) m'
  if majHd = 0#64 then mTcFailOom Γc tc (fun ec => freeAll (false, false, 0#64, ec, ())) m
  else cCall1 Γc "lk_rec_rule_nfields" t1 i64 (rule, ()) (fun rfRaw =>
    cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (rfRaw, ()) (fun ruleNf m1 =>
      if majSz.ult ruleNf = true then freeAll (true, false, 0#64, 0#32, ()) m1
      else cGet Γc recFn 1#32 (fun recUs =>
        cCall1 Γc "lk_cinfo_lparams" t1 i64 (recInfo, ()) (fun recLps =>
        cCall1 Γc "lk_list_length" t1 i64 (recUs, ()) (fun usLen =>
        cCall1 Γc "lk_list_length" t1 i64 (recLps, ()) (fun lpsLen m2 =>
          if usLen ≠ lpsLen then freeAll (true, false, 0#64, 0#32, ()) m2
          else mTcStPool tc (fun _ pool =>
            cCall1 Γc "lk_rec_rule_rhs" t1 i64 (rule, ()) (fun ruleRhs =>
            cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, ruleRhs, recLps, recUs, ())
              (fun rhsRaw =>
                mAdoptExpr Γc tc rhsRaw (fun ec => freeAll (false, false, 0#64, ec, ()))
                  (fun rhs0 => recIndAfterRhs Γc rt tc recVal recData recSz majorIdx major
                    majData majSz ruleNf rhs0 Q)))) m2)))) m1)) m

/-- Stage 4a of `lean__tc_inductive_reduce_rec`: rule lookup & `major_args` collection. -/
@[expose] def recIndAfterNorm (Γc : Env) (rt tc recFn recInfo recVal recData recSz majorIdx
    major : BitVec 64) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_tc_get_rec_rule_for" t3 i64 (tc, recVal, major, ()) (fun rule m1 =>
    if rule = 0#64 then
      cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
        (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m1
    else
      collectAppArgsSpec Γc rt major (fun majData majSz majHd =>
        recIndAfterMajorArgs Γc rt tc recFn recInfo recVal recData recSz majorIdx major
          rule majData majSz majHd Q) m1) m

/-- Stage 3c of `lean__tc_inductive_reduce_rec`: `Nat`/`String` lit conversion or structure-η. -/
@[expose] def recIndAfterWhnf (Γc : Env) (rt tc recFn recInfo recVal inductVal recData recSz
    majorIdx : BitVec 64) (flags : BitVec 32) (major : BitVec 64) (Q : Post tExpOE)
    (m : Mem 64) : Prop :=
  let freeMaj (res : Tup Val tExpOE) (m' : Mem 64) : Prop :=
    cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
      (fun m'' => Q res m'')) m'
  let go (maj' : BitVec 64) : Mem 64 → Prop :=
    recIndAfterNorm Γc rt tc recFn recInfo recVal recData recSz majorIdx maj' Q
  cTag Γc major (fun mt m1 =>
    if mt = 9#32 then
      cGet Γc major 0#32 (fun lv => cTag Γc lv (fun lt m2 =>
        if lt = 0#32 then
          mTcStPool tc (fun _ pool =>
          cCall1 Γc "lk_nat_lit_to_ctor" t3 i64 (rt, pool, major, ()) (fun ncRaw =>
            mAdoptExpr Γc tc ncRaw (fun ec => freeMaj (false, false, 0#64, ec, ()))
              (fun nc => cDec Γc rt major (cDec Γc rt 1#64 (go nc))))) m2
        else
          cCall1 Γc "lk_str_lit_to_ctor" t2 i64 (rt, major, ()) (fun scRaw =>
            mAdoptExpr Γc tc scRaw (fun ec => freeMaj (false, false, 0#64, ec, ()))
              (fun sc => recWhnfMajor Γc rt tc sc flags
                (fun ec => cDec Γc rt sc (freeMaj (false, false, 0#64, ec, ())))
                (fun wsc => cDec Γc rt major (cDec Γc rt 1#64 (cDec Γc rt sc (go wsc)))))) m2)) m1
    else
      cCall Γc "lean__tc_to_cnstr_when_structure" recT4i tExpE
        (rt, tc, inductVal, major, flags, ()) (fun (ok, sm, err, ()) m2 =>
          if ok = false then freeMaj (false, false, 0#64, err, ()) m2
          else cDec Γc rt major (cDec Γc rt 1#64 (go sm)) m2) m1) m

/-- Stage 3b of `lean__tc_inductive_reduce_rec`: `!is_prop(infer(major))` → `whnf_major`. -/
@[expose] def recIndAfterK (Γc : Env) (rt tc recFn recInfo recVal inductVal recData recSz
    majorIdx : BitVec 64) (flags : BitVec 32) (major : BitVec 64) (Q : Post tExpOE)
    (m : Mem 64) : Prop :=
  let freeMaj (res : Tup Val tExpOE) (m' : Mem 64) : Prop :=
    cDec Γc rt major (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ())
      (fun m'' => Q res m'')) m'
  let go (maj' : BitVec 64) : Mem 64 → Prop :=
    recIndAfterWhnf Γc rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags maj' Q
  recInferExt Γc rt tc major (fun ec => freeMaj (false, false, 0#64, ec, ())) (fun mty =>
    recIsPropExt Γc tc mty
      (fun ec => cDec Γc rt mty (freeMaj (false, false, 0#64, ec, ())))
      (fun isP m1 =>
        if isP = false then
          recWhnfMajor Γc rt tc major flags
            (fun ec => cDec Γc rt mty (freeMaj (false, false, 0#64, ec, ())))
            (fun wm => cDec Γc rt major (cDec Γc rt 1#64 (cDec Γc rt mty (go wm)))) m1
        else cDec Γc rt mty (go major) m1)) m

/-- Stage 3a of `lean__tc_inductive_reduce_rec`: after packing `cheap_flags`. -/
@[expose] def recIndAfterFlags (Γc : Env) (rt tc recFn recInfo recVal inductVal recData recSz
    majorIdx : BitVec 64) (flags : BitVec 32) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  let freeRec (res : Tup Val tExpOE) (m' : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ()) (fun m'' => Q res m'') m'
  mRd64 (recData + majorIdx * 8#64) (fun maj0 =>
  cInc Γc maj0 (
  cCall1 Γc "lk_rec_val_k" t1 i32 (recVal, ()) (fun isK m2 =>
    if isK ≠ 0#32 then
      cCall1 Γc "lk_rec_val_nparams" t1 i64 (recVal, ()) (fun npR =>
      cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npR, ()) (fun nparams =>
      cCall Γc "lean__tc_to_cnstr_when_K" recT5i tExpE
        (rt, tc, inductVal, nparams, maj0, flags, ()) (fun (ok, mkV, err, ()) m3 =>
          if ok = false then cDec Γc rt maj0 (freeRec (false, false, 0#64, err, ())) m3
          else cDec Γc rt maj0 (cDec Γc rt 1#64
            (recIndAfterK Γc rt tc recFn recInfo recVal inductVal recData recSz
              majorIdx flags mkV Q)) m3))) m2
    else
      recIndAfterK Γc rt tc recFn recInfo recVal inductVal recData recSz
        majorIdx flags maj0 Q m2))) m

/-- Stage 2 of `lean__tc_inductive_reduce_rec`: after `rec_args.collect_app_args(e)`. -/
@[expose] def recIndAfterRecArgs (Γc : Env) (rt tc recFn recInfo recVal inductVal : BitVec 64)
    (cr cp : Bool) (recData recSz recHd : BitVec 64) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  let freeRec (res : Tup Val tExpOE) (m' : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, recData, ()) (fun m'' => Q res m'') m'
  if recHd = 0#64 then mTcFailOom Γc tc (fun ec => freeRec (false, false, 0#64, ec, ())) m
  else cCall1 Γc "lk_rec_val_get_major_idx" t1 i64 (recVal, ()) (fun majorIdx m1 =>
    if majorIdx.ult recSz = false then freeRec (true, false, 0#64, 0#32, ()) m1
    else recIndAfterFlags Γc rt tc recFn recInfo recVal inductVal recData recSz majorIdx
      (recPackCheap cr cp) Q m1) m

/-- Stage 1c of `lean__tc_inductive_reduce_rec`: after `tc_find_cinfo(tc, major_induct)`. -/
@[expose] def recIndAfterIndCi (Γc : Env) (rt tc e recFn recInfo recVal indCi : BitVec 64)
    (cr cp : Bool) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  if indCi = 0#64 then Q (true, false, 0#64, 0#32, ()) m
  else cCall1 Γc "lk_cinfo_is_induct" t1 i32 (indCi, ()) (fun isInd m6 =>
    if isInd = 0#32 then Q (true, false, 0#64, 0#32, ()) m6
    else cCall1 Γc "lk_cinfo_val" t1 i64 (indCi, ()) (fun inductVal =>
      cCall1 Γc "lk_induct_val_has_large_elim" t1 i32 (inductVal, ()) (fun hle m7 =>
        if hle = 0#32 then Q (true, false, 0#64, 0#32, ()) m7
        else collectAppArgsSpec Γc rt e (fun recData recSz recHd =>
          recIndAfterRecArgs Γc rt tc recFn recInfo recVal inductVal cr cp
            recData recSz recHd Q) m7)) m6) m

/-- Stage 1b of `lean__tc_inductive_reduce_rec`: after `tc_find_cinfo(tc, rec_fn.const_name())`. -/
@[expose] def recIndAfterRecInfo (Γc : Env) (rt tc e recFn recInfo : BitVec 64)
    (cr cp : Bool) (Q : Post tExpOE) (m : Mem 64) : Prop :=
  if recInfo = 0#64 then Q (true, false, 0#64, 0#32, ()) m
  else cCall1 Γc "lk_cinfo_is_rec" t1 i32 (recInfo, ()) (fun isRec m3 =>
    if isRec = 0#32 then Q (true, false, 0#64, 0#32, ()) m3
    else cCall1 Γc "lk_cinfo_val" t1 i64 (recInfo, ()) (fun recVal =>
      cCall1 Γc "lk_rec_val_rules" t1 i64 (recVal, ()) (fun rules m4 =>
        if rules = 0#64 ∨ (rules &&& 1#64) ≠ 0#64 then Q (true, false, 0#64, 0#32, ()) m4
        else cCall1 Γc "lk_rec_val_get_major_induct" t1 i64 (recVal, ()) (fun majIndNm =>
          recTcFindCinfo Γc tc majIndNm (fun indCi =>
            recIndAfterIndCi Γc rt tc e recFn recInfo recVal indCi cr cp Q)) m4)) m3) m

@[expose] def leanTcInductiveReduceRecSpec (Γc : Env) : Spec t3bb tExpOE :=
  fun (rt, tc, e, cr, cp, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (e, ()) (fun recFn =>
    cTag Γc recFn (fun ft m1 =>
      if ft ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m1
      else cGet Γc recFn 0#32 (fun recNm =>
        recTcFindCinfo Γc tc recNm (fun recInfo =>
          recIndAfterRecInfo Γc rt tc e recFn recInfo cr cp Q)) m1)) m

@[expose] def lkTcInductiveReduceRecSpec (Γc : Env) : Spec t2ii [i64] :=
  fun (tc, e, cr, cp, ()) =>
    cWrapExpOE Γc "lean__tc_inductive_reduce_rec" t3bb tc
      (fun rt => (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()))

private abbrev recIndOomRet (rt tc recData majData major : BitVec 64) : Expr Val Cont tExpOE :=
  recFailOomExpr tc (fun _ => Blocks.cons (fun pe =>
    Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.imm 1, ()) fun _ =>
    Expr.call (as := t2) (bs := []) "lk_tc_u64_vec_free" (Arg.var rt, Arg.var majData, ()) fun _ =>
    Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var major, ()) fun _ =>
    Expr.call (as := t2) (bs := []) "lk_tc_u64_vec_free" (Arg.var rt, Arg.var recData, ()) fun _ =>
    Expr.ret (Arg.imm false, Arg.imm false, Arg.imm 0, Arg.var pe.1, ())) Blocks.nil)

private abbrev recIndRhsExpr
    (rt tc recVal recData recSz majorIdx major majData majSz ruleNf rhs0 : BitVec 64) :
    Expr Val Cont tExpOE :=
  Expr.call (as := t1) (bs := [i64]) "lk_rec_val_nparams" (Arg.var recVal, ()) fun p1 =>
  Expr.call (as := t1) (bs := [i64]) "lk_nat_to_u64_sat" (Arg.var p1.1, ()) fun p2 =>
  Expr.call (as := t1) (bs := [i64]) "lk_rec_val_nmotives" (Arg.var recVal, ()) fun p3 =>
  Expr.call (as := t1) (bs := [i64]) "lk_nat_to_u64_sat" (Arg.var p3.1, ()) fun p4 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p2.1, Arg.var p4.1, ())⟩ fun p5 =>
  Expr.call (as := t1) (bs := [i64]) "lk_rec_val_nminors" (Arg.var recVal, ()) fun p6 =>
  Expr.call (as := t1) (bs := [i64]) "lk_nat_to_u64_sat" (Arg.var p6.1, ()) fun p7 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p5.1, Arg.var p7.1, ())⟩ fun p8 =>
  Expr.call (as := t5) (bs := [i64]) "lk_tc_mk_app_slice"
    (Arg.var rt, Arg.var rhs0, Arg.var recData, Arg.imm 0, Arg.var p8.1, ()) fun pr1 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide), (Arg.var pr1.1, Arg.imm 0, ())⟩ fun pc1 =>
  Expr.jnz (Arg.var pc1.1) (recIndOomRet rt tc recData majData major)
    (Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.imm 1, ()) fun _ =>
     Expr.let_ ⟨OpCode.sub i64, (Arg.var majSz, Arg.var ruleNf, ())⟩ fun pnp =>
     Expr.call (as := t5) (bs := [i64]) "lk_tc_mk_app_slice"
       (Arg.var rt, Arg.var pr1.1, Arg.var majData, Arg.var pnp.1, Arg.var ruleNf, ()) fun pr2 =>
     Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
       (Arg.var pr2.1, Arg.imm 0, ())⟩ fun pc2 =>
     Expr.jnz (Arg.var pc2.1) (recIndOomRet rt tc recData majData major)
       (Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.imm 1, ()) fun _ =>
        Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun prhs =>
          Expr.call (as := t2) (bs := []) "lk_tc_u64_vec_free"
            (Arg.var rt, Arg.var majData, ()) fun _ =>
          Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var major, ()) fun _ =>
          Expr.call (as := t2) (bs := []) "lk_tc_u64_vec_free"
            (Arg.var rt, Arg.var recData, ()) fun _ =>
          Expr.ret (Arg.imm true, Arg.imm true, Arg.var prhs.1, Arg.imm 0, ())) Blocks.nil)
          (fun Js =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var majorIdx, Arg.imm 1, ())⟩ fun pmi1 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 .bool (by decide),
              (Arg.var recSz, Arg.var pmi1.1, ())⟩ fun pc3 =>
            Expr.jnz (Arg.var pc3.1)
              (Expr.let_ ⟨OpCode.sub i64, (Arg.var recSz, Arg.var majorIdx, ())⟩ fun ps1 =>
               Expr.let_ ⟨OpCode.sub i64, (Arg.var ps1.1, Arg.imm 1, ())⟩ fun ps2 =>
               Expr.let_ ⟨OpCode.add i64, (Arg.var majorIdx, Arg.imm 1, ())⟩ fun pmi2 =>
               Expr.call (as := t5) (bs := [i64]) "lk_tc_mk_app_slice"
                 (Arg.var rt, Arg.var pr2.1, Arg.var recData, Arg.var pmi2.1, Arg.var ps2.1, ())
                 fun pr3 =>
               Expr.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
                 (Arg.var pr3.1, Arg.imm 0, ())⟩ fun pc4 =>
               Expr.jnz (Arg.var pc4.1) (recIndOomRet rt tc recData majData major)
                 (Expr.call (as := t2) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.imm 1, ()) fun _ =>
                  Expr.jump Js.1 (Arg.var pr3.1, ())))
              (Expr.jump Js.1 (Arg.var pr2.1, ())))))

private theorem rec_wp_ind_rhs {Γ Γc : Env} (hsub : EnvSub Γc Γ)
    {rt tc recVal recData recSz majorIdx major majData majSz ruleNf rhs0 : BitVec 64}
    {m : Mem 64} {Q : Post tExpOE} {X : XPost}
    (hr : recIndAfterRhs Γc rt tc recVal recData recSz majorIdx major majData majSz
      ruleNf rhs0 Q m) :
    wp Γ Q X (recIndRhsExpr rt tc recVal recData recSz majorIdx major majData majSz
      ruleNf rhs0) m := by
  dsimp only [recIndAfterRhs] at hr
  cstep1 hsub hr npR; cstep1 hsub hr np; cstep1 hsub hr nmR; cstep1 hsub hr nm
  sym =>
    fsteps; ftactic => cstep1 hsub hr nmiR; cstep1 hsub hr nmi
    fsteps; ftactic => cstep1 hsub hr r1; by_cases hr1 : r1 = 0#64
    · ftactic =>
        rw [ite_eq_left hr1] at hr; subst hr1; sym => fsteps; ftactic =>
          refine rec_wp_oom_fail hsub hr ?_
          intro _ ec m' hr; sym => fsteps; ftactic =>
            cdec hsub hr; cstep0 hsub hr; cdec hsub hr; cstep0 hsub hr; sym => fsteps
    ftactic => rw [ite_eq_right hr1] at hr
    fsteps; ftactic => cdec hsub hr
    fsteps; ftactic => cstep1 hsub hr r2; by_cases hr2 : r2 = 0#64
    · ftactic =>
        rw [ite_eq_left hr2] at hr; subst hr2; sym => fsteps; ftactic =>
          refine rec_wp_oom_fail hsub hr ?_
          intro _ ec m' hr; sym => fsteps; ftactic =>
            cdec hsub hr; cstep0 hsub hr; cdec hsub hr; cstep0 hsub hr; sym => fsteps
    ftactic => rw [ite_eq_right hr2] at hr
    fsteps; ftactic => cdec hsub hr; cases hex : (majorIdx + 1#64).ult recSz
    · ftactic =>
        rw [hex, ite_eq_right Bool.noConfusion] at hr; sym => fsteps; ftactic =>
          cstep0 hsub hr; cdec hsub hr; cstep0 hsub hr; sym => fsteps
    ftactic => rw [hex, ite_eq_left rfl] at hr
    fsteps; ftactic => cstep1 hsub hr r3; by_cases hr3 : r3 = 0#64
    · ftactic =>
        rw [ite_eq_left hr3] at hr; subst hr3; sym => fsteps; ftactic =>
          refine rec_wp_oom_fail hsub hr ?_
          intro _ ec m' hr; sym => fsteps; ftactic =>
            cdec hsub hr; cstep0 hsub hr; cdec hsub hr; cstep0 hsub hr; sym => fsteps
    ftactic => rw [ite_eq_right hr3] at hr
    fsteps; ftactic => cdec hsub hr
    fsteps; ftactic => cstep0 hsub hr; cdec hsub hr; cstep0 hsub hr
    fsteps

theorem lean__tc_inductive_reduce_rec_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInductiveReduceRecSpec Γc xs m Q X →
      Func.wp Γ lean__tc_inductive_reduce_rec.body xs m Q X := by
  dsimp [lean__tc_inductive_reduce_rec]; rintro ⟨rt, tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_inductive_reduce_rec_body; dsimp only [leanTcInductiveReduceRecSpec] at h
  cstep1 hsub h recFn; cstep1 hsub h ft; by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft] at h; sym => fsteps
  rw [ite_eq_right hft] at h; cnot hft; sym =>
    fsteps; ftactic => cstep1 hsub h recNm
    fsteps_nogrp; ftactic =>
      refine rec_wp_find_cinfo hsub h ?_
      intro _ recInfo m2 hri; dsimp only [Blocks.get, recIndAfterRecInfo] at hri ⊢
      by_cases hri0 : recInfo = 0#64
      · rw [ite_eq_left hri0] at hri; subst hri0; sym => fsteps
      rw [ite_eq_right hri0] at hri; sym =>
        fsteps; ftactic => cstep1 hsub hri isRec; by_cases hir : isRec = 0#32
        · ftactic => rw [ite_eq_left hir] at hri; subst hir; sym => fsteps
        ftactic => rw [ite_eq_right hir] at hri
        fsteps; ftactic => cstep1 hsub hri recVal; cstep1 hsub hri rules
        fsteps_nogrp; ftactic =>
          refine wp_join_group (fun (okR, ()) m4 =>
            if okR = false then Q (true, false, 0#64, 0#32, ()) m4
            else cCall1 Γc "lk_rec_val_get_major_induct" t1 i64 (recVal, ()) (fun majIndNm =>
              recTcFindCinfo Γc tc majIndNm (fun indCi =>
                recIndAfterIndCi Γc rt tc e recFn recInfo recVal indCi cr cp Q)) m4)
            ?_ ?_; rotate_left
        · ftactic =>
            intro Jrl hJrl; by_cases hcn : rules = 0#64
            · rw [ite_eq_left (Or.inl hcn)] at hri; subst hcn; sym => fsteps; ftactic => exact hri
            by_cases hsc : (rules &&& 1#64) ≠ 0#64
            · rw [ite_eq_left (Or.inr hsc)] at hri; sym => fsteps; ftactic => exact hri
            rw [ite_eq_right (fun hc => hc.elim hcn hsc)] at hri
            have hsc0 := Decidable.of_not_not hsc; sym => fsteps; ftactic => exact hri
        ftactic => rintro _ ⟨okR, ⟨⟩⟩ m4 hru; cases okR
        · ftactic => dsimp only at hru; rw [ite_eq_left rfl] at hru; sym => fsteps
        ftactic => dsimp only at hru; rw [ite_eq_right Bool.noConfusion] at hru
        fsteps; ftactic => cstep1 hsub hru majIndNm
        fsteps_nogrp; ftactic =>
          refine rec_wp_find_cinfo hsub hru ?_
          intro _ indCi m5 hic; dsimp only [Blocks.get, recIndAfterIndCi] at hic ⊢
          by_cases hic0 : indCi = 0#64
          · rw [ite_eq_left hic0] at hic; subst hic0; sym => fsteps
          rw [ite_eq_right hic0] at hic; sym =>
            fsteps; ftactic => cstep1 hsub hic isInd; by_cases hii : isInd = 0#32
            · ftactic => rw [ite_eq_left hii] at hic; subst hii; sym => fsteps
            ftactic => rw [ite_eq_right hii] at hic
            fsteps; ftactic =>
              cstep1 hsub hic inductVal; cstep1 hsub hic hle; by_cases hle0 : hle = 0#32
            · ftactic => rw [ite_eq_left hle0] at hic; subst hle0; sym => fsteps
            ftactic => rw [ite_eq_right hle0] at hic
            fsteps_nogrp; ftactic =>
              clear hft hri0 hir hic0 hii hle0
              refine rec_wp_collect_args hsub hic ?_
              intro _ recData recSz recCap recHd m8 hra
              dsimp only [Blocks.get, recIndAfterRecArgs] at hra ⊢
              by_cases hrh0 : recHd = 0#64
              · rw [ite_eq_left hrh0] at hra; subst hrh0; sym => fsteps; ftactic =>
                  refine rec_wp_oom_fail hsub hra ?_
                  intro _ ec m' hra; sym => fsteps; ftactic => cstep0 hsub hra; sym => fsteps
              rw [ite_eq_right hrh0] at hra; sym =>
                fsteps; ftactic => cstep1 hsub hra majorIdx; cases hlt : majorIdx.ult recSz
                · ftactic =>
                    rw [hlt, ite_eq_left rfl] at hra; sym => fsteps; ftactic =>
                      cstep0 hsub hra; sym => fsteps
                ftactic => rw [hlt, ite_eq_right Bool.noConfusion] at hra
                fsteps_nogrp; ftactic =>
                  refine rec_wp_pack_cheap fun fl1 fl2 hfl => ?_
                  rw [← hfl] at hra; dsimp only [recIndAfterFlags] at hra
                  rcases hra with ⟨maj0, Rmj, hmj, hra⟩
                  sym =>
                    fsteps; ftactic => clear hmj; cstep0 hsub hra
                    fsteps_nogrp; ftactic =>
                      refine rec_wp_ind_k (cont := fun maj1 =>
                        recIndAfterK Γc rt tc recFn recInfo recVal inductVal recData recSz majorIdx
                          (fl1 ||| fl2) maj1 Q) hsub hra ?_
                      intro _ maj1 m9 hk
                      dsimp only [Blocks.get, recIndAfterK, recInferExt] at hk ⊢
                      clear hrh0 hlt hfl
                      cstep1 hsub hk rawMty
                      sym => fsteps_nogrp; ftactic =>
                        refine rec_wp_adopt_tc_res hsub hk ?_
                        intro _ okM rawMty errM m9 hk; cases okM
                        · rw [ite_eq_left rfl] at hk; sym => fsteps; ftactic =>
                            cdec hsub hk; cstep0 hsub hk; sym => fsteps
                        rw [ite_eq_right Bool.noConfusion] at hk
                        sym => fsteps_nogrp; fstep; fsteps_nogrp; ftactic =>
                          refine rec_wp_is_prop_ext hsub hk ?_
                          intro _ okP isP errP m9 hk; cases okP
                          · rw [ite_eq_left rfl] at hk; sym => fsteps; ftactic =>
                              cdec hsub hk; cdec hsub hk; cstep0 hsub hk; sym => fsteps
                          rw [ite_eq_right Bool.noConfusion] at hk
                          sym =>
                            fsteps_nogrp; ftactic =>
                              refine wp_join_group (fun (maj2, ()) m10 =>
                                cDec Γc rt rawMty (recIndAfterWhnf Γc rt tc recFn recInfo recVal
                                  inductVal recData recSz majorIdx (fl1 ||| fl2) maj2 Q) m10)
                                ?_ ?_; rotate_left
                            · ftactic =>
                                intro Jw2 hJw2; cases isP
                                · rw [ite_eq_left rfl] at hk; sym => fsteps_nogrp; ftactic =>
                                    refine rec_wp_whnf_major hsub hk ?_
                                    intro _ okW wm errW m11 hwm; cases okW
                                    · rw [ite_eq_left rfl] at hwm; sym => fsteps; ftactic =>
                                        cdec hsub hwm; cdec hsub hwm; cstep0 hsub hwm; sym => fsteps
                                    rw [ite_eq_right Bool.noConfusion] at hwm
                                    sym => fsteps; ftactic =>
                                      cdec hsub hwm; cdec hsub hwm; exact hJw2 (wm, ()) _ hwm
                                · rw [ite_eq_right Bool.noConfusion] at hk
                                  sym => fsteps; ftactic => exact hk
                            ftactic =>
                              rintro _ ⟨maj2, ⟨⟩⟩ m10 hw; cdec hsub hw
                              dsimp only [recIndAfterWhnf] at hw
                            fsteps_nogrp; ftactic =>
                              refine wp_join_group (fun (maj3, ()) m11 =>
                                recIndAfterNorm Γc rt tc recFn recInfo recVal recData recSz majorIdx
                                  maj3 Q m11) ?_ ?_; rotate_left
                            · ftactic =>
                                intro Jnm hJnm; cstep1 hsub hw mt; by_cases hmt : mt = 9#32
                                · rw [ite_eq_left hmt] at hw; subst hmt; sym => fsteps; ftactic =>
                                    cstep1 hsub hw lv; cstep1 hsub hw lt; by_cases hlt : lt = 0#32
                                    · rw [ite_eq_left hlt] at hw; subst hlt
                                      rcases hw with ⟨st, R1, hm1, pool, R2, hm2, hw⟩
                                      sym => fsteps; ftactic =>
                                        clear hm1 hm2; cstep1 hsub hw ncRaw
                                        sym => fsteps_nogrp; ftactic =>
                                          refine rec_wp_adopt_expr hsub hw ?_
                                          intro _ ok nc ec m11 hnc; cases ok
                                          · rw [ite_eq_left rfl] at hnc; sym => fsteps; ftactic =>
                                              cdec hsub hnc; cstep0 hsub hnc; sym => fsteps
                                          rw [ite_eq_right Bool.noConfusion] at hnc
                                          sym => fsteps; ftactic =>
                                            cdec hsub hnc; cdec hsub hnc; sym => fsteps; ftactic =>
                                              exact hnc
                                    · rw [ite_eq_right hlt] at hw; sym => fsteps; ftactic =>
                                        cstep1 hsub hw scRaw
                                        sym => fsteps_nogrp; ftactic =>
                                          refine rec_wp_adopt_expr hsub hw ?_
                                          intro _ ok sc ec m11 hsc; cases ok
                                          · rw [ite_eq_left rfl] at hsc; sym => fsteps; ftactic =>
                                              cdec hsub hsc; cstep0 hsub hsc; sym => fsteps
                                          rw [ite_eq_right Bool.noConfusion] at hsc
                                          sym => fsteps_nogrp; fstep; fsteps_nogrp; ftactic =>
                                            refine rec_wp_whnf_major hsub hsc ?_
                                            intro _ okW wsc errW m12 hws; cases okW
                                            · rw [ite_eq_left rfl] at hws; sym => fsteps; ftactic =>
                                                cdec hsub hws; cdec hsub hws; cstep0 hsub hws
                                                sym => fsteps
                                            rw [ite_eq_right Bool.noConfusion] at hws
                                            sym => fsteps; ftactic =>
                                              cdec hsub hws; cdec hsub hws; cdec hsub hws
                                              sym => fsteps; ftactic => exact hws
                                · rw [ite_eq_right hmt] at hw; sym => fsteps; ftactic =>
                                    cstepE hsub hw ok sm err; cases ok
                                    · rw [ite_eq_left rfl] at hw; sym => fsteps; ftactic =>
                                        cdec hsub hw; cstep0 hsub hw; sym => fsteps
                                    rw [ite_eq_right Bool.noConfusion] at hw
                                    sym => fsteps; ftactic =>
                                      cdec hsub hw; cdec hsub hw; exact hJnm (sm, ()) _ hw
                            ftactic =>
                              rintro _ ⟨maj3, ⟨⟩⟩ m11 hn
                              dsimp only [Blocks.get, recIndAfterNorm] at hn ⊢
                              cstep1 hsub hn rule; by_cases hrl : rule = 0#64
                            · ftactic =>
                                rw [ite_eq_left hrl] at hn; subst hrl; sym => fsteps; ftactic =>
                                  cdec hsub hn; cstep0 hsub hn; sym => fsteps
                            ftactic => rw [ite_eq_right hrl] at hn
                            fsteps_nogrp; ftactic =>
                              refine rec_wp_collect_args hsub hn ?_
                              intro _ mD mS mC mH m12 hma
                              dsimp only [Blocks.get, recIndAfterMajorArgs] at hma ⊢
                              by_cases hmh0 : mH = 0#64
                              · rw [ite_eq_left hmh0] at hma; subst hmh0; sym => fsteps; ftactic =>
                                  refine rec_wp_oom_fail hsub hma ?_
                                  intro _ ec m' hma; sym => fsteps; ftactic =>
                                    cstep0 hsub hma; cdec hsub hma; cstep0 hsub hma; sym => fsteps
                              rw [ite_eq_right hmh0] at hma; sym =>
                                fsteps; ftactic =>
                                  cstep1 hsub hma rfRaw; cstep1 hsub hma rNf
                                  cases hlt2 : mS.ult rNf; rotate_left
                                · ftactic =>
                                    rw [hlt2, ite_eq_left rfl] at hma; sym => fsteps; ftactic =>
                                      cstep0 hsub hma; cdec hsub hma; cstep0 hsub hma; sym => fsteps
                                ftactic => rw [hlt2, ite_eq_right Bool.noConfusion] at hma
                                fsteps; ftactic =>
                                  cstep1 hsub hma recUs; cstep1 hsub hma recLps
                                  cstep1 hsub hma usLen; cstep1 hsub hma lpsLen
                                  by_cases hlen : usLen ≠ lpsLen
                                · ftactic =>
                                    rw [ite_eq_left hlen] at hma; sym => fsteps; ftactic =>
                                      cstep0 hsub hma; cdec hsub hma; cstep0 hsub hma; sym => fsteps
                                ftactic =>
                                  rw [ite_eq_right hlen] at hma; cnot hlen
                                  rcases hma with ⟨st, R1, hm1, pool, R2, hm2, hma⟩
                                fsteps; ftactic =>
                                  clear hm1 hm2; cstep1 hsub hma rRhs; cstep1 hsub hma rhsRaw
                                fsteps_nogrp; ftactic =>
                                  refine rec_wp_adopt_expr hsub hma ?_
                                  intro _ ok rhs0 ec m13 hr; cases ok
                                  · rw [ite_eq_left rfl] at hr; sym => fsteps; ftactic =>
                                      cstep0 hsub hr; cdec hsub hr; cstep0 hsub hr; sym => fsteps
                                  rw [ite_eq_right Bool.noConfusion] at hr
                                  sym => fsteps; ftactic => exact rec_wp_ind_rhs hsub hr

theorem lk_tc_inductive_reduce_rec_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInductiveReduceRecSpec Γc xs m Q X →
      Func.wp Γ lk_tc_inductive_reduce_rec.body xs m Q X := by
  dsimp [lk_tc_inductive_reduce_rec]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_inductive_reduce_rec_body
  dsimp only [lkTcInductiveReduceRecSpec, cWrapExpOE] at h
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

/-! ## 6. Composable Step-Env & Combined Step-WP Certificates (`8` Rem & `14/14` All) -/

/-- The `8` newly certified functions completing `14/14` of `TypeChecker/Recursor.lean`. -/
@[expose] def lkTcRecursorRemFns : List Fn :=
  [ lean__tc_to_cnstr_when_K
  , lean__tc_expand_eta_struct
  , lean__tc_to_cnstr_when_structure
  , lean__tc_inductive_reduce_rec
  , lk_tc_to_cnstr_when_k
  , lk_tc_expand_eta_struct
  , lk_tc_to_cnstr_when_structure
  , lk_tc_inductive_reduce_rec ]

/-- One-step specification environment for the `8` remaining `Recursor.lean` functions. -/
@[expose] def lkTcRecursorRemStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_to_cnstr_when_K", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 32],
      [.bool, .bits 64, .bits 32] => leanTcToCnstrWhenKSpec Γc xs m Q X
  | "lean__tc_expand_eta_struct", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcExpandEtaStructSpec Γc xs m Q X
  | "lean__tc_to_cnstr_when_structure", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32],
      [.bool, .bits 64, .bits 32] => leanTcToCnstrWhenStructureSpec Γc xs m Q X
  | "lean__tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcInductiveReduceRecSpec Γc xs m Q X
  | "lk_tc_to_cnstr_when_k", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 32],
      [.bits 64] => lkTcToCnstrWhenKSpec Γc xs m Q X
  | "lk_tc_expand_eta_struct", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcExpandEtaStructSpec Γc xs m Q X
  | "lk_tc_to_cnstr_when_structure", [.bits 64, .bits 64, .bits 64, .bits 32, .bits 32],
      [.bits 64] => lkTcToCnstrWhenStructureSpec Γc xs m Q X
  | "lk_tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcInductiveReduceRecSpec Γc xs m Q X
  | _, _, _ => False

/-- One-step specification environment for ALL `14/14` functions of `lkTcRecursor_fns`
(`EngineWpCore`'s `6` + this module's `8`). -/
@[expose] def lkTcRecursorAllStepEnv (Γc : Env) : Env := fun f as bs xs m Q X =>
  match f, as, bs with
  | "lean__tc_quot_reduce_rec", [.bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcQuotReduceRecSpec Γc xs m Q X
  | "lean__tc_mk_nullary_cnstr", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bool, .bits 64, .bits 32] => leanTcMkNullaryCnstrSpec Γc xs m Q X
  | "lean__tc_to_cnstr_when_K", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 32],
      [.bool, .bits 64, .bits 32] => leanTcToCnstrWhenKSpec Γc xs m Q X
  | "lean__tc_expand_eta_struct", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bool, .bits 64, .bits 32] => leanTcExpandEtaStructSpec Γc xs m Q X
  | "lean__tc_to_cnstr_when_structure", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32],
      [.bool, .bits 64, .bits 32] => leanTcToCnstrWhenStructureSpec Γc xs m Q X
  | "lean__tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcInductiveReduceRecSpec Γc xs m Q X
  | "lean__tc_reduce_recursor", [.bits 64, .bits 64, .bits 64, .bool, .bool],
      [.bool, .bool, .bits 64, .bits 32] => leanTcReduceRecursorSpec Γc xs m Q X
  | "lk_tc_quot_reduce_rec", [.bits 64, .bits 64], [.bits 64] =>
      lkTcQuotReduceRecSpec Γc xs m Q X
  | "lk_tc_mk_nullary_cnstr", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcMkNullaryCnstrSpec Γc xs m Q X
  | "lk_tc_to_cnstr_when_k", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 32, .bits 32],
      [.bits 64] => lkTcToCnstrWhenKSpec Γc xs m Q X
  | "lk_tc_expand_eta_struct", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      lkTcExpandEtaStructSpec Γc xs m Q X
  | "lk_tc_to_cnstr_when_structure", [.bits 64, .bits 64, .bits 64, .bits 32, .bits 32],
      [.bits 64] => lkTcToCnstrWhenStructureSpec Γc xs m Q X
  | "lk_tc_inductive_reduce_rec", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcInductiveReduceRecSpec Γc xs m Q X
  | "lk_tc_reduce_recursor", [.bits 64, .bits 64, .bits 32, .bits 32], [.bits 64] =>
      lkTcReduceRecursorSpec Γc xs m Q X
  | _, _, _ => False

private theorem recStepCons {Γ S : Env} {f : Fn} {fs : List Fn}
    (hf : ∀ xs m Q X, S f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hfs : ∀ g ∈ fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ g ∈ f :: fs, ∀ xs m Q X, S g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X :=
  fun _ hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hf) (hfs _)

theorem lkTcRecursorRem_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcRecursorRemFns, ∀ xs m Q X,
      lkTcRecursorRemStepEnv Γc fn.name fn.as fn.rs xs m Q X →
        Func.wp Γ fn.body xs m Q X := by
  let c := @recStepCons Γ (lkTcRecursorRemStepEnv Γc)
  exact c (lean__tc_to_cnstr_when_K_wp Γ Γc hsub) <|
    c (lean__tc_expand_eta_struct_wp Γ Γc hsub) <|
    c (lean__tc_to_cnstr_when_structure_wp Γ Γc hsub) <|
    c (lean__tc_inductive_reduce_rec_wp Γ Γc hsub) <|
    c (lk_tc_to_cnstr_when_k_wp Γ Γc hsub) <|
    c (lk_tc_expand_eta_struct_wp Γ Γc hsub) <|
    c (lk_tc_to_cnstr_when_structure_wp Γ Γc hsub) <|
    c (lk_tc_inductive_reduce_rec_wp Γ Γc hsub) fun _ h => by cases h

theorem lkTcRecursorAll_step_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ fn ∈ lkTcRecursor_fns, ∀ xs m Q X,
      lkTcRecursorAllStepEnv Γc fn.name fn.as fn.rs xs m Q X →
        Func.wp Γ fn.body xs m Q X := by
  dsimp only [lkTcRecursor_fns, lkTcRecursorSrc_fns]
  let c := @recStepCons Γ (lkTcRecursorAllStepEnv Γc)
  exact c (lean__tc_quot_reduce_rec_wp Γ Γc hsub) <|
    c (lean__tc_mk_nullary_cnstr_wp Γ Γc hsub) <|
    c (lean__tc_to_cnstr_when_K_wp Γ Γc hsub) <|
    c (lean__tc_expand_eta_struct_wp Γ Γc hsub) <|
    c (lean__tc_to_cnstr_when_structure_wp Γ Γc hsub) <|
    c (lean__tc_inductive_reduce_rec_wp Γ Γc hsub) <|
    c (lean__tc_reduce_recursor_wp Γ Γc hsub) <|
    c (lk_tc_quot_reduce_rec_wp Γ Γc hsub) <|
    c (lk_tc_mk_nullary_cnstr_wp Γ Γc hsub) <|
    c (lk_tc_to_cnstr_when_k_wp Γ Γc hsub) <|
    c (lk_tc_expand_eta_struct_wp Γ Γc hsub) <|
    c (lk_tc_to_cnstr_when_structure_wp Γ Γc hsub) <|
    c (lk_tc_inductive_reduce_rec_wp Γ Γc hsub) <|
    c (lk_tc_reduce_recursor_wp Γ Γc hsub) fun _ h => by cases h

/-! ## 7. Concrete Finite-`Mem 64` Non-Vacuity Witnesses (Zero Abstract `Mem 64`) -/

@[expose] def nvRecTc : BitVec 64 := 0x1000#64
@[expose] def nvRecSt : BitVec 64 := 0x1080#64
@[expose] def nvRecArgs : BitVec 64 := 0x10a0#64
@[expose] def nvRecMajArgs : BitVec 64 := 0x10b8#64
@[expose] def nvRecRt : BitVec 64 := 0x3000#64
@[expose] def nvRecPool : BitVec 64 := 0x4000#64
@[expose] def nvRecEnv : BitVec 64 := 0x4800#64

@[expose] def nvRecE : BitVec 64 := 0x5000#64
@[expose] def nvRecFn : BitVec 64 := 0x5010#64
@[expose] def nvRecNm : BitVec 64 := 0x5020#64
@[expose] def nvRecInfo : BitVec 64 := 0x5030#64
@[expose] def nvRecVal : BitVec 64 := 0x5040#64
@[expose] def nvRecRules : BitVec 64 := 0x5050#64
@[expose] def nvRecIndNm : BitVec 64 := 0x5060#64
@[expose] def nvRecIndCi : BitVec 64 := 0x5070#64
@[expose] def nvRecIndVal : BitVec 64 := 0x5080#64
@[expose] def nvRecIndCval : BitVec 64 := 0x5088#64
@[expose] def nvRecCtors : BitVec 64 := 0x5090#64
@[expose] def nvRecCtorNm : BitVec 64 := 0x50a0#64
@[expose] def nvRecCtorCi : BitVec 64 := 0x50b0#64
@[expose] def nvRecCtorVal : BitVec 64 := 0x50c0#64
@[expose] def nvRecArg0 : BitVec 64 := 0x5100#64
@[expose] def nvRecMajor : BitVec 64 := 0x5110#64
@[expose] def nvRecExtra : BitVec 64 := 0x5120#64
@[expose] def nvRecMajTy : BitVec 64 := 0x5130#64
@[expose] def nvRecIndConst : BitVec 64 := 0x5140#64
@[expose] def nvRecLvls : BitVec 64 := 0x5150#64
@[expose] def nvRecNullC : BitVec 64 := 0x5160#64
@[expose] def nvRecEta0 : BitVec 64 := 0x5180#64
@[expose] def nvRecProj0 : BitVec 64 := 0x5190#64
@[expose] def nvRecEta1 : BitVec 64 := 0x51a0#64
@[expose] def nvRecProj1 : BitVec 64 := 0x51b0#64
@[expose] def nvRecEta2 : BitVec 64 := 0x51c0#64
@[expose] def nvRecRule : BitVec 64 := 0x51d0#64
@[expose] def nvRecRuleRhs : BitVec 64 := 0x51e0#64
@[expose] def nvRecInstRhs : BitVec 64 := 0x51f0#64
@[expose] def nvRecR1 : BitVec 64 := 0x5200#64
@[expose] def nvRecR2 : BitVec 64 := 0x5210#64
@[expose] def nvRecR3 : BitVec 64 := 0x5220#64
@[expose] def nvRecField0 : BitVec 64 := 0x5230#64
@[expose] def nvRecField1 : BitVec 64 := 0x5240#64

/-- Concrete 200-byte finite heap image at `nvRecTc = 0x1000` containing `LkTypeChecker`,
`LkTcState` (live `rt`, `pool`, non-null `env`), `rec_args[0..2]` (with `rec_args[1] = nvRecMajor`),
and `major_args[0..1]`. -/
@[expose] def nvRecMemBytes : List UInt8 :=
  Int.toBytes 8 nvRecSt.toInt ++ List.replicate 64 0 ++
  Int.toBytes 4 (0#32 : BitVec 32).toInt ++ List.replicate 52 0 ++
  Int.toBytes 8 nvRecRt.toInt ++ Int.toBytes 8 nvRecPool.toInt ++
  Int.toBytes 8 nvRecEnv.toInt ++ List.replicate 8 0 ++
  Int.toBytes 8 nvRecArg0.toInt ++ Int.toBytes 8 nvRecMajor.toInt ++
  Int.toBytes 8 nvRecExtra.toInt ++
  Int.toBytes 8 nvRecField0.toInt ++ Int.toBytes 8 nvRecField1.toInt

/-- Concrete finite memory value `(nvRecMemBytes).At nvRecTc`. -/
@[expose] def nvRecMem : Mem 64 := nvRecMemBytes.At nvRecTc

@[expose] def nvRecPad : Mem 64 → Prop :=
  bytes (nvRecTc + 8#64) (List.replicate 64 0) ⋆
  bytes (nvRecTc + 76#64) (List.replicate 52 0) ⋆
  bytes (nvRecSt + 24#64) (List.replicate 8 0)

@[expose] def nvRecInv (m : Mem 64) : Prop :=
  (cell64 nvRecTc nvRecSt ⋆ cell (t := i32) (nvRecTc + 72#64) 0#32 ⋆
   cell64 nvRecSt nvRecRt ⋆ cell64 (nvRecSt + 8#64) nvRecPool ⋆
   cell64 (nvRecSt + 16#64) nvRecEnv ⋆
   cell64 nvRecArgs nvRecArg0 ⋆ cell64 (nvRecArgs + 8#64) nvRecMajor ⋆
   cell64 (nvRecArgs + 16#64) nvRecExtra ⋆
   cell64 nvRecMajArgs nvRecField0 ⋆ cell64 (nvRecMajArgs + 8#64) nvRecField1 ⋆
   nvRecPad) m

/-- Extend environment `Γ` with the compiled implementation of `fn`. -/
@[expose] def recEnvWith (Γ : Env) (fn : Fn) : Env := fun f as bs xs m Q X =>
  (∃ (ha : as = fn.as) (hb : bs = fn.rs),
    f = fn.name ∧ Func.wp Γ fn.body (ha ▸ xs) m (hb ▸ Q) X) ∨ Γ f as bs xs m Q X

/-- Concrete external callee environment for non-vacuity execution of `Recursor.lean`. -/
@[expose] def nvRecBaseΓ : Env := fun f as bs xs m Q _ =>
  match f, as, bs with
  | "lk_inc", [.bits 64], [] => Q () m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_u64_vec_free", [.bits 64, .bits 64], [] => Q () m
  | "lk_expr_get_app_fn", [.bits 64], [.bits 64] =>
      Q (if xs.1 = nvRecE then nvRecFn else nvRecIndConst, ()) m
  | "lk_obj_tag", [.bits 64], [.bits 32] =>
      Q (if xs.1 = nvRecFn ∨ xs.1 = nvRecIndConst then 4#32
         else if xs.1 = nvRecEta0 then 5#32 else 1#32, ()) m
  | "lk_ctor_get", [.bits 64, .bits 32], [.bits 64] =>
      Q (if xs.1 = nvRecFn then (if xs.2.1 = 0#32 then nvRecNm else nvRecLvls)
         else if xs.1 = nvRecIndConst then (if xs.2.1 = 0#32 then nvRecIndNm else nvRecLvls)
         else nvRecIndCval, ()) m
  | "lk_cval_name", [.bits 64], [.bits 64] => Q (nvRecIndNm, ()) m
  | "lk_env_find_rt", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      let nm := xs.2.2.2.1
      Q (if nm = nvRecNm then nvRecInfo
         else if nm = nvRecIndNm then nvRecIndCi else nvRecCtorCi, ()) m
  | "lk_cinfo_is_rec", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_cinfo_is_induct", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_cinfo_is_ctor", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_cinfo_val", [.bits 64], [.bits 64] =>
      Q (if xs.1 = nvRecInfo then nvRecVal
         else if xs.1 = nvRecIndCi then nvRecIndVal else nvRecCtorVal, ()) m
  | "lk_cinfo_lparams", [.bits 64], [.bits 64] => Q (nvRecLvls, ()) m
  | "lk_rec_val_rules", [.bits 64], [.bits 64] => Q (nvRecRules, ()) m
  | "lk_rec_val_get_major_induct", [.bits 64], [.bits 64] => Q (nvRecIndNm, ()) m
  | "lk_rec_val_get_major_idx", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_rec_val_k", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_rec_val_nparams", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_rec_val_nmotives", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_rec_val_nminors", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_induct_val_has_large_elim", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_induct_val_has_eta", [.bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_induct_val_ctors", [.bits 64], [.bits 64] => Q (nvRecCtors, ()) m
  | "lk_list_head", [.bits 64], [.bits 64] => Q (nvRecCtorNm, ()) m
  | "lk_list_length", [.bits 64], [.bits 64] => Q (0#64, ()) m
  | "lk_ctor_val_nparams", [.bits 64], [.bits 64] => Q (1#64, ()) m
  | "lk_ctor_val_nfields", [.bits 64], [.bits 64] => Q (2#64, ()) m
  | "lk_nat_to_u64_sat", [.bits 64], [.bits 64] => Q (xs.1, ()) m
  | "lk_expr_get_app_num_args", [.bits 64], [.bits 64] =>
      Q (if xs.1 = nvRecE then 3#64 else if xs.1 = nvRecEta2 then 2#64 else 1#64, ()) m
  | "lk_tc_u64_vec_alloc", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.2.1 = 2#64 then nvRecMajArgs else nvRecArgs, ()) m
  | "lk_tc_u64_vec_fill_fwd", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (if xs.1 = nvRecE then nvRecFn
         else if xs.1 = nvRecEta2 then nvRecNullC else nvRecIndConst, ()) m
  | "lk_tc_infer", [.bits 64, .bits 64], [.bits 64] => Q (nvRecMajTy, ()) m
  | "lk_tc_whnf", [.bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.1 = nvRecEta0 then nvRecEta0 else nvRecMajTy, ()) m
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] => Q (1#32, ()) m
  | "lk_tc_is_prop", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_tc_is_constructor_app", [.bits 64, .bits 64], [.bits 32] => Q (0#32, ()) m
  | "lk_expr_mk_const", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvRecNullC, ()) m
  | "lk_box", [.bits 64], [.bits 64] => Q ((xs.1 <<< 1#64) ||| 1#64, ()) m
  | "lk_expr_mk_proj", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.2.1 = 1#64 then nvRecProj0 else nvRecProj1, ()) m
  | "lk_expr_mk_app", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (if xs.2.2.1 = nvRecProj0 then nvRecEta1 else nvRecEta2, ()) m
  | "lk_tc_mk_app_slice", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      let fn := xs.2.1
      Q (if fn = nvRecNullC then nvRecEta0
         else if fn = nvRecInstRhs then nvRecR1
         else if fn = nvRecR1 then nvRecR2 else nvRecR3, ()) m
  | "lk_tc_get_rec_rule_for", [.bits 64, .bits 64, .bits 64], [.bits 64] => Q (nvRecRule, ()) m
  | "lk_rec_rule_nfields", [.bits 64], [.bits 64] => Q (2#64, ()) m
  | "lk_rec_rule_rhs", [.bits 64], [.bits 64] => Q (nvRecRuleRhs, ()) m
  | "lk_expr_instantiate_lparams", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      Q (nvRecInstRhs, ()) m
  | _, _, _ => False

@[expose] def nvRecΓ1 : Env := recEnvWith nvRecBaseΓ lean__tc_expand_eta_struct
@[expose] def nvRecΓ2 : Env := recEnvWith nvRecΓ1 lean__tc_to_cnstr_when_structure
@[expose] def nvRecΓ3 : Env := recEnvWith nvRecΓ2 lean__tc_mk_nullary_cnstr
@[expose] def nvRecΓ4 : Env := recEnvWith nvRecΓ3 lean__tc_to_cnstr_when_K
@[expose] def nvRecΓ5 : Env := recEnvWith nvRecΓ4 lean__tc_inductive_reduce_rec

private theorem rec_eq_sep_append {a : BitVec 64} {b1 b2 : List UInt8}
    (hfit : b1.length + b2.length ≤ 2 ^ 64) {P Q : Mem 64 → Prop}
    (h1 : Eq (b1.At a) = P) (h2 : Eq (b2.At (a + BitVec.ofNat 64 b1.length)) = Q) :
    Eq ((b1 ++ b2).At a) = (P ⋆ Q) := by
  rw [eq_append_At a b1 b2 hfit, h1, h2]

/-- Constructive zero-hypothesis proof that `nvRecInv nvRecMem` holds on the concrete 200-byte
image `nvRecMemBytes.At nvRecTc`. -/
theorem nv_rec_mem_inv : nvRecInv nvRecMem := by
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun v => Int.toBytes_length 8 _
  have h4 : (Int.toBytes 4 (0#32 : BitVec 32).toInt).length = 4 := Int.toBytes_length 4 _
  have hc64 : ∀ a v, Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := fun _ _ => rfl
  have hc32 : Eq ((Int.toBytes 4 (0#32 : BitVec 32).toInt).At (nvRecTc + 72#64)) =
      cell (t := i32) (nvRecTc + 72#64) 0#32 := by unfold cell; rfl
  have hb : ∀ a bs, Eq (bs.At a) = bytes a bs := fun _ _ => rfl
  have h0 : Eq (nvRecMemBytes.At nvRecTc) =
      (cell64 nvRecTc nvRecSt ⋆ (bytes (nvRecTc + 8#64) (List.replicate 64 0) ⋆
       (cell (t := i32) (nvRecTc + 72#64) 0#32 ⋆ (bytes (nvRecTc + 76#64) (List.replicate 52 0) ⋆
       (cell64 nvRecSt nvRecRt ⋆ (cell64 (nvRecSt + 8#64) nvRecPool ⋆
       (cell64 (nvRecSt + 16#64) nvRecEnv ⋆ (bytes (nvRecSt + 24#64) (List.replicate 8 0) ⋆
       (cell64 nvRecArgs nvRecArg0 ⋆ (cell64 (nvRecArgs + 8#64) nvRecMajor ⋆
       (cell64 (nvRecArgs + 16#64) nvRecExtra ⋆ (cell64 nvRecMajArgs nvRecField0 ⋆
        cell64 (nvRecMajArgs + 8#64) nvRecField1)))))))))))) := by
    unfold nvRecMemBytes; simp only [List.append_assoc]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine rec_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvRecTc + 8#64 + 64#64 = nvRecTc + 72#64 by decide]
    refine rec_eq_sep_append (by simp [h8]) hc32 ?_
    simp only [h4, show nvRecTc + 72#64 + 4#64 = nvRecTc + 76#64 by decide]
    refine rec_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvRecTc + 76#64 + 52#64 = nvRecSt by decide]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvRecSt + 8#64 + 8#64 = nvRecSt + 16#64 by decide]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvRecSt + 16#64 + 8#64 = nvRecSt + 24#64 by decide]
    refine rec_eq_sep_append (by simp [h8]) (hb _ _) ?_
    simp only [List.length_replicate, show nvRecSt + 24#64 + 8#64 = nvRecArgs by decide]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvRecArgs + 8#64 + 8#64 = nvRecArgs + 16#64 by decide]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_
    simp only [h8, show nvRecArgs + 16#64 + 8#64 = nvRecMajArgs by decide]
    refine rec_eq_sep_append (by simp [h8]) (hc64 _ _) ?_; simp only [h8]; exact hc64 _ _
  have hm := mem_at_cast h0; unfold nvRecInv nvRecPad nvRecMem; fperm hm

private theorem recEnvSub_refl (Γ : Env) : EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h
private theorem recEnvSub_with (Γ : Env) (fn : Fn) : EnvSub Γ (recEnvWith Γ fn) :=
  fun _ _ _ _ _ _ _ h => Or.inr h
private theorem recEnvSub_trans {Γ1 Γ2 Γ3 : Env} (h1 : EnvSub Γ1 Γ2) (h2 : EnvSub Γ2 Γ3) :
    EnvSub Γ1 Γ3 := fun f as bs xs m Q X h => h2 f as bs xs m Q X (h1 f as bs xs m Q X h)

private theorem nvRec_rdTcSt {k : BitVec 64 → Mem 64 → Prop} (hk : k nvRecSt nvRecMem) :
    mRd64 nvRecTc k nvRecMem :=
  ⟨nvRecSt, _, by have hm := nv_rec_mem_inv; unfold nvRecInv at hm; fperm hm, hk⟩

private theorem nvRec_rdStRt {k : BitVec 64 → Mem 64 → Prop} (hk : k nvRecRt nvRecMem) :
    mRd64 nvRecSt k nvRecMem :=
  ⟨nvRecRt, _, by have hm := nv_rec_mem_inv; unfold nvRecInv at hm; fperm hm, hk⟩

private theorem nvRec_rdStPool {k : BitVec 64 → Mem 64 → Prop} (hk : k nvRecPool nvRecMem) :
    mRd64 (nvRecSt + 8#64) k nvRecMem :=
  ⟨nvRecPool, _, by have hm := nv_rec_mem_inv; unfold nvRecInv at hm; fperm hm, hk⟩

private theorem nvRec_rdStEnv {k : BitVec 64 → Mem 64 → Prop} (hk : k nvRecEnv nvRecMem) :
    mRd64 (nvRecSt + 16#64) k nvRecMem :=
  ⟨nvRecEnv, _, by have hm := nv_rec_mem_inv; unfold nvRecInv at hm; fperm hm, hk⟩

private theorem nvRec_rdErr {k : BitVec 32 → Mem 64 → Prop} (hk : k 0#32 nvRecMem) :
    mRd32 (nvRecTc + 72#64) k nvRecMem :=
  ⟨0#32, _, by have hm := nv_rec_mem_inv; unfold nvRecInv at hm; fperm hm, hk⟩

private theorem nvRec_rdMaj {k : BitVec 64 → Mem 64 → Prop} (hk : k nvRecMajor nvRecMem) :
    mRd64 (nvRecArgs + 1#64 * 8#64) k nvRecMem :=
  ⟨nvRecMajor, _, by
    have hm := nv_rec_mem_inv; unfold nvRecInv at hm
    have ha : nvRecArgs + 1#64 * 8#64 = nvRecArgs + 8#64 := by decide
    rw [ha]; fperm hm, hk⟩

private theorem nvRec_step1 {Γ : Env} (hsub : EnvSub nvRecBaseΓ Γ)
    {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as} {k : Val b → Mem 64 → Prop} (v : Val b)
    (h : nvRecBaseΓ f as [b] xs nvRecMem (fun r m' => r = (v, ()) ∧ m' = nvRecMem)
      (fun _ _ _ _ => False))
    (hk : k v nvRecMem) :
    cCall1 Γ f as b xs k nvRecMem :=
  ⟨_, hsub f as [b] xs nvRecMem _ _ h, fun _ _ ⟨hr, hm⟩ => hr ▸ hm ▸ hk⟩

private theorem nvRec_step0 {Γ : Env} (hsub : EnvSub nvRecBaseΓ Γ)
    {f : Sym} {as : List Ty} {xs : Tup Val as} {k : Mem 64 → Prop}
    (h : nvRecBaseΓ f as [] xs nvRecMem (fun _ m' => m' = nvRecMem) (fun _ _ _ _ => False))
    (hk : k nvRecMem) :
    cCall0 Γ f as xs k nvRecMem :=
  ⟨_, hsub f as [] xs nvRecMem _ _ h, fun _ _ hm => hm ▸ hk⟩

private theorem nvRec_stepDec {Γ : Env} (hsub : EnvSub nvRecBaseΓ Γ)
    {rt o : BitVec 64} {k : Mem 64 → Prop} (hk : k nvRecMem) :
    cDec Γ rt o k nvRecMem :=
  ⟨_, hsub "lk_dec" t2 [i32] (rt, o, ()) nvRecMem (fun _ m' => m' = nvRecMem) _ rfl,
    fun _ _ hm => hm ▸ hk⟩

private theorem nvRec_stepTag {Γ : Env} (hsub : EnvSub nvRecBaseΓ Γ)
    (e : BitVec 64) (v : BitVec 32) {k : BitVec 32 → Mem 64 → Prop}
    (h : nvRecBaseΓ "lk_obj_tag" t1 [i32] (e, ()) nvRecMem
      (fun r m' => r = (v, ()) ∧ m' = nvRecMem) (fun _ _ _ _ => False))
    (hk : k v nvRecMem) :
    cTag Γ e k nvRecMem :=
  nvRec_step1 (b := i32) hsub v h hk

private theorem nvRec_stepGet {Γ : Env} (hsub : EnvSub nvRecBaseΓ Γ)
    (e : BitVec 64) (i : BitVec 32) (v : BitVec 64) {k : BitVec 64 → Mem 64 → Prop}
    (h : nvRecBaseΓ "lk_ctor_get" [i64, i32] t1 (e, i, ()) nvRecMem
      (fun r m' => r = (v, ()) ∧ m' = nvRecMem) (fun _ _ _ _ => False))
    (hk : k v nvRecMem) :
    cGet Γ e i k nvRecMem :=
  nvRec_step1 (b := i64) hsub v h hk

private theorem nvRec_expand_spec {Γ : Env} (hsub : EnvSub nvRecBaseΓ Γ) (e : BitVec 64) :
    leanTcExpandEtaStructSpec Γ (nvRecRt, nvRecTc, nvRecIndVal, nvRecMajTy, e, ()) nvRecMem
      (fun r m' => r = (true, nvRecEta2, 0#32, ()) ∧ m' = nvRecMem) (fun _ _ _ _ => False) := by
  dsimp only [leanTcExpandEtaStructSpec, collectAppArgsSpec]
  refine nvRec_step1 hsub 1#64 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecArgs ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecIndConst ⟨by decide, rfl⟩ ?_
  dsimp only [recEtaAfterCollect]; rw [ite_eq_right (by decide)]
  refine nvRec_stepTag hsub nvRecIndConst 4#32 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecCtors ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecCtorNm ⟨rfl, rfl⟩ ?_; dsimp only [recTcFindCinfo]
  refine nvRec_rdTcSt (nvRec_rdStEnv ?_); rw [ite_eq_left (by decide)]
  refine nvRec_rdStRt (nvRec_rdStPool (nvRec_step1 hsub nvRecCtorCi ⟨by decide, rfl⟩ ?_))
  dsimp only [recEtaAfterCtorCi]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub 1#32 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecCtorVal ⟨by decide, rfl⟩ ?_
  refine nvRec_step1 hsub 1#64 ⟨rfl, rfl⟩ (nvRec_step1 hsub 1#64 ⟨rfl, rfl⟩ ?_)
  refine nvRec_step1 hsub 2#64 ⟨rfl, rfl⟩ (nvRec_step1 hsub 2#64 ⟨rfl, rfl⟩ ?_)
  refine nvRec_stepGet hsub nvRecIndConst 0#32 nvRecIndNm ⟨by decide, rfl⟩ ?_
  refine nvRec_stepGet hsub nvRecIndConst 1#32 nvRecLvls ⟨by decide, rfl⟩ ?_
  refine nvRec_step0 hsub rfl (nvRec_step0 hsub rfl (nvRec_step1 hsub nvRecNullC ⟨rfl, rfl⟩ ?_))
  dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecEta0 ⟨by decide, rfl⟩ ?_
  dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  change recExpandEtaLoop Γ nvRecRt nvRecTc nvRecIndNm e nvRecArgs _ 2 0#64 nvRecEta0 nvRecMem
  dsimp only [recExpandEtaLoop]
  refine nvRec_step0 hsub rfl (nvRec_step1 hsub 1#64 ⟨by decide, rfl⟩ (nvRec_step0 hsub rfl ?_))
  refine nvRec_step1 hsub nvRecProj0 ⟨by dsimp only; rw [ite_eq_left rfl], rfl⟩ ?_
  dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecEta1 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepDec hsub (nvRec_stepDec hsub ?_)
  refine nvRec_step0 hsub rfl (nvRec_step1 hsub 3#64 ⟨by decide, rfl⟩ (nvRec_step0 hsub rfl ?_))
  refine nvRec_step1 hsub nvRecProj1 ⟨by dsimp only; rw [ite_eq_right (by decide)], rfl⟩ ?_
  dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hsub nvRecEta2 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepDec hsub (nvRec_stepDec hsub ?_)
  exact nvRec_stepDec hsub (nvRec_step0 hsub rfl ⟨rfl, rfl⟩)

/-- **Concrete Non-Vacuity Witness 1 (`nv_tc_expand_eta_struct_2fields`):** executes BOTH
`lk_tc_expand_eta_struct.body` AND `lean__tc_expand_eta_struct.body` on concrete 200-byte finite
memory `nvRecMem` (`nvRecMemBytes.At nvRecTc`, zero abstract `Mem 64`), traversing `2` full
iterations of `while (i < nfields)` (`nfields = 2#64`) to return `nvRecEta2`! -/
theorem nv_tc_expand_eta_struct_2fields (X : XPost) :
    Func.wp nvRecΓ1 lk_tc_expand_eta_struct.body
      (nvRecTc, nvRecIndVal, nvRecMajTy, nvRecEta0, ()) nvRecMem
      (fun (r, ()) m' => r = nvRecEta2 ∧ m' = nvRecMem) X := by
  refine lk_tc_expand_eta_struct_wp nvRecΓ1 nvRecΓ1 (recEnvSub_refl _) _ nvRecMem _ X ?_
  refine nvRec_rdTcSt (nvRec_rdStRt ?_)
  refine ⟨fun r m' => r = (true, nvRecEta2, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_expand_eta_struct_wp nvRecBaseΓ nvRecBaseΓ (recEnvSub_refl _)
      _ nvRecMem _ _ (nvRec_expand_spec (recEnvSub_refl _) nvRecEta0)⟩, ?_⟩
  rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
  exact nvRec_stepDec (recEnvSub_with _ _) ⟨rfl, rfl⟩

private theorem nvRec_toStruct_spec (e : BitVec 64) :
    leanTcToCnstrWhenStructureSpec nvRecΓ1 (nvRecRt, nvRecTc, nvRecIndVal, e, 0#32, ()) nvRecMem
      (fun r m' => r = (true, nvRecEta2, 0#32, ()) ∧ m' = nvRecMem) (fun _ _ _ _ => False) := by
  have hb1 : EnvSub nvRecBaseΓ nvRecΓ1 := recEnvSub_with _ _
  dsimp only [leanTcToCnstrWhenStructureSpec, recInferExt, mAdoptTcRes, recWhnfMajor,
    recStructAfterEType, recIsInductConst, recNameEq]
  refine nvRec_step1 hb1 1#32 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb1 0#32 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb1 nvRecMajTy ⟨rfl, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recWhnfMajor]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb1 nvRecMajTy ⟨by decide, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recStructAfterEType]
  refine nvRec_step1 hb1 nvRecIndConst ⟨by decide, rfl⟩ ?_
  dsimp only [recIsInductConst, recNameEq]
  refine nvRec_stepTag hb1 nvRecIndConst 4#32 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepGet hb1 nvRecIndConst 0#32 nvRecIndNm ⟨by decide, rfl⟩ ?_
  refine nvRec_rdTcSt (nvRec_rdStPool
    (nvRec_stepGet hb1 nvRecIndVal 0#32 nvRecIndCval ⟨by decide, rfl⟩ ?_))
  refine nvRec_step1 hb1 nvRecIndNm ⟨rfl, rfl⟩ ?_
  dsimp only [recNameEq]; rw [ite_eq_left rfl, ite_eq_right (by decide)]
  refine ⟨fun r m' => r = (true, nvRecEta2, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_expand_eta_struct_wp nvRecBaseΓ nvRecBaseΓ (recEnvSub_refl _)
      _ nvRecMem _ _ (nvRec_expand_spec (recEnvSub_refl _) e)⟩, ?_⟩
  rintro r m' ⟨rfl, rfl⟩; exact nvRec_stepDec hb1 (nvRec_stepDec hb1 ⟨rfl, rfl⟩)

/-- **Concrete Non-Vacuity Witness 2 (`nv_tc_to_cnstr_when_structure_eta`):** executes `3` compiled
bodies end-to-end (`lk_tc_to_cnstr_when_structure` → `lean__tc_to_cnstr_when_structure` →
`lean__tc_expand_eta_struct` with 2-field loop) on concrete `nvRecMem` returning `nvRecEta2`! -/
theorem nv_tc_to_cnstr_when_structure_eta (X : XPost) :
    Func.wp nvRecΓ2 lk_tc_to_cnstr_when_structure.body
      (nvRecTc, nvRecIndVal, nvRecEta0, 0#32, 0#32, ()) nvRecMem
      (fun (r, ()) m' => r = nvRecEta2 ∧ m' = nvRecMem) X := by
  have hb2 : EnvSub nvRecBaseΓ nvRecΓ2 := recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_with _ _)
  refine lk_tc_to_cnstr_when_structure_wp nvRecΓ2 nvRecΓ2 (recEnvSub_refl _) _ nvRecMem _ X ?_
  refine nvRec_rdTcSt (nvRec_rdStRt ?_)
  refine ⟨fun r m' => r = (true, nvRecEta2, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_to_cnstr_when_structure_wp nvRecΓ1 nvRecΓ1 (recEnvSub_refl _)
      _ nvRecMem _ _ (nvRec_toStruct_spec nvRecEta0)⟩, ?_⟩
  rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
  exact nvRec_stepDec hb2 ⟨rfl, rfl⟩

private theorem nvRec_mkNull_spec :
    leanTcMkNullaryCnstrSpec nvRecΓ2 (nvRecRt, nvRecTc, nvRecIndVal, nvRecMajTy, 1#64, ()) nvRecMem
      (fun r m' => r = (true, true, nvRecEta0, 0#32, ()) ∧ m' = nvRecMem)
      (fun _ _ _ _ => False) := by
  have hb2 : EnvSub nvRecBaseΓ nvRecΓ2 := recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_with _ _)
  dsimp only [leanTcMkNullaryCnstrSpec, collectAppArgsSpec]
  refine nvRec_step1 hb2 1#64 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb2 nvRecArgs ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb2 nvRecIndConst ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepTag hb2 nvRecIndConst 4#32 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb2 nvRecCtors ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb2 nvRecCtorNm ⟨rfl, rfl⟩ ?_
  refine nvRec_stepGet hb2 nvRecIndConst 1#32 nvRecLvls ⟨by decide, rfl⟩ ?_
  refine nvRec_step0 hb2 rfl (nvRec_step0 hb2 rfl (nvRec_step1 hb2 nvRecNullC ⟨rfl, rfl⟩ ?_))
  dsimp only [mAdoptExpr]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb2 nvRecEta0 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  exact nvRec_stepDec hb2 (nvRec_step0 hb2 rfl ⟨rfl, rfl⟩)

private theorem nvRec_toK_spec (e : BitVec 64) :
    leanTcToCnstrWhenKSpec nvRecΓ3 (nvRecRt, nvRecTc, nvRecIndVal, 1#64, e, 0#32, ()) nvRecMem
      (fun r m' => r = (true, nvRecEta0, 0#32, ()) ∧ m' = nvRecMem) (fun _ _ _ _ => False) := by
  have hb3 : EnvSub nvRecBaseΓ nvRecΓ3 :=
    recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_with _ _))
  dsimp only [leanTcToCnstrWhenKSpec, recInferExt, mAdoptTcRes, recWhnfMajor,
    recKAfterAppType, recKAfterIndConst, recIsInductConst, recNameEq, recIsDefEqExt]
  refine nvRec_step1 hb3 nvRecMajTy ⟨rfl, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recWhnfMajor]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb3 nvRecMajTy ⟨by decide, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recKAfterAppType]
  refine nvRec_step1 hb3 nvRecIndConst ⟨by decide, rfl⟩ ?_
  dsimp only [recIsInductConst, recNameEq, recKAfterIndConst, recIsDefEqExt]
  refine nvRec_stepTag hb3 nvRecIndConst 4#32 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepGet hb3 nvRecIndConst 0#32 nvRecIndNm ⟨by decide, rfl⟩ ?_
  refine nvRec_rdTcSt (nvRec_rdStPool
    (nvRec_stepGet hb3 nvRecIndVal 0#32 nvRecIndCval ⟨by decide, rfl⟩ ?_))
  refine nvRec_step1 hb3 nvRecIndNm ⟨rfl, rfl⟩ ?_
  dsimp only [recNameEq]; rw [ite_eq_left rfl, ite_eq_right (by decide)]
  refine ⟨fun r m' => r = (true, true, nvRecEta0, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_mk_nullary_cnstr_wp nvRecΓ2 nvRecΓ2 (recEnvSub_refl _)
      _ nvRecMem _ _ nvRec_mkNull_spec⟩, ?_⟩
  rintro ⟨ok, hv, nc, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recInferExt, mAdoptTcRes]
  refine nvRec_step1 hb3 nvRecMajTy ⟨rfl, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recIsDefEqExt]
  refine nvRec_step1 hb3 1#32 ⟨rfl, rfl⟩ ?_
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact nvRec_stepDec hb3 (nvRec_stepDec hb3 (nvRec_stepDec hb3 ⟨rfl, rfl⟩))

/-- **Concrete Non-Vacuity Witness 3 (`nv_tc_to_cnstr_when_k_reduced`):** executes `3` compiled
bodies end-to-end (`lk_tc_to_cnstr_when_k` → `lean__tc_to_cnstr_when_K` →
`lean__tc_mk_nullary_cnstr`) on concrete `nvRecMem` returning `nvRecEta0`! -/
theorem nv_tc_to_cnstr_when_k_reduced (X : XPost) :
    Func.wp nvRecΓ4 lk_tc_to_cnstr_when_k.body
      (nvRecTc, nvRecIndVal, 1#64, nvRecMajor, 0#32, 0#32, ()) nvRecMem
      (fun (r, ()) m' => r = nvRecEta0 ∧ m' = nvRecMem) X := by
  have hb4 : EnvSub nvRecBaseΓ nvRecΓ4 :=
    recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_trans (recEnvSub_with _ _)
      (recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_with _ _)))
  refine lk_tc_to_cnstr_when_k_wp nvRecΓ4 nvRecΓ4 (recEnvSub_refl _) _ nvRecMem _ X ?_
  refine nvRec_rdTcSt (nvRec_rdStRt ?_)
  refine ⟨fun r m' => r = (true, nvRecEta0, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_to_cnstr_when_K_wp nvRecΓ3 nvRecΓ3 (recEnvSub_refl _)
      _ nvRecMem _ _ (nvRec_toK_spec nvRecMajor)⟩, ?_⟩
  rintro ⟨ok, v, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
  exact nvRec_stepDec hb4 ⟨rfl, rfl⟩

private theorem nvRec_indRec_spec :
    leanTcInductiveReduceRecSpec nvRecΓ4 (nvRecRt, nvRecTc, nvRecE, false, false, ()) nvRecMem
      (fun r m' => r = (true, true, nvRecR3, 0#32, ()) ∧ m' = nvRecMem)
      (fun _ _ _ _ => False) := by
  have h14 : EnvSub nvRecΓ1 nvRecΓ4 :=
    recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_with _ _))
  have h24 : EnvSub nvRecΓ2 nvRecΓ4 := recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_with _ _)
  have hb4 : EnvSub nvRecBaseΓ nvRecΓ4 := recEnvSub_trans (recEnvSub_with _ _) h14
  dsimp only [leanTcInductiveReduceRecSpec, recTcFindCinfo, recIndAfterRecInfo, recIndAfterIndCi,
    collectAppArgsSpec]
  refine nvRec_step1 hb4 nvRecFn ⟨by decide, rfl⟩ ?_
  refine nvRec_stepTag hb4 nvRecFn 4#32 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepGet hb4 nvRecFn 0#32 nvRecNm ⟨by decide, rfl⟩ ?_
  refine nvRec_rdTcSt (nvRec_rdStEnv ?_); rw [ite_eq_left (by decide)]
  refine nvRec_rdStRt (nvRec_rdStPool (nvRec_step1 hb4 nvRecInfo ⟨by decide, rfl⟩ ?_))
  dsimp only [recIndAfterRecInfo]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 1#32 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecVal ⟨by decide, rfl⟩ ?_
  refine nvRec_step1 hb4 nvRecRules ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecIndNm ⟨rfl, rfl⟩ ?_; dsimp only [recTcFindCinfo]
  refine nvRec_rdTcSt (nvRec_rdStEnv ?_); rw [ite_eq_left (by decide)]
  refine nvRec_rdStRt (nvRec_rdStPool (nvRec_step1 hb4 nvRecIndCi ⟨by decide, rfl⟩ ?_))
  dsimp only [recIndAfterIndCi]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 1#32 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecIndVal ⟨by decide, rfl⟩ ?_
  refine nvRec_step1 hb4 1#32 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  dsimp only [collectAppArgsSpec]
  refine nvRec_step1 hb4 3#64 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecArgs ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecFn ⟨by decide, rfl⟩ ?_
  dsimp only [recIndAfterRecArgs]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  dsimp only [recIndAfterFlags]
  refine nvRec_rdMaj (nvRec_step0 hb4 rfl (nvRec_step1 hb4 1#32 ⟨rfl, rfl⟩ ?_))
  rw [ite_eq_left (by decide)]
  refine nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ (nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ ?_)
  refine ⟨fun r m' => r = (true, nvRecEta0, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_to_cnstr_when_K_wp nvRecΓ3 nvRecΓ3 (recEnvSub_refl _)
      _ nvRecMem _ _ (nvRec_toK_spec nvRecMajor)⟩, ?_⟩
  rintro ⟨ok, mkV, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
  refine nvRec_stepDec hb4 (nvRec_stepDec hb4 ?_)
  dsimp only [recIndAfterK, recInferExt, mAdoptTcRes, recIsPropExt, recWhnfMajor]
  refine nvRec_step1 hb4 nvRecMajTy ⟨rfl, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  dsimp only [recIsPropExt]
  refine nvRec_step1 hb4 0#32 ⟨rfl, rfl⟩ ?_
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecEta0 ⟨by decide, rfl⟩ (nvRec_rdErr ?_)
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  refine nvRec_stepDec hb4 (nvRec_stepDec hb4 (nvRec_stepDec hb4 ?_))
  dsimp only [recIndAfterWhnf]
  refine nvRec_stepTag hb4 nvRecEta0 5#32 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine ⟨fun r m' => r = (true, nvRecEta2, 0#32, ()) ∧ m' = nvRecMem,
    h24 _ _ _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl,
      lean__tc_to_cnstr_when_structure_wp nvRecΓ1 nvRecΓ1 (recEnvSub_refl _)
        _ nvRecMem _ _ (nvRec_toStruct_spec nvRecEta0)⟩), ?_⟩
  rintro ⟨ok, sm, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only; rw [ite_eq_right (by decide)]
  refine nvRec_stepDec hb4 (nvRec_stepDec hb4 ?_)
  dsimp only [recIndAfterNorm, collectAppArgsSpec]
  refine nvRec_step1 hb4 nvRecRule ⟨rfl, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 2#64 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecMajArgs ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 nvRecNullC ⟨by decide, rfl⟩ ?_
  dsimp only [recIndAfterMajorArgs]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 2#64 ⟨rfl, rfl⟩ (nvRec_step1 hb4 2#64 ⟨rfl, rfl⟩ ?_)
  rw [ite_eq_right (by decide)]
  refine nvRec_stepGet hb4 nvRecFn 1#32 nvRecLvls ⟨by decide, rfl⟩ ?_
  refine nvRec_step1 hb4 nvRecLvls ⟨rfl, rfl⟩ ?_
  refine nvRec_step1 hb4 0#64 ⟨rfl, rfl⟩ (nvRec_step1 hb4 0#64 ⟨rfl, rfl⟩ ?_)
  rw [ite_eq_right (by decide)]
  refine nvRec_rdTcSt (nvRec_rdStPool (nvRec_step1 hb4 nvRecRuleRhs ⟨rfl, rfl⟩ ?_))
  refine nvRec_step1 hb4 nvRecInstRhs ⟨rfl, rfl⟩ ?_
  dsimp only [mAdoptExpr, recIndAfterRhs]; rw [ite_eq_right (by decide)]
  refine nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ (nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ ?_)
  refine nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ (nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ ?_)
  refine nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ (nvRec_step1 hb4 1#64 ⟨rfl, rfl⟩ ?_)
  refine nvRec_step1 hb4 nvRecR1 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  refine nvRec_stepDec hb4 (nvRec_step1 hb4 nvRecR2 ⟨by decide, rfl⟩ ?_)
  rw [ite_eq_right (by decide)]
  refine nvRec_stepDec hb4 ?_; rw [ite_eq_left (by decide)]
  refine nvRec_step1 hb4 nvRecR3 ⟨by decide, rfl⟩ ?_; rw [ite_eq_right (by decide)]
  exact nvRec_stepDec hb4 (nvRec_step0 hb4 rfl (nvRec_stepDec hb4 (nvRec_step0 hb4 rfl ⟨rfl, rfl⟩)))

/-- **Concrete Non-Vacuity Witness 4 (`nv_tc_inductive_reduce_rec_full`):** executes ALL `6`
compiled bodies end-to-end (`lk_tc_inductive_reduce_rec` → `lean__tc_inductive_reduce_rec` →
`lean__tc_to_cnstr_when_K` → `lean__tc_mk_nullary_cnstr` + `lean__tc_to_cnstr_when_structure` →
`lean__tc_expand_eta_struct` with 2-field loop + all 3 `mk_app_slice` applications including
trailing over-applied args) on concrete 200-byte finite `nvRecMem` returning `nvRecR3`! -/
theorem nv_tc_inductive_reduce_rec_full (X : XPost) :
    Func.wp nvRecΓ5 lk_tc_inductive_reduce_rec.body (nvRecTc, nvRecE, 0#32, 0#32, ()) nvRecMem
      (fun (r, ()) m' => r = nvRecR3 ∧ m' = nvRecMem) X := by
  have hb5 : EnvSub nvRecBaseΓ nvRecΓ5 :=
    recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_trans (recEnvSub_with _ _)
      (recEnvSub_trans (recEnvSub_with _ _) (recEnvSub_trans (recEnvSub_with _ _)
        (recEnvSub_with _ _))))
  refine lk_tc_inductive_reduce_rec_wp nvRecΓ5 nvRecΓ5 (recEnvSub_refl _) _ nvRecMem _ X ?_
  refine nvRec_rdTcSt (nvRec_rdStRt ?_)
  refine ⟨fun r m' => r = (true, true, nvRecR3, 0#32, ()) ∧ m' = nvRecMem,
    Or.inl ⟨rfl, rfl, rfl, lean__tc_inductive_reduce_rec_wp nvRecΓ4 nvRecΓ4 (recEnvSub_refl _)
      _ nvRecMem _ _ nvRec_indRec_spec⟩, ?_⟩
  rintro ⟨ok, hv, v, err, ⟨⟩⟩ m' ⟨heq, rfl⟩; cases heq; dsimp only
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact nvRec_stepDec hb5 ⟨rfl, rfl⟩

end

/-! ## 8. `<= std3` Axiom Audit Bundle -/

private theorem lkTcRecursorWp_std3_bundle : True := by
  let _ := @lean__tc_to_cnstr_when_K_wp
  let _ := @lk_tc_to_cnstr_when_k_wp
  let _ := @lean__tc_expand_eta_struct_wp
  let _ := @lk_tc_expand_eta_struct_wp
  let _ := @lean__tc_to_cnstr_when_structure_wp
  let _ := @lk_tc_to_cnstr_when_structure_wp
  let _ := @lean__tc_inductive_reduce_rec_wp
  let _ := @lk_tc_inductive_reduce_rec_wp
  let _ := @lkTcRecursorRem_step_wp
  let _ := @lkTcRecursorAll_step_wp
  let _ := @nv_rec_mem_inv
  let _ := @nv_tc_expand_eta_struct_2fields
  let _ := @nv_tc_to_cnstr_when_structure_eta
  let _ := @nv_tc_to_cnstr_when_k_reduced
  let _ := @nv_tc_inductive_reduce_rec_full
  trivial

#assert_std3 lkTcRecursorWp_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
