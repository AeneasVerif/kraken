/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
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
# Core `c0++1` TypeChecker FrameCalc WP Proofs (`54` Core Cyclic Entrypoints)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
FrameCalc `Func.wp Γ` verification for `54` core cyclic `TypeChecker` entrypoints (`27` `c0++1`
`namespace lean` implementations + `27` pinned `extern "C"` C-ABI wrappers) across `Whnf` (`20`),
`Infer` (`12`), `Recursor` (`6`), and `DefEq` (`16`). The cyclic `54`-function
`LinkRec.ModuleRecOk` certificate, direct semantic CIC bridge (`TcCheckRule`/`TrExpr`/
`VEnv.IsDefEq`/`VEnv.HasType`), `LkTcCoreWpCert`, and concrete non-vacuity witnesses live in
`TypeChecker/EngineWpCore2.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Recursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open scoped LeanQbe.T.FC

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.EngineWpCore leaked arch imports: {arch.toList}"

public section

/-! ## 1. Compositional Exit-Free CPS, Memory, & `c0++1` `expected` Combinators -/

/-- Environment refinement (`Γ₁ ≤ Γ₂`): every call valid in `Γ₁` is valid in `Γ₂`. -/
@[expose] def EnvSub (Γ₁ Γ₂ : Env) : Prop :=
  ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X

/-- Automatically monotonic, exit-free (`XPost := False`) CPS call combinator against `Γc`. -/
@[expose] def cCall (Γc : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (k : Post bs) (m : Mem 64) : Prop :=
  ∃ Q' : Post bs, Γc f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → k r m'

/-- Read-only 64-bit cell access at `a` passing value `v` to continuation `k`. -/
@[expose] def mRd64 (a : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 a v ⋆ R) m ∧ k v m

/-- Read-only 32-bit cell access at `a` passing value `v` to continuation `k`. -/
@[expose] def mRd32 (a : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) a v ⋆ R) m ∧ k v m

/-- Overwrite 64-bit cell at `a` with `v`. -/
@[expose] def mWr64 (a v : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 64) (R : Mem 64 → Prop),
    (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a v ⋆ R) m' → k m'

/-- Read-modify-write 64-bit cell at `a` via `f`, passing old value to `k`. -/
@[expose] def mUpd64 (a : BitVec 64) (f : BitVec 64 → BitVec 64)
    (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 64) (R : Mem 64 → Prop),
    (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a (f old) ⋆ R) m' → k old m'

/-- Dereference `tc->st->rt`. -/
@[expose] def mTcRt (tc : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 st k) m

/-- Dereference `tc->st`, `st->pool`. -/
@[expose] def mTcStPool (tc : BitVec 64)
    (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 (st + 8#64) (fun pool => k st pool)) m

/-- Dereference `tc->st`, `st->rt`, `st->pool`, `st->env`. -/
@[expose] def mTcStRtPoolEnv (tc : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 st (fun rt => mRd64 (st + 8#64) (fun pool =>
    mRd64 (st + 16#64) (fun env => k st rt pool env)))) m

abbrev t1 : List Ty := [i64]
abbrev t2 : List Ty := [i64, i64]
abbrev t3 : List Ty := [i64, i64, i64]
abbrev t4 : List Ty := [i64, i64, i64, i64]
abbrev t5 : List Ty := [i64, i64, i64, i64, i64]
abbrev t2i : List Ty := [i64, i64, i32]
abbrev t2ii : List Ty := [i64, i64, i32, i32]
abbrev t3b : List Ty := [i64, i64, i64, .bool]
abbrev t3bb : List Ty := [i64, i64, i64, .bool, .bool]
abbrev t3bbb : List Ty := [i64, i64, i64, .bool, .bool, .bool]
abbrev tExpE : List Ty := [.bool, i64, i32]
abbrev tExpOE : List Ty := [.bool, .bool, i64, i32]
abbrev tExpB : List Ty := [.bool, .bool, i32]
abbrev tExpU : List Ty := [.bool, i32, i32]

abbrev cTag (Γc : Env) (e : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_obj_tag" t1 [i32] (e, ()) (fun r => k r.1)
abbrev cGet (Γc : Env) (e : BitVec 64) (i : BitVec 32) (k : BitVec 64 → Mem 64 → Prop) :
    Mem 64 → Prop := cCall Γc "lk_ctor_get" [i64, i32] t1 (e, i, ()) (fun r => k r.1)
abbrev cInc (Γc : Env) (o : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_inc" t1 [] (o, ()) (fun _ => k)
abbrev cDec (Γc : Env) (rt o : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_dec" t2 [i32] (rt, o, ()) (fun _ => k)
abbrev cErr (Γc : Env) (tc : BitVec 64) (code : BitVec 32) (e1 e2 nm : BitVec 64)
    (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, code, e1, e2, nm, ()) (fun _ => k)
abbrev cCall1 (Γc : Env) (f : Sym) (as : List Ty) (b : Ty) (xs : Tup Val as)
    (k : Val b → Mem 64 → Prop) : Mem 64 → Prop := cCall Γc f as [b] xs (fun r => k r.1)
abbrev cCall0 (Γc : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (k : Mem 64 → Prop) : Mem 64 → Prop := cCall Γc f as [] xs (fun _ => k)

theorem cCall_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Post bs} {m : Mem 64}
    (h : cCall Γc f as bs xs k1 m) (himp : ∀ r m', k1 r m' → k2 r m') :
    cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q0, hΓ, hQ⟩
  exact ⟨Q0, hΓ, fun r m' h0 => himp r m' (hQ r m' h0)⟩

theorem cCall_intro {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : Γc f as bs xs m k (fun _ _ _ _ => False)) :
    cCall Γc f as bs xs k m :=
  ⟨k, h, fun _ _ h0 => h0⟩

theorem wp_cCall {Γ Γc : Env} (hsub : EnvSub Γc Γ) {as bs rs : List Ty} {hint : InlineHint}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : cCall Γc f as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m := by
  rcases hpre with ⟨Q0, hΓc, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hsub f as bs (vals args) m Q0 _ hΓc,
    fun r m' h => hcont r m' (hQ0 r m' h), fun _ _ _ _ h => h.elim⟩

/-- `lean::tc_fail(tc, code, e1, e2, nm)`: sets error and reads back `tc->diag.err`. -/
@[expose] def mTcFail (Γc : Env) (tc : BitVec 64) (code : BitVec 32) (e1 e2 nm : BitVec 64)
    (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cErr Γc tc code e1 e2 nm (mRd32 (tc + 72#64) (fun err =>
    k (if err ≠ 0#32 then err else code))) m

/-- `lean::tc_fail_oom(tc)`. -/
abbrev mTcFailOom (Γc : Env) (tc : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  mTcFail Γc tc 15#32 0#64 0#64 0#64 k

/-- Read `tc->diag.err`; if zero, call `tc_fail_code(tc, fallback)`. -/
@[expose] def mTcErrCode (Γc : Env) (tc : BitVec 64) (fallback : BitVec 32)
    (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd32 (tc + 72#64) (fun err m1 =>
    if err ≠ 0#32 then k err m1 else mTcFail Γc tc fallback 0#64 0#64 0#64 k m1) m

/-- `lean::tc_ensure_err(tc, code)`: sets `tc->diag.err` iff currently `0` and `code ≠ 0`. -/
@[expose] def mTcEnsureErr (Γc : Env) (tc : BitVec 64) (code : BitVec 32)
    (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd32 (tc + 72#64) (fun err m1 =>
    if err = 0#32 ∧ code ≠ 0#32 then cErr Γc tc code 0#64 0#64 0#64 k m1 else k m1) m

/-- `lean::adopt_tc_expr(tc, raw)` / `adopt_tc_level(tc, raw)`. -/
@[expose] def mAdoptExpr (Γc : Env) (tc raw : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  if raw = 0#64 then mTcFailOom Γc tc onErr m else onOk raw m

/-- `lean::adopt_tc_res(tc, raw)` (`expected<expr, KernelErr>`). -/
@[expose] def mAdoptTcRes (Γc : Env) (rt tc raw : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd32 (tc + 72#64) (fun err m1 =>
    if err ≠ 0#32 then
      (if raw ≠ 0#64 then cDec Γc rt raw (mRd32 (tc + 72#64) onErr) else onErr err) m1
    else if raw = 0#64 then mTcFailOom Γc tc onErr m1
    else onOk raw m1) m

/-- `lean::adopt_tc_opt_res(tc, raw)` (`expected<optional<expr>, KernelErr>`). -/
@[expose] def mAdoptTcOptRes (Γc : Env) (rt tc raw : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onNone : Mem 64 → Prop)
    (onSome : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd32 (tc + 72#64) (fun err m1 =>
    if err ≠ 0#32 then
      (if raw ≠ 0#64 then cDec Γc rt raw (mRd32 (tc + 72#64) onErr) else onErr err) m1
    else if raw = 0#64 then onNone m1
    else onSome raw m1) m

/-- `ScopedRecDepth` entry (checks `diag.err`, `rec_depth < max_rec_depth`, `fuel ≠ 0`). -/
@[expose] def scopedRecDepthEnter (Γc : Env) (tc : BitVec 64)
    (onFail : Mem 64 → Prop) (onOk : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd32 (tc + 72#64) (fun err m0 =>
    if err ≠ 0#32 then onFail m0
    else
      ∃ (rd maxRd fuel : BitVec 64) (R : Mem 64 → Prop),
        (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
         cell64 (tc + 64#64) fuel ⋆ R) m0 ∧
        if rd.ult maxRd = false then
          cErr Γc tc 14#32 0#64 0#64 0#64 onFail m0
        else if fuel = 0#64 then
          cErr Γc tc 17#32 0#64 0#64 0#64 onFail m0
        else
          ∀ m1, (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
                 cell64 (tc + 64#64) (fuel - 1#64) ⋆ R) m1 → onOk m1) m

/-- `ScopedRecDepth` destructor (`tc->rec_depth -= 1`). -/
@[expose] def scopedRecDepthExit (tc : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mUpd64 (tc + 48#64) (fun rd => rd - 1#64) (fun _ => k) m

/-- `ScopedU64Vec::collect_app_args(e)` on fresh empty vector (`m_mh = &__lk_rt->mh`). -/
@[expose] def collectAppArgsSpec (Γc : Env) (mh e : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (e, ()) (fun n m1 =>
    if n = 0#64 then k 0#64 0#64 e m1
    else
      cCall1 Γc "lk_tc_u64_vec_alloc" t3 i64 (mh, 0#64, n, ()) (fun raw m2 =>
        if raw = 0#64 then k 0#64 0#64 0#64 m2
        else
          cCall1 Γc "lk_tc_u64_vec_fill_fwd" t3 i64 (e, raw, n, ())
            (fun hd m3 => k raw n hd m3) m2) m1) m

/-- Thin `extern "C"` wrapper for `expected<expr, KernelErr>` → `u64` (`0` on error). -/
@[expose] def cWrapExpE (Γc : Env) (fn : Sym) (as : List Ty) (tc : BitVec 64)
    (mkArgs : BitVec 64 → Tup Val as) (m : Mem 64) (Q : Post [i64]) (_ : XPost) : Prop :=
  mTcRt tc (fun rt =>
    cCall Γc fn as tExpE (mkArgs rt) (fun (ok, v, err, ()) m1 =>
      if ok = false then mTcEnsureErr Γc tc err (fun m' => Q (0#64, ()) m') m1
      else cDec Γc rt 1#64 (fun m' => Q (v, ()) m') m1)) m

/-- Thin `extern "C"` wrapper for `expected<optional<expr>, KernelErr>` → `u64` (`0` none/err). -/
@[expose] def cWrapExpOE (Γc : Env) (fn : Sym) (as : List Ty) (tc : BitVec 64)
    (mkArgs : BitVec 64 → Tup Val as) (m : Mem 64) (Q : Post [i64]) (_ : XPost) : Prop :=
  mTcRt tc (fun rt =>
    cCall Γc fn as tExpOE (mkArgs rt) (fun (ok, hasV, v, err, ()) m1 =>
      if ok = false then mTcEnsureErr Γc tc err (fun m' => Q (0#64, ()) m') m1
      else if hasV = false then Q (0#64, ()) m1
      else cDec Γc rt 1#64 (fun m' => Q (v, ()) m') m1)) m

/-- Thin `extern "C"` wrapper for `expected<bool, KernelErr>` → `u32` (`LK_TC_*`). -/
@[expose] def cWrapExpB (Γc : Env) (fn : Sym) (as : List Ty) (tc : BitVec 64)
    (mkArgs : BitVec 64 → Tup Val as) (m : Mem 64) (Q : Post [i32]) (_ : XPost) : Prop :=
  mTcRt tc (fun rt =>
    cCall Γc fn as tExpB (mkArgs rt) (fun (ok, v, err, ()) m1 =>
      if ok = false then mTcEnsureErr Γc tc err (fun m' => Q (2#32, ()) m') m1
      else Q (if v then 1#32 else 0#32, ()) m1)) m

/-- Thin `extern "C"` wrapper for `expected<u32, KernelErr>` → `u32` (`LK_LBOOL_*`). -/
@[expose] def cWrapExpU (Γc : Env) (fn : Sym) (as : List Ty) (tc : BitVec 64)
    (mkArgs : BitVec 64 → Tup Val as) (m : Mem 64) (Q : Post [i32]) (_ : XPost) : Prop :=
  mTcRt tc (fun rt =>
    cCall Γc fn as tExpU (mkArgs rt) (fun (ok, v, err, ()) m1 =>
      if ok = false then mTcEnsureErr Γc tc err (fun m' => Q (3#32, ()) m') m1
      else Q (v, ()) m1)) m

end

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

/-! ## 2. `Whnf.lean` FrameCalc WP Specs & Proofs (`10` `c0++1` + `10` `extern "C"` = `20` fns) -/

public section

@[expose] def leanTcEnsureSortCoreSpec (Γc : Env) : Spec t4 tExpE :=
  fun (rt, tc, e, s, ()) m Q _ =>
    cTag Γc e (fun t m1 =>
      if t = 3#32 then cInc Γc e (fun m2 => Q (true, e, 0#32, ()) m2) m1
      else cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, e, ()) (fun (ok, nw, err, ()) m2 =>
        if ok = false then Q (false, 0#64, err, ()) m2
        else cTag Γc nw (fun t2 m3 =>
          if t2 = 3#32 then Q (true, nw, 0#32, ()) m3
          else mTcFail Γc tc 7#32 s 0#64 0#64
            (fun ec => cDec Γc rt nw (fun m4 => Q (false, 0#64, ec, ()) m4)) m3) m2) m1) m

@[expose] def leanTcEnsurePiCoreSpec (Γc : Env) : Spec t4 tExpE :=
  fun (rt, tc, e, s, ()) m Q _ =>
    cTag Γc e (fun t m1 =>
      if t = 7#32 then cInc Γc e (fun m2 => Q (true, e, 0#32, ()) m2) m1
      else cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, e, ()) (fun (ok, nw, err, ()) m2 =>
        if ok = false then Q (false, 0#64, err, ()) m2
        else cTag Γc nw (fun t2 m3 =>
          if t2 = 7#32 then Q (true, nw, 0#32, ()) m3
          else mTcFail Γc tc 6#32 s 0#64 0#64
            (fun ec => cDec Γc rt nw (fun m4 => Q (false, 0#64, ec, ()) m4)) m3) m2) m1) m

@[expose] def leanTcEnsureSortSpec (Γc : Env) : Spec t4 tExpE :=
  fun (rt, tc, e, s, ()) m Q _ =>
    cCall Γc "lean__tc_ensure_sort_core" t4 tExpE (rt, tc, e, s, ()) Q m

@[expose] def leanTcEnsurePiSpec (Γc : Env) : Spec t4 tExpE :=
  fun (rt, tc, e, s, ()) m Q _ =>
    cCall Γc "lean__tc_ensure_pi_core" t4 tExpE (rt, tc, e, s, ()) Q m

@[expose] def leanTcEnsureTypeSpec (Γc : Env) : Spec t3 tExpE :=
  fun (rt, tc, e, ()) m Q _ =>
    cCall1 Γc "lk_tc_infer" t2 i64 (tc, e, ()) (fun raw =>
      mAdoptTcRes Γc rt tc raw (fun ec m' => Q (false, 0#64, ec, ()) m') (fun ty =>
        cCall Γc "lean__tc_ensure_sort_core" t4 tExpE (rt, tc, ty, e, ())
          (fun res => cDec Γc rt ty (fun m' => Q res m')))) m

@[expose] def leanTcIsPropSpec (Γc : Env) : Spec t3 tExpB :=
  fun (rt, tc, e, ()) m Q _ =>
    cCall1 Γc "lk_tc_infer" t2 i64 (tc, e, ()) (fun raw =>
      mAdoptTcRes Γc rt tc raw (fun ec m' => Q (false, false, ec, ()) m') (fun ty =>
        cCall Γc "lean__tc_ensure_sort" t4 tExpE (rt, tc, ty, ty, ()) (fun (okS, s, errS, ()) m2 =>
          if okS = false then cDec Γc rt ty (fun m' => Q (false, false, errS, ()) m') m2
          else cGet Γc s 0#32 (fun u =>
            cCall1 Γc "lk_level_normalizes_to_zero" t2 i32 (rt, u, ()) (fun z m3 =>
              if z = 2#32 then
                mTcFailOom Γc tc (fun ec =>
                  cDec Γc rt s (cDec Γc rt ty (fun m' => Q (false, false, ec, ()) m'))) m3
              else
                cDec Γc rt s (cDec Γc rt ty
                  (fun m' => Q (true, decide (z ≠ 0#32), 0#32, ()) m')) m3)) m2))) m

@[expose] def leanTcWhnfFvarSpec (Γc : Env) : Spec t3bb tExpE :=
  fun (rt, tc, e, cr, cp, ()) m Q _ =>
    cCall1 Γc "lk_lctx_whnf_fvar" t2 i64 (tc + 8#64, e, ()) (fun v m1 =>
      if v ≠ 0#64 then
        cCall Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, v, cr, cp, ())
          (fun res => cDec Γc rt v (fun m' => Q res m')) m1
      else cInc Γc e (fun m' => Q (true, e, 0#32, ()) m') m1) m

@[expose] def leanTcReduceProjSpec (Γc : Env) : Spec t3bb tExpOE :=
  fun (rt, tc, e, cr, cp, ()) m Q _ =>
    cGet Γc e 1#32 (fun idxNat =>
    cCall1 Γc "lk_tc_to_proj_idx" t1 i64 (idxNat, ()) (fun idx m1 =>
      if idx = 0xFFFFFFFFFFFFFFFF#64 then Q (true, false, 0#64, 0#32, ()) m1
      else cGet Γc e 2#32 (fun inner m2 =>
        let afterC (c : BitVec 64) (m3 : Mem 64) : Prop :=
          cGet Γc e 0#32 (fun sn =>
          cCall Γc "lean__tc_reduce_proj_core" t5 tExpOE (rt, tc, c, sn, idx, ())
            (fun res => cDec Γc rt c (fun m' => Q res m'))) m3
        if cp = true then
          cCall Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, inner, cr, cp, ())
            (fun (ok, wc, err, ()) m3 =>
              if ok = false then cDec Γc rt 1#64 (fun m' => Q (false, false, 0#64, err, ()) m') m3
              else cDec Γc rt 1#64 (cDec Γc rt 1#64 (afterC wc)) m3) m2
        else
          cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, inner, ()) (fun (ok, w, err, ()) m3 =>
            if ok = false then cDec Γc rt 1#64 (fun m' => Q (false, false, 0#64, err, ()) m') m3
            else cDec Γc rt 1#64 (cDec Γc rt 1#64 (afterC w)) m3) m2) m1)) m

@[expose] def leanTcWhnfCoreSpec (Γc : Env) : Spec t3bb tExpE :=
  fun (rt, tc, e, cr, cp, ()) m Q _ =>
    cCall Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, e, cr, cp, true, ()) Q m

/-- Fuel-bounded `while (true)` reduction loop of `lean__tc_whnf`. -/
@[expose] def leanTcWhnfLoop (Γc : Env) (rt tc st pool e : BitVec 64) (Q : Post tExpE) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, t, m =>
    cCall Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, t, false, false, ())
      (fun (ok1, t1, err1, ()) m1 =>
        if ok1 = false then cDec Γc rt t (fun m' => Q (false, 0#64, err1, ()) m') m1
        else cCall Γc "lean__tc_reduce_nat" t3 tExpOE (rt, tc, t1, ())
          (fun (okN, hasV, v, errN, ()) m2 =>
            if okN = false then
              cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (false, 0#64, errN, ()) m')) m2
            else if hasV = true then
              cCall1 Γc "lk_expr_map_insert" t5 i32 (rt, pool, st + 112#64, e, v, ())
                (fun ins m3 =>
                  if ins = 2#32 then
                    mTcFailOom Γc tc (fun ec =>
                      cDec Γc rt v (cDec Γc rt t1 (cDec Γc rt t
                        (fun m' => Q (false, 0#64, ec, ()) m')))) m3
                  else cDec Γc rt t1 (cDec Γc rt t
                    (fun m' => Q (true, v, 0#32, ()) m')) m3) m2
            else cCall1 Γc "lk_tc_unfold_definition" t2 i64 (tc, t1, ()) (fun rawU =>
              mAdoptTcOptRes Γc rt tc rawU
                (fun ec => cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (false, 0#64, ec, ()) m')))
                (cCall1 Γc "lk_expr_map_insert" t5 i32 (rt, pool, st + 112#64, e, t1, ())
                  (fun ins m4 =>
                    if ins = 2#32 then
                      mTcFailOom Γc tc (fun ec =>
                        cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (false, 0#64, ec, ()) m'))) m4
                    else cDec Γc rt t (fun m' => Q (true, t1, 0#32, ()) m') m4))
                (fun nxt m3 =>
                  ∃ (fl : BitVec 64) (Rfl : Mem 64 → Prop),
                    (cell64 (tc + 64#64) fl ⋆ Rfl) m3 ∧
                    if fl = 0#64 then
                      mTcFail Γc tc 17#32 0#64 0#64 0#64 (fun ec =>
                        cDec Γc rt nxt (cDec Γc rt t1 (cDec Γc rt t
                          (fun m' => Q (false, 0#64, ec, ()) m')))) m3
                    else
                      ∀ m4, (cell64 (tc + 64#64) (fl - 1#64) ⋆ Rfl) m4 →
                        cDec Γc rt t (cDec Γc rt 1#64 (cDec Γc rt t1
                          (leanTcWhnfLoop Γc rt tc st pool e Q n nxt))) m4)) m2) m1) m

/-- Continuation of `lean__tc_whnf` after easy-tag / non-let-fvar bypass. -/
@[expose] def leanTcWhnfAfterFvar (Γc : Env) (rt tc e : BitVec 64) (Q : Post tExpE) (m2 : Mem 64) :
    Prop :=
  cCall0 Γc "lk_tc_sync_env" t1 (tc, ()) (
  mTcStPool tc (fun st pool =>
  cCall1 Γc "lk_expr_map_find" t4 i64 (rt, pool, st + 112#64, e, ()) (fun hit m3 =>
    if hit = 2#64 then mTcFailOom Γc tc (fun ec m' => Q (false, 0#64, ec, ()) m') m3
    else if hit ≠ 0#64 then cInc Γc hit (fun m' => Q (true, hit, 0#32, ()) m') m3
    else
      let runLoop (m4 : Mem 64) : Prop :=
        scopedRecDepthEnter Γc tc
          (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m'))
          (cInc Γc e (fun m5 => ∃ n : Nat,
            leanTcWhnfLoop Γc rt tc st pool e
              (fun res m' => scopedRecDepthExit tc (Q res) m') n e m5)) m4
      mRd64 (tc + 104#64) (fun hooks m4 =>
        if hooks ≠ 0#64 then
          cCall1 Γc "lk_tc_accel_dispatch" t2 i64 (tc, e, ()) (fun rawA =>
            mAdoptTcOptRes Γc rt tc rawA (fun ec m' => Q (false, 0#64, ec, ()) m') runLoop
              (fun ar =>
                cCall1 Γc "lk_expr_map_insert" t5 i32 (rt, pool, st + 112#64, e, ar, ())
                  (fun ins m6 =>
                    if ins = 2#32 then
                      mTcFailOom Γc tc (fun ec =>
                        cDec Γc rt ar (fun m' => Q (false, 0#64, ec, ()) m')) m6
                    else Q (true, ar, 0#32, ()) m6))) m4
        else runLoop m4) m3))) m2

@[expose] def leanTcWhnfSpec (Γc : Env) : Spec t3 tExpE :=
  fun (rt, tc, e, ()) m Q _ =>
    mRd32 (tc + 72#64) (fun err0 m0 =>
      if err0 ≠ 0#32 then Q (false, 0#64, err0, ()) m0
      else cTag Γc e (fun tag m1 =>
        if tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32 then
          cInc Γc e (fun m' => Q (true, e, 0#32, ()) m') m1
        else if tag = 10#32 then
          cGet Γc e 1#32 (fun inner => cCall Γc "lean__tc_whnf" t3 tExpE (rt, tc, inner, ()) Q) m1
        else if tag = 1#32 then
          cCall1 Γc "lk_lctx_is_let_fvar" t2 i32 (tc + 8#64, e, ()) (fun il m2 =>
            if il = 0#32 then cInc Γc e (fun m' => Q (true, e, 0#32, ()) m') m2
            else leanTcWhnfAfterFvar Γc rt tc e Q m2) m1
        else leanTcWhnfAfterFvar Γc rt tc e Q m1) m0) m

/-- Thin `extern "C"` wrapper specs for `Whnf.lean`. -/
@[expose] def lkTcEnsureSortCoreSpec (Γc : Env) : Spec t3 [i64] :=
  fun (tc, e, s, ()) =>
    cWrapExpE Γc "lean__tc_ensure_sort_core" t4 tc (fun rt => (rt, tc, e, s, ()))
@[expose] def lkTcEnsurePiCoreSpec (Γc : Env) : Spec t3 [i64] :=
  fun (tc, e, s, ()) => cWrapExpE Γc "lean__tc_ensure_pi_core" t4 tc (fun rt => (rt, tc, e, s, ()))
@[expose] def lkTcEnsureSortSpec (Γc : Env) : Spec t3 [i64] :=
  fun (tc, e, s, ()) => cWrapExpE Γc "lean__tc_ensure_sort" t4 tc (fun rt => (rt, tc, e, s, ()))
@[expose] def lkTcEnsurePiSpec (Γc : Env) : Spec t3 [i64] :=
  fun (tc, e, s, ()) => cWrapExpE Γc "lean__tc_ensure_pi" t4 tc (fun rt => (rt, tc, e, s, ()))
@[expose] def lkTcEnsureTypeSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpE Γc "lean__tc_ensure_type" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcIsPropSpec (Γc : Env) : Spec t2 [i32] :=
  fun (tc, e, ()) => cWrapExpB Γc "lean__tc_is_prop" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcWhnfFvarSpec (Γc : Env) : Spec t2ii [i64] :=
  fun (tc, e, cr, cp, ()) =>
    cWrapExpE Γc "lean__tc_whnf_fvar" t3bb tc
      (fun rt => (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()))
@[expose] def lkTcReduceProjSpec (Γc : Env) : Spec t2ii [i64] :=
  fun (tc, e, cr, cp, ()) =>
    cWrapExpOE Γc "lean__tc_reduce_proj" t3bb tc
      (fun rt => (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()))
@[expose] def lkTcWhnfCoreSpec (Γc : Env) : Spec t2ii [i64] :=
  fun (tc, e, cr, cp, ()) =>
    cWrapExpE Γc "lean__tc_whnf_core" t3bb tc
      (fun rt => (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()))
@[expose] def lkTcWhnfSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpE Γc "lean__tc_whnf" t3 tc (fun rt => (rt, tc, e, ()))

theorem lean__tc_ensure_sort_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcEnsureSortCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_ensure_sort_core.body xs m Q X := by
  dsimp [lean__tc_ensure_sort_core]; rintro ⟨rt, tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_ensure_sort_core_body; dsimp only [leanTcEnsureSortCoreSpec] at h
  cstep1 hsub h t; by_cases ht : t = 3#32
  · rw [ite_eq_left ht] at h; subst ht; sym => fsteps; ftactic => cstep0 hsub h; sym => fsteps
  rw [ite_eq_right ht] at h; sym => fsteps; ftactic =>
    cstepE hsub h ok nw err; cases ok
    · simp only [↓reduceIte] at h; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
      cstep1 hsub h t2; by_cases ht2 : t2 = 3#32
      · rw [ite_eq_left ht2] at h; subst ht2; sym => fsteps
      rw [ite_eq_right ht2] at h; sym => fsteps; ftactic =>
        cstep0 hsub h; rcases h with ⟨e2, Re, hme, h⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps; ftactic => clear hme; cdec hsub h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2
          sym => fsteps; ftactic => clear hme; cdec hsub h; sym => fsteps

theorem lean__tc_ensure_pi_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcEnsurePiCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_ensure_pi_core.body xs m Q X := by
  dsimp [lean__tc_ensure_pi_core]; rintro ⟨rt, tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_ensure_pi_core_body; dsimp only [leanTcEnsurePiCoreSpec] at h
  cstep1 hsub h t; by_cases ht : t = 7#32
  · rw [ite_eq_left ht] at h; subst ht; sym => fsteps; ftactic => cstep0 hsub h; sym => fsteps
  rw [ite_eq_right ht] at h; sym => fsteps; ftactic =>
    cstepE hsub h ok nw err; cases ok
    · simp only [↓reduceIte] at h; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
      cstep1 hsub h t2; by_cases ht2 : t2 = 7#32
      · rw [ite_eq_left ht2] at h; subst ht2; sym => fsteps
      rw [ite_eq_right ht2] at h; sym => fsteps; ftactic =>
        cstep0 hsub h; rcases h with ⟨e2, Re, hme, h⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps; ftactic => clear hme; cdec hsub h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2
          sym => fsteps; ftactic => clear hme; cdec hsub h; sym => fsteps

theorem lean__tc_ensure_sort_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcEnsureSortSpec Γc xs m Q X →
      Func.wp Γ lean__tc_ensure_sort.body xs m Q X := by
  dsimp [lean__tc_ensure_sort]; rintro ⟨rt, tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_ensure_sort_body; dsimp only [leanTcEnsureSortSpec] at h
  cstepE hsub h ok v err; sym => fsteps

theorem lean__tc_ensure_pi_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcEnsurePiSpec Γc xs m Q X →
      Func.wp Γ lean__tc_ensure_pi.body xs m Q X := by
  dsimp [lean__tc_ensure_pi]; rintro ⟨rt, tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_ensure_pi_body; dsimp only [leanTcEnsurePiSpec] at h
  cstepE hsub h ok v err; sym => fsteps

theorem lean__tc_ensure_type_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcEnsureTypeSpec Γc xs m Q X →
      Func.wp Γ lean__tc_ensure_type.body xs m Q X := by
  dsimp [lean__tc_ensure_type]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_ensure_type_body; dsimp only [leanTcEnsureTypeSpec, mAdoptTcRes] at h
  cstep1 hsub h raw; rcases h with ⟨err, Re, hme, h⟩
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr] at h
    by_cases hraw : raw ≠ 0#64
    · rw [ite_eq_left hraw] at h; sym => fsteps; ftactic =>
        clear hme; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; sym => fsteps
    · rw [ite_eq_right hraw] at h; cnot hraw; sym => fsteps
  · rw [ite_eq_right herr] at h; cnot herr
    by_cases hraw : raw = 0#64
    · rw [ite_eq_left hraw] at h; subst hraw; sym => fsteps; ftactic =>
        clear hme; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
    · rw [ite_eq_right hraw] at h; sym => fsteps; ftactic =>
        clear hme; cstepE hsub h ok s es; cdec hsub h; sym => fsteps

theorem lean__tc_is_prop_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsPropSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_prop.body xs m Q X := by
  dsimp [lean__tc_is_prop]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_prop_body; dsimp only [leanTcIsPropSpec, mAdoptTcRes] at h
  cstep1 hsub h raw; rcases h with ⟨err, Re, hme, h⟩
  by_cases herr : err ≠ 0#32
  · rw [ite_eq_left herr] at h
    by_cases hraw : raw ≠ 0#64
    · rw [ite_eq_left hraw] at h; sym => fsteps; ftactic =>
        clear hme; cdec hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; sym => fsteps
    · rw [ite_eq_right hraw] at h; cnot hraw; sym => fsteps
  · rw [ite_eq_right herr] at h; cnot herr
    by_cases hraw : raw = 0#64
    · rw [ite_eq_left hraw] at h; subst hraw; sym => fsteps; ftactic =>
        clear hme; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
    · rw [ite_eq_right hraw] at h; sym => fsteps; ftactic =>
        clear hme; cstepE hsub h okS s errS; cases okS
        · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
          cstep1 hsub h u; cstep1 hsub h z; by_cases hz2 : z = 2#32
          · rw [ite_eq_left hz2] at h; subst hz2; sym => fsteps; ftactic =>
              cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
              by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at h; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
              · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps; ftactic =>
                  clear hme2; cdec hsub h; cdec hsub h; sym => fsteps
          · rw [ite_eq_right hz2] at h; sym => fsteps; ftactic =>
              cdec hsub h; cdec hsub h; sym => fsteps

theorem lean__tc_whnf_fvar_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcWhnfFvarSpec Γc xs m Q X →
      Func.wp Γ lean__tc_whnf_fvar.body xs m Q X := by
  dsimp [lean__tc_whnf_fvar]; rintro ⟨rt, tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_whnf_fvar_body; dsimp only [leanTcWhnfFvarSpec] at h
  sym => fsteps; ftactic =>
    cstep1 hsub h v; by_cases hv : v ≠ 0#64
    · rw [ite_eq_left hv] at h; sym => fsteps; ftactic =>
        cstepE hsub h ok r err; cdec hsub h; sym => fsteps
    · rw [ite_eq_right hv] at h; cnot hv; sym => fsteps; ftactic => cstep0 hsub h; sym => fsteps

theorem lean__tc_reduce_proj_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceProjSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_proj.body xs m Q X := by
  dsimp [lean__tc_reduce_proj]; rintro ⟨rt, tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_proj_body; dsimp only [leanTcReduceProjSpec] at h
  cstep1 hsub h idxNat; cstep1 hsub h idx; by_cases hbad : idx = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hbad] at h; subst hbad; sym => fsteps
  rw [ite_eq_right hbad] at h; sym => fsteps; ftactic =>
    cstep1 hsub h inner
    refine wp_join_group (fun (c, ()) m3 =>
      cGet Γc e 0#32 (fun sn =>
        cCall Γc "lean__tc_reduce_proj_core" t5 tExpOE (rt, tc, c, sn, idx, ())
          (fun res => cDec Γc rt c (fun m' => Q res m'))) m3) ?_ ?_
    · rintro _ ⟨c, ⟨⟩⟩ m3 hpc; dsimp only [Blocks.get] at hpc ⊢
      cstep1 hsub hpc sn; cstepOE hsub hpc ok hv r err; cdec hsub hpc; sym => fsteps
    · intro J hJ; cases cp
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; sym => fsteps; ftactic =>
          cstepE hsub h ok w err; cases ok
          · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
          · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
              cdec hsub h; cdec hsub h; exact hJ (w, ()) _ h
      · simp only [↓reduceIte] at h; sym => fsteps; ftactic =>
          cstepE hsub h ok wc err; cases ok
          · simp only [↓reduceIte] at h; sym => fsteps; ftactic => cdec hsub h; sym => fsteps
          · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps; ftactic =>
              cdec hsub h; cdec hsub h; exact hJ (wc, ()) _ h

theorem lean__tc_whnf_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcWhnfCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_whnf_core.body xs m Q X := by
  dsimp [lean__tc_whnf_core]; rintro ⟨rt, tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_whnf_core_body; dsimp only [leanTcWhnfCoreSpec] at h
  cstepE hsub h ok v err; sym => fsteps

theorem lean__tc_whnf_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcWhnfSpec Γc xs m Q X → Func.wp Γ lean__tc_whnf.body xs m Q X := by
  dsimp [lean__tc_whnf]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_whnf_body; dsimp only [leanTcWhnfSpec] at h
  rcases h with ⟨err0, R0, hm0, h⟩
  by_cases herr0 : err0 ≠ 0#32; · rw [ite_eq_left herr0] at h; sym => fsteps
  rw [ite_eq_right herr0] at h; cnot herr0; sym => fsteps; ftactic =>
    clear hm0; cstep1 hsub h tag
    refine wp_join_group (fun () m1 => cInc Γc e (fun m' => Q (true, e, 0#32, ()) m') m1)
      (fun _ _ _ hinc => by dsimp only [Blocks.get]; cstep0 hsub hinc; sym => fsteps) ?_
    intro Jeasy hJeasy
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy] at h
      rcases heasy with rfl | rfl | rfl | rfl | rfl <;> (sym => fsteps; ftactic => exact h)
    rw [ite_eq_right heasy] at h
    have h0 : tag ≠ 0#32 := fun hx => heasy (Or.inl hx)
    have h3 : tag ≠ 3#32 := fun hx => heasy (Or.inr (Or.inl hx))
    have h2 : tag ≠ 2#32 := fun hx => heasy (Or.inr (Or.inr (Or.inl hx)))
    have h7 : tag ≠ 7#32 := fun hx => heasy (Or.inr (Or.inr (Or.inr (Or.inl hx))))
    have h9 : tag ≠ 9#32 := fun hx => heasy (Or.inr (Or.inr (Or.inr (Or.inr hx))))
    by_cases hmd : tag = 10#32
    · rw [ite_eq_left hmd] at h; subst hmd; sym => fsteps; ftactic =>
        cstep1 hsub h inner; cstepE hsub h ok r err; sym => fsteps
    rw [ite_eq_right hmd] at h; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun () m2 => leanTcWhnfAfterFvar Γc rt tc e Q m2) ?_ ?_
      · rintro _ ⟨⟩ m2 ha; dsimp only [leanTcWhnfAfterFvar] at ha ⊢
        cstep0 hsub ha; rcases ha with ⟨st, R1, hm1, pool, R2, hm2, ha⟩
        sym => fsteps; ftactic =>
          clear hm1 hm2; cstep1 hsub ha hit; by_cases hoom : hit = 2#64
          · rw [ite_eq_left hoom] at ha; subst hoom; sym => fsteps; ftactic =>
              cstep0 hsub ha; rcases ha with ⟨e2, Re2, hme2, ha⟩
              by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at ha; sym => fsteps
              · rw [ite_eq_right he2] at ha; cnot he2; sym => fsteps
          rw [ite_eq_right hoom] at ha; by_cases hhit : hit ≠ 0#64
          · rw [ite_eq_left hhit] at ha; sym => fsteps; ftactic => cstep0 hsub ha; sym => fsteps
          rw [ite_eq_right hhit] at ha; cnot hhit; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun () m4 =>
              scopedRecDepthEnter Γc tc
                (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m'))
                (cInc Γc e (fun m5 => ∃ n : Nat,
                  leanTcWhnfLoop Γc rt tc st pool e
                    (fun res m' => scopedRecDepthExit tc (Q res) m') n e m5)) m4)
              ?_ ?_
            · rintro _ ⟨⟩ m4 hrl; dsimp only [Blocks.get, scopedRecDepthEnter] at hrl ⊢
              refine wp_join_group (fun p m4g =>
                tc = p.1 ∧ (if p.2.1 = 0#32 then
                  mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m') m4g
                else cInc Γc e (fun m5 => ∃ n : Nat,
                  leanTcWhnfLoop Γc rt tc st pool e
                    (fun res m' => scopedRecDepthExit tc (Q res) m') n e m5) m4g)) ?_ ?_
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
                rw [ite_eq_right hok0] at hg; sym => fsteps; ftactic =>
                  cstep0 hsub hg; rcases hg with ⟨n0, hn0⟩; sym => fsteps_nogrp; ftactic =>
                    refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
                      (fun s => (s.2, ())) (fun s => s.1)
                      (fun s ml => leanTcWhnfLoop Γc rt tc st pool e
                        (fun res m' => scopedRecDepthExit tc (Q res) m') s.1 s.2 ml)
                      (fun L hL => hL (n0, e) _ hn0) ?_
                    rintro L ⟨n, t⟩ ml hInv ih; dsimp only [Blocks.get]
                    cases n with | zero => exact hInv.elim | succ n =>
                    dsimp only [leanTcWhnfLoop] at hInv; sym => fsteps; ftactic =>
                    cstepE hsub hInv ok1 t1 err1; cases ok1
                    · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                        cdec hsub hInv; crexit hInv
                    simp only [Bool.true_eq_false, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
                      cstepOE hsub hInv okN hasV v errN; cases okN
                      · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                          cdec hsub hInv; cdec hsub hInv; crexit hInv
                      simp only [Bool.true_eq_false, ↓reduceIte] at hInv; cases hasV
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hInv
                        sym => fsteps; ftactic =>
                          cstep1 hsub hInv rawU; rcases hInv with ⟨eU, ReU, hmeU, hInv⟩
                          by_cases heU : eU ≠ 0#32
                          · rw [ite_eq_left heU] at hInv; by_cases hrU : rawU ≠ 0#64
                            · rw [ite_eq_left hrU] at hInv; sym => fsteps; ftactic =>
                                clear hmeU; cdec hsub hInv
                                rcases hInv with ⟨eU2, ReU2, hmeU2, hInv⟩
                                sym => fsteps; ftactic =>
                                  clear hmeU2; cdec hsub hInv; cdec hsub hInv; crexit hInv
                            · rw [ite_eq_right hrU] at hInv; cnot hrU; sym => fsteps; ftactic =>
                                clear hmeU; cdec hsub hInv; cdec hsub hInv; crexit hInv
                          rw [ite_eq_right heU] at hInv; cnot heU; by_cases hrU : rawU = 0#64
                          · rw [ite_eq_left hrU] at hInv; subst hrU; sym => fsteps; ftactic =>
                              clear hmeU; cstep1 hsub hInv ins; by_cases hi2 : ins = 2#32
                              · rw [ite_eq_left hi2] at hInv; subst hi2; sym => fsteps; ftactic =>
                                  cstep0 hsub hInv; rcases hInv with ⟨e2, Re2, hme2, hInv⟩
                                  by_cases he2 : e2 ≠ 0#32
                                  · rw [ite_eq_left he2] at hInv; sym => fsteps; ftactic =>
                                      clear hme2; cdec hsub hInv; cdec hsub hInv; crexit hInv
                                  · rw [ite_eq_right he2] at hInv; cnot he2
                                    sym => fsteps; ftactic =>
                                      clear hme2; cdec hsub hInv; cdec hsub hInv; crexit hInv
                              · rw [ite_eq_right hi2] at hInv; sym => fsteps; ftactic =>
                                  cdec hsub hInv; crexit hInv
                          · rw [ite_eq_right hrU] at hInv; sym => fsteps; ftactic =>
                              clear hmeU; rcases hInv with ⟨fl, Rfl, hmfl, hInv⟩
                              by_cases hfl0 : fl = 0#64
                              · rw [ite_eq_left hfl0] at hInv; subst hfl0; sym => fsteps; ftactic =>
                                  clear hmfl; cstep0 hsub hInv
                                  rcases hInv with ⟨e2, Re2, hme2, hInv⟩
                                  by_cases he2 : e2 ≠ 0#32
                                  · rw [ite_eq_left he2] at hInv; sym => fsteps; ftactic =>
                                      clear hme2; cdec hsub hInv; sym => fsteps; ftactic =>
                                        cdec hsub hInv; cdec hsub hInv; crexit hInv
                                  · rw [ite_eq_right he2] at hInv; cnot he2
                                    sym => fsteps; ftactic =>
                                      clear hme2; cdec hsub hInv; sym => fsteps; ftactic =>
                                        cdec hsub hInv; cdec hsub hInv; crexit hInv
                              · rw [ite_eq_right hfl0] at hInv; sym => fsteps; ftactic =>
                                  have hm4 := hInv _ (by assumption); clear hmfl hInv
                                  cdec hsub hm4; cdec hsub hm4; sym => fsteps; ftactic =>
                                    cdec hsub hm4
                                    exact ih (n, rawU) _ (Nat.lt_succ_self n) hm4
                      · simp only [↓reduceIte] at hInv; sym => fsteps; ftactic =>
                          cstep1 hsub hInv ins; by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2] at hInv; subst hi2; sym => fsteps; ftactic =>
                              cstep0 hsub hInv; rcases hInv with ⟨e2, Re2, hme2, hInv⟩
                              by_cases he2 : e2 ≠ 0#32
                              · rw [ite_eq_left he2] at hInv; sym => fsteps; ftactic =>
                                  clear hme2; cdec hsub hInv; cdec hsub hInv; cdec hsub hInv
                                  crexit hInv
                              · rw [ite_eq_right he2] at hInv; cnot he2; sym => fsteps; ftactic =>
                                  clear hme2; cdec hsub hInv; cdec hsub hInv; cdec hsub hInv
                                  crexit hInv
                          · rw [ite_eq_right hi2] at hInv; sym => fsteps; ftactic =>
                              cdec hsub hInv; cdec hsub hInv; crexit hInv
              · intro Jg hJg; rcases hrl with ⟨err, Re, hme, hrl⟩
                by_cases herr : err ≠ 0#32
                · rw [ite_eq_left herr] at hrl; sym => fsteps; ftactic => exact ⟨rfl, hrl⟩
                rw [ite_eq_right herr] at hrl; cnot herr
                rcases hrl with ⟨rd, maxRd, fuel, Rr, hmr, hrl⟩
                cases hult : rd.ult maxRd
                · simp only [hult, ↓reduceIte] at hrl; sym => fsteps; ftactic =>
                    clear hme hmr; cstep0 hsub hrl; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, hrl⟩
                · simp only [hult, Bool.true_eq_false, ↓reduceIte] at hrl
                  by_cases hfl0 : fuel = 0#64
                  · rw [ite_eq_left hfl0] at hrl; subst hfl0; sym => fsteps; ftactic =>
                      clear hme hmr; cstep0 hsub hrl; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, hrl⟩
                  · rw [ite_eq_right hfl0] at hrl; sym => fsteps; ftactic =>
                      clear hme; refine ⟨rfl, hrl _ (by framecalc)⟩
            · intro Jl hJl; rcases ha with ⟨hooks, Rhk, hmhk, ha⟩
              by_cases hhk : hooks ≠ 0#64
              · rw [ite_eq_left hhk] at ha; sym => fsteps; ftactic =>
                  clear hmhk; cstep1 hsub ha rawA; rcases ha with ⟨eA, ReA, hmeA, ha⟩
                  by_cases heA : eA ≠ 0#32
                  · rw [ite_eq_left heA] at ha; by_cases hrA : rawA ≠ 0#64
                    · rw [ite_eq_left hrA] at ha; sym => fsteps; ftactic =>
                        clear hmeA; cdec hsub ha; rcases ha with ⟨eA2, ReA2, hmeA2, ha⟩
                        sym => fsteps
                    · rw [ite_eq_right hrA] at ha; cnot hrA; sym => fsteps
                  rw [ite_eq_right heA] at ha; cnot heA; by_cases hrA : rawA = 0#64
                  · rw [ite_eq_left hrA] at ha; subst hrA; sym => fsteps; ftactic =>
                      clear hmeA; exact ha
                  · rw [ite_eq_right hrA] at ha; sym => fsteps; ftactic =>
                      clear hmeA; cstep1 hsub ha ins; by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2] at ha; subst hi2; sym => fsteps; ftactic =>
                          cstep0 hsub ha; rcases ha with ⟨e2, Re2, hme2, ha⟩
                          by_cases he2 : e2 ≠ 0#32
                          · rw [ite_eq_left he2] at ha; sym => fsteps; ftactic =>
                              clear hme2; cdec hsub ha; sym => fsteps
                          · rw [ite_eq_right he2] at ha; cnot he2; sym => fsteps; ftactic =>
                              clear hme2; cdec hsub ha; sym => fsteps
                      · rw [ite_eq_right hi2] at ha; sym => fsteps
              · rw [ite_eq_right hhk] at ha; cnot hhk; sym => fsteps; ftactic =>
                  clear hmhk; exact ha
      · intro Ja hJa; by_cases hfv : tag = 1#32
        · rw [ite_eq_left hfv] at h; subst hfv; sym => fsteps; ftactic =>
            cstep1 hsub h il; by_cases hil : il = 0#32
            · rw [ite_eq_left hil] at h; subst hil; sym => fsteps; ftactic =>
                cstep0 hsub h; sym => fsteps
            · rw [ite_eq_right hil] at h; sym => fsteps; ftactic => exact h
        · rw [ite_eq_right hfv] at h; sym => fsteps; ftactic => exact h

-- Thin `extern "C"` wrapper WP proofs for `Whnf.lean` (`10` fns)

theorem lk_tc_ensure_sort_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsureSortCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_ensure_sort_core.body xs m Q X := by
  dsimp [lk_tc_ensure_sort_core]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_sort_core_body; dsimp only [lkTcEnsureSortCoreSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_ensure_pi_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsurePiCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_ensure_pi_core.body xs m Q X := by
  dsimp [lk_tc_ensure_pi_core]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_pi_core_body; dsimp only [lkTcEnsurePiCoreSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_ensure_sort_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsureSortSpec Γc xs m Q X → Func.wp Γ lk_tc_ensure_sort.body xs m Q X := by
  dsimp [lk_tc_ensure_sort]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_sort_body; dsimp only [lkTcEnsureSortSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_ensure_pi_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsurePiSpec Γc xs m Q X → Func.wp Γ lk_tc_ensure_pi.body xs m Q X := by
  dsimp [lk_tc_ensure_pi]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_pi_body; dsimp only [lkTcEnsurePiSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_ensure_type_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsureTypeSpec Γc xs m Q X → Func.wp Γ lk_tc_ensure_type.body xs m Q X := by
  dsimp [lk_tc_ensure_type]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_type_body; dsimp only [lkTcEnsureTypeSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_is_prop_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsPropSpec Γc xs m Q X → Func.wp Γ lk_tc_is_prop.body xs m Q X := by
  dsimp [lk_tc_is_prop]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_prop_body; dsimp only [lkTcIsPropSpec, cWrapExpB] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases v <;> (sym => fsteps)

theorem lk_tc_whnf_fvar_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfFvarSpec Γc xs m Q X → Func.wp Γ lk_tc_whnf_fvar.body xs m Q X := by
  dsimp [lk_tc_whnf_fvar]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_fvar_body; dsimp only [lkTcWhnfFvarSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_reduce_proj_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcReduceProjSpec Γc xs m Q X → Func.wp Γ lk_tc_reduce_proj.body xs m Q X := by
  dsimp [lk_tc_reduce_proj]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_reduce_proj_body; dsimp only [lkTcReduceProjSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_whnf_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfCoreSpec Γc xs m Q X → Func.wp Γ lk_tc_whnf_core.body xs m Q X := by
  dsimp [lk_tc_whnf_core]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_core_body; dsimp only [lkTcWhnfCoreSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_whnf_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfSpec Γc xs m Q X → Func.wp Γ lk_tc_whnf.body xs m Q X := by
  dsimp [lk_tc_whnf]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_body; dsimp only [lkTcWhnfSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

/-! ## 3. `Infer.lean` FrameCalc WP Specs & Proofs (`6` `c0++1` + `6` `extern "C"` = `12` fns) -/

@[expose] def leanTcInferFvarSpec (Γc : Env) : Spec t3 tExpE :=
  fun (_rt, tc, e, ()) m Q _ =>
    cCall1 Γc "lk_lctx_find_decl_fvar" t2 i64 (tc + 8#64, e, ()) (fun d m1 =>
      if d = 0#64 then mTcFail Γc tc 13#32 e 0#64 0#64 (fun ec m' => Q (false, 0#64, ec, ()) m') m1
      else cGet Γc d 3#32 (fun ty => cInc Γc ty (fun m' => Q (true, ty, 0#32, ()) m')) m1) m

@[expose] def leanTcInferLitSpec (Γc : Env) : Spec t3 tExpE :=
  fun (rt, tc, e, ()) m Q _ =>
    let mkTy (lit : BitVec 64) (m2 : Mem 64) : Prop :=
      cCall1 Γc "lk_lit_type" t2 i64 (rt, lit, ()) (fun ty =>
        mAdoptExpr Γc tc ty (fun ec m' => Q (false, 0#64, ec, ()) m')
          (fun v m' => Q (true, v, 0#32, ()) m')) m2
    cGet Γc e 0#32 (fun lit =>
    cTag Γc lit (fun t m1 =>
      if t = 0#32 then
        cGet Γc lit 0#32 (fun nv =>
        cCall1 Γc "lk_nat_size_in_bytes" t1 i64 (nv, ()) (fun nb =>
        cCall1 Γc "lk_tc_check_nat_size" t2 i32 (tc, nb, ()) (fun ok m2 =>
          if ok = 0#32 then
            mTcErrCode Γc tc 16#32 (fun ec m' => Q (false, 0#64, ec, ()) m') m2
          else mkTy lit m2))) m1
      else mkTy lit m1)) m

/-- Level-list checking loop of `lean__tc_infer_constant`. -/
@[expose] def leanTcCheckLevelsLoop (Γc : Env) (tc : BitVec 64) (onOk : Mem 64 → Prop)
    (Q : Post tExpE) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cur, m =>
    if cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 then
      cCall1 Γc "lk_list_head" t1 i64 (cur, ()) (fun hd =>
      cCall1 Γc "lk_tc_check_level" t2 i32 (tc, hd, ()) (fun ok m1 =>
        if ok = 0#32 then mTcErrCode Γc tc 13#32 (fun ec m' => Q (false, 0#64, ec, ()) m') m1
        else cCall1 Γc "lk_list_tail" t1 i64 (cur, ())
          (fun tl => leanTcCheckLevelsLoop Γc tc onOk Q n tl) m1)) m
    else onOk m

/-- Continuation of `lean__tc_infer_constant` after `tc_find_cinfo` returns `ci`. -/
@[expose] def leanTcInferConstAfterCi (Γc : Env) (rt tc pool e nm ls ci : BitVec 64)
    (io : Bool) (Q : Post tExpE) (m1 : Mem 64) : Prop :=
  if ci = 0#64 then mTcFail Γc tc 1#32 e 0#64 nm (fun ec m' => Q (false, 0#64, ec, ()) m') m1
  else cCall1 Γc "lk_cinfo_lparams" t1 i64 (ci, ()) (fun ps =>
    cCall1 Γc "lk_list_length" t1 i64 (ps, ()) (fun np =>
    cCall1 Γc "lk_list_length" t1 i64 (ls, ()) (fun nl m2 =>
      if np ≠ nl then mTcFail Γc tc 13#32 e 0#64 nm (fun ec m' => Q (false, 0#64, ec, ()) m') m2
      else
        let instTy (m3 : Mem 64) : Prop :=
          cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
          cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, ps, ls, ()) (fun res =>
            mAdoptExpr Γc tc res (fun ec m' => Q (false, 0#64, ec, ()) m')
              (fun v m' => Q (true, v, 0#32, ()) m'))) m3
        if io = false then
          let checkPartial (m3 : Mem 64) : Prop :=
            let runLvls (m4 : Mem 64) : Prop :=
              ∃ n : Nat, leanTcCheckLevelsLoop Γc tc instTy Q n ls m4
            cCall1 Γc "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m4 =>
              if isd ≠ 0#32 then
                cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                cCall1 Γc "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m5 =>
                  if dsf = 2#32 then
                    mRd32 (tc + 32#64) (fun ds m6 =>
                      if ds = 1#32 then
                        mTcFail Γc tc 13#32 e 0#64 nm (fun ec m' => Q (false, 0#64, ec, ()) m') m6
                      else runLvls m6) m5
                  else runLvls m5)) m4
              else runLvls m4) m3
          cCall1 Γc "lk_cinfo_is_unsafe" t1 i32 (ci, ()) (fun isu m3 =>
            if isu ≠ 0#32 then
              mRd32 (tc + 32#64) (fun ds m4 =>
                if ds ≠ 0#32 then
                  mTcFail Γc tc 13#32 e 0#64 nm (fun ec m' => Q (false, 0#64, ec, ()) m') m4
                else checkPartial m4) m3
            else checkPartial m3) m2
        else instTy m2))) m1

@[expose] def leanTcInferConstantSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e, io, ()) m Q _ =>
    mTcStPool tc (fun _ pool =>
    cGet Γc e 0#32 (fun nm =>
    cGet Γc e 1#32 (fun ls =>
    mRd64 tc (fun st2 => mRd64 (st2 + 16#64) (fun env m0 =>
      if env ≠ 0#64 then
        mRd64 st2 (fun rt2 => mRd64 (st2 + 8#64) (fun pool2 =>
          cCall1 Γc "lk_env_find_rt" t4 i64 (rt2, pool2, env, nm, ())
            (fun ci => leanTcInferConstAfterCi Γc rt tc pool e nm ls ci io Q))) m0
      else leanTcInferConstAfterCi Γc rt tc pool e nm ls 0#64 io Q m0))))) m

/-- Cache + 11-way tag dispatch body of `lean__tc_infer_type_core`. -/
@[expose] def leanTcInferCoreCache (Γc : Env) (rt tc pool cache e : BitVec 64) (io : Bool)
    (Q : Post tExpE) (m2 : Mem 64) : Prop :=
  let onErr (ec : BitVec 32) (m' : Mem 64) : Prop :=
    scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'') m'
  let onErrR (ec : BitVec 32) (m' : Mem 64) : Prop :=
    cDec Γc rt 1#64 (onErr ec) m'
  let afterR (r : BitVec 64) (m4 : Mem 64) : Prop :=
    cCall1 Γc "lk_expr_map_insert" t5 i32 (rt, pool, cache, e, r, ()) (fun ins m5 =>
      if ins = 2#32 then
        mTcFailOom Γc tc (fun ec => cDec Γc rt r (onErr ec)) m5
      else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m4
  let afterT (res : Tup Val tExpE) (m4 : Mem 64) : Prop :=
    let (ok, t, err, ()) := res
    if ok = false then onErrR err m4
    else cDec Γc rt 1#64 (afterR t) m4
  cCall1 Γc "lk_expr_map_find" t4 i64 (rt, pool, cache, e, ()) (fun hit m3 =>
    if hit = 2#64 then mTcFailOom Γc tc onErr m3
    else if hit ≠ 0#64 then
      cInc Γc hit (scopedRecDepthExit tc (fun m'' => Q (true, hit, 0#32, ()) m'')) m3
    else cTag Γc e (fun tag m4 =>
      if tag = 9#32 then cCall Γc "lean__tc_infer_lit" t3 tExpE (rt, tc, e, ()) afterT m4
      else if tag = 10#32 then
        cGet Γc e 1#32 (fun ch =>
          cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, ch, io, ()) afterT) m4
      else if tag = 11#32 then
        cCall Γc "lean__tc_infer_proj" t3b tExpE (rt, tc, e, io, ()) afterT m4
      else if tag = 1#32 then cCall Γc "lean__tc_infer_fvar" t3 tExpE (rt, tc, e, ()) afterT m4
      else if tag = 2#32 ∨ tag = 0#32 then mTcFail Γc tc 13#32 e 0#64 0#64 onErrR m4
      else if tag = 3#32 then
        cGet Γc e 0#32 (fun u m5 =>
          let mkSort (m6 : Mem 64) : Prop :=
            cInc Γc u (
            cCall1 Γc "lk_level_mk_succ" t2 i64 (rt, u, ()) (fun su =>
              mAdoptExpr Γc tc su onErrR (fun suOk =>
                cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, suOk, ()) (fun tRaw =>
                  mAdoptExpr Γc tc tRaw (fun ec => cDec Γc rt 1#64 (onErrR ec))
                    (fun tOk => cDec Γc rt 1#64 (cDec Γc rt 1#64 (afterR tOk)))))))
              m6
          if io = false then
            cCall1 Γc "lk_tc_check_level" t2 i32 (tc, u, ()) (fun ok m6 =>
              if ok = 0#32 then mTcErrCode Γc tc 13#32 onErrR m6 else mkSort m6) m5
          else mkSort m5) m4
      else if tag = 4#32 then
        cCall Γc "lean__tc_infer_constant" t3b tExpE (rt, tc, e, io, ()) afterT m4
      else if tag = 6#32 then
        cCall Γc "lean__tc_infer_lambda" t3b tExpE (rt, tc, e, io, ()) afterT m4
      else if tag = 7#32 then
        cCall Γc "lean__tc_infer_pi" t3b tExpE (rt, tc, e, io, ()) afterT m4
      else if tag = 5#32 then
        cCall Γc "lean__tc_infer_app" t3b tExpE (rt, tc, e, io, ()) afterT m4
      else if tag = 8#32 then
        cCall Γc "lean__tc_infer_let" t3b tExpE (rt, tc, e, io, ()) afterT m4
      else mTcFail Γc tc 13#32 e 0#64 0#64 onErrR m4) m3) m2

@[expose] def leanTcInferTypeCoreSpec (Γc : Env) : Spec t3b tExpE :=
  fun (rt, tc, e, io, ()) m Q _ =>
    cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (e, ()) (fun hlb m1 =>
      if hlb ≠ 0#32 then
        mTcFail Γc tc 13#32 e 0#64 0#64 (fun ec m' => Q (false, 0#64, ec, ()) m') m1
      else scopedRecDepthEnter Γc tc
        (mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m')) (
          cCall0 Γc "lk_tc_sync_env" t1 (tc, ()) (
          mTcStPool tc (fun st pool =>
            leanTcInferCoreCache Γc rt tc pool
              (if io = true then st + 64#64 else st + 40#64) e io Q))) m1) m

@[expose] def leanTcInferSpec (Γc : Env) : Spec t3 tExpE :=
  fun (rt, tc, e, ()) m Q _ =>
    cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e, true, ()) Q m

@[expose] def leanTcCheckSpec (Γc : Env) : Spec t4 tExpE :=
  fun (rt, tc, e, lparams, ()) m Q _ =>
    mUpd64 (tc + 40#64) (fun _ => lparams) (fun prevLp =>
    cCall Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e, false, ()) (fun res =>
    mWr64 (tc + 40#64) prevLp (fun m' => Q res m'))) m

/-- Thin `extern "C"` wrapper specs for `Infer.lean`. -/
@[expose] def lkTcInferFvarSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpE Γc "lean__tc_infer_fvar" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcInferLitSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpE Γc "lean__tc_infer_lit" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcInferConstantSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_constant" t3b tc (fun rt => (rt, tc, e, decide (io ≠ 0#32), ()))
@[expose] def lkTcInferTypeCoreSpec (Γc : Env) : Spec t2i [i64] :=
  fun (tc, e, io, ()) =>
    cWrapExpE Γc "lean__tc_infer_type_core" t3b tc (fun rt => (rt, tc, e, decide (io ≠ 0#32), ()))
@[expose] def lkTcInferSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpE Γc "lean__tc_infer" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcCheckSpec (Γc : Env) : Spec t3 [i64] :=
  fun (tc, e, lp, ()) => cWrapExpE Γc "lean__tc_check" t4 tc (fun rt => (rt, tc, e, lp, ()))

theorem lean__tc_infer_fvar_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferFvarSpec Γc xs m Q X →
      Func.wp Γ lean__tc_infer_fvar.body xs m Q X := by
  dsimp [lean__tc_infer_fvar]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_fvar_body; dsimp only [leanTcInferFvarSpec] at h
  sym => fsteps; ftactic =>
    cstep1 hsub h d; by_cases hd : d = 0#64
    · rw [ite_eq_left hd] at h; subst hd; sym => fsteps; ftactic =>
        cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
    · rw [ite_eq_right hd] at h; sym => fsteps; ftactic =>
        cstep1 hsub h ty; cstep0 hsub h; sym => fsteps

theorem lean__tc_infer_lit_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferLitSpec Γc xs m Q X →
      Func.wp Γ lean__tc_infer_lit.body xs m Q X := by
  dsimp [lean__tc_infer_lit]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_lit_body; dsimp only [leanTcInferLitSpec] at h
  cstep1 hsub h lit
  refine wp_join_group (fun () m2 =>
    cCall1 Γc "lk_lit_type" t2 i64 (rt, lit, ()) (fun ty =>
      mAdoptExpr Γc tc ty (fun ec m' => Q (false, 0#64, ec, ()) m')
        (fun v m' => Q (true, v, 0#32, ()) m')) m2) ?_ ?_
  · rintro _ ⟨⟩ m2 hm2; dsimp only [Blocks.get] at hm2 ⊢
    cstep1 hsub hm2 ty; dsimp only [mAdoptExpr] at hm2; by_cases hty : ty = 0#64
    · rw [ite_eq_left hty] at hm2; subst hty; sym => fsteps; ftactic =>
        cstep0 hsub hm2; rcases hm2 with ⟨e2, Re2, hme2, hm2⟩
        by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at hm2; sym => fsteps
        · rw [ite_eq_right he2] at hm2; cnot he2; sym => fsteps
    · rw [ite_eq_right hty] at hm2; sym => fsteps
  · intro J hJ; cstep1 hsub h t; by_cases ht : t = 0#32
    · rw [ite_eq_left ht] at h; subst ht; sym => fsteps; ftactic =>
        cstep1 hsub h nv; cstep1 hsub h nb; cstep1 hsub h ok; by_cases hok : ok = 0#32
        · rw [ite_eq_left hok] at h; subst hok; rcases h with ⟨e1, Re1, hme1, h⟩
          by_cases he1 : e1 ≠ 0#32
          · rw [ite_eq_left he1] at h; sym => fsteps
          · rw [ite_eq_right he1] at h; cnot he1; sym => fsteps; ftactic =>
              clear hme1; cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
              by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at h; sym => fsteps
              · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
        · rw [ite_eq_right hok] at h; sym => fsteps; ftactic => exact h
    · rw [ite_eq_right ht] at h; sym => fsteps; ftactic => exact h

theorem lean__tc_infer_constant_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferConstantSpec Γc xs m Q X →
      Func.wp Γ lean__tc_infer_constant.body xs m Q X := by
  dsimp [lean__tc_infer_constant]; rintro ⟨rt, tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_constant_body; dsimp only [leanTcInferConstantSpec] at h
  rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h nm; cstep1 hsub h ls
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (ci, ()) m1 =>
        leanTcInferConstAfterCi Γc rt tc pool e nm ls ci io Q m1) ?_ ?_
      · rintro _ ⟨ci, ⟨⟩⟩ m1 hci; dsimp only [Blocks.get, leanTcInferConstAfterCi] at hci ⊢
        by_cases hci0 : ci = 0#64
        · rw [ite_eq_left hci0] at hci; subst hci0; sym => fsteps; ftactic =>
            cstep0 hsub hci; rcases hci with ⟨e2, Re2, hme2, hci⟩
            by_cases he2 : e2 ≠ 0#32
            · rw [ite_eq_left he2] at hci; sym => fsteps
            · rw [ite_eq_right he2] at hci; cnot he2; sym => fsteps
        rw [ite_eq_right hci0] at hci; sym => fsteps; ftactic =>
          cstep1 hsub hci ps; cstep1 hsub hci np; cstep1 hsub hci nl
          by_cases hlen : np ≠ nl
          · rw [ite_eq_left hlen] at hci; sym => fsteps; ftactic =>
              cstep0 hsub hci; rcases hci with ⟨e2, Re2, hme2, hci⟩
              by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at hci; sym => fsteps
              · rw [ite_eq_right he2] at hci; cnot he2; sym => fsteps
          rw [ite_eq_right hlen] at hci; cnot hlen; sym => fsteps_nogrp; ftactic =>
            let Pinst (m3 : Mem 64) : Prop :=
              cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
              cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, ps, ls, ()) (fun res =>
                mAdoptExpr Γc tc res (fun ec m' => Q (false, 0#64, ec, ()) m')
                  (fun v m' => Q (true, v, 0#32, ()) m'))) m3
            refine wp_join_group (fun () m3 => Pinst m3) ?_ ?_
            · rintro _ ⟨⟩ m3 hi; dsimp only [Blocks.get, Pinst] at hi ⊢
              cstep1 hsub hi cty; cstep1 hsub hi res; dsimp only [mAdoptExpr] at hi
              by_cases hr0 : res = 0#64
              · rw [ite_eq_left hr0] at hi; subst hr0; sym => fsteps; ftactic =>
                  cstep0 hsub hi; rcases hi with ⟨e2, Re2, hme2, hi⟩
                  by_cases he2 : e2 ≠ 0#32
                  · rw [ite_eq_left he2] at hi; sym => fsteps
                  · rw [ite_eq_right he2] at hi; cnot he2; sym => fsteps
              · rw [ite_eq_right hr0] at hi; sym => fsteps
            · intro Jinst hJinst; cases io
              · simp only [↓reduceIte] at hci; sym => fsteps_nogrp; ftactic =>
                  let Ppart (m3 : Mem 64) : Prop :=
                    let runLvls (m4 : Mem 64) : Prop :=
                      ∃ n : Nat, leanTcCheckLevelsLoop Γc tc Pinst Q n ls m4
                    cCall1 Γc "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m4 =>
                      if isd ≠ 0#32 then cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                        cCall1 Γc "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m5 =>
                          if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m6 =>
                            if ds = 1#32 then
                              mTcFail Γc tc 13#32 e 0#64 nm
                                (fun ec m' => Q (false, 0#64, ec, ()) m')
                                m6
                            else runLvls m6) m5 else runLvls m5)) m4 else runLvls m4) m3
                  refine wp_join_group (fun () m3 => Ppart m3) ?_ ?_
                  · rintro _ ⟨⟩ m3 hp; dsimp only [Blocks.get, Ppart] at hp ⊢
                    refine wp_join_group (fun () m4 =>
                      ∃ n : Nat, leanTcCheckLevelsLoop Γc tc Pinst Q n ls m4) ?_ ?_
                    · rintro _ ⟨⟩ m4 ⟨n0, hn0⟩
                      refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
                        (fun s => (s.2, ())) (fun s => s.1)
                        (fun s ml => leanTcCheckLevelsLoop Γc tc Pinst Q s.1 s.2 ml)
                        (fun L hL => hL (n0, ls) _ hn0) ?_
                      rintro L ⟨n, cur⟩ ml hInv ih; dsimp only [Blocks.get]
                      cases n with | zero => exact hInv.elim | succ n =>
                      dsimp only [leanTcCheckLevelsLoop] at hInv
                      by_cases hcn : cur ≠ 0#64
                      · by_cases hsc : (cur &&& 1#64) = 0#64
                        · rw [ite_eq_left ⟨hcn, hsc⟩] at hInv; sym => fsteps; ftactic =>
                            cstep1 hsub hInv hd; cstep1 hsub hInv ok; by_cases hok : ok = 0#32
                            · rw [ite_eq_left hok] at hInv; subst hok
                              rcases hInv with ⟨e1, Re1, hme1, hInv⟩; by_cases he1 : e1 ≠ 0#32
                              · rw [ite_eq_left he1] at hInv; sym => fsteps
                              · rw [ite_eq_right he1] at hInv; cnot he1; sym => fsteps; ftactic =>
                                  clear hme1; cstep0 hsub hInv
                                  rcases hInv with ⟨e2, Re2, hme2, hInv⟩; by_cases he2 : e2 ≠ 0#32
                                  · rw [ite_eq_left he2] at hInv; sym => fsteps
                                  · rw [ite_eq_right he2] at hInv; cnot he2; sym => fsteps
                            · rw [ite_eq_right hok] at hInv; sym => fsteps; ftactic =>
                                cstep1 hsub hInv tl; exact ih (n, tl) _ (Nat.lt_succ_self n) hInv
                        · rw [ite_eq_right (fun hc => hsc hc.2)] at hInv; sym => fsteps
                      · rw [ite_eq_right (fun hc => hcn hc.1)] at hInv; cnot hcn; sym => fsteps
                    · intro Jlvl hJlvl; cstep1 hsub hp isd; by_cases hisd : isd ≠ 0#32
                      · rw [ite_eq_left hisd] at hp; sym => fsteps; ftactic =>
                          cstep1 hsub hp dv; cstep1 hsub hp dsf; by_cases hdsf : dsf = 2#32
                          · rw [ite_eq_left hdsf] at hp; subst hdsf
                            rcases hp with ⟨ds, Rds, hmds, hp⟩; by_cases hds1 : ds = 1#32
                            · rw [ite_eq_left hds1] at hp; subst hds1; sym => fsteps; ftactic =>
                                clear hmds; cstep0 hsub hp; rcases hp with ⟨e2, Re2, hme2, hp⟩
                                by_cases he2 : e2 ≠ 0#32
                                · rw [ite_eq_left he2] at hp; sym => fsteps
                                · rw [ite_eq_right he2] at hp; cnot he2; sym => fsteps
                            · rw [ite_eq_right hds1] at hp; sym => fsteps; ftactic =>
                                clear hmds; exact hp
                          · rw [ite_eq_right hdsf] at hp; sym => fsteps; ftactic => exact hp
                      · rw [ite_eq_right hisd] at hp; cnot hisd; sym => fsteps; ftactic => exact hp
                  · intro Jp hJp; cstep1 hsub hci isu; by_cases hisu : isu ≠ 0#32
                    · rw [ite_eq_left hisu] at hci; rcases hci with ⟨ds, Rds, hmds, hci⟩
                      by_cases hds0 : ds ≠ 0#32
                      · rw [ite_eq_left hds0] at hci; sym => fsteps; ftactic =>
                          clear hmds; cstep0 hsub hci; rcases hci with ⟨e2, Re2, hme2, hci⟩
                          by_cases he2 : e2 ≠ 0#32
                          · rw [ite_eq_left he2] at hci; sym => fsteps
                          · rw [ite_eq_right he2] at hci; cnot he2; sym => fsteps
                      · rw [ite_eq_right hds0] at hci; cnot hds0
                        sym => fsteps; ftactic => clear hmds; exact hci
                    · rw [ite_eq_right hisu] at hci; cnot hisu; sym => fsteps; ftactic => exact hci
              · simp only [Bool.true_eq_false, ↓reduceIte] at hci; sym => fsteps; ftactic =>
                  exact hci
      · intro J hJ; rcases h with ⟨st2, R3, hm3, env, R4, hm4, h⟩
        by_cases henv : env ≠ 0#64
        · rw [ite_eq_left henv] at h; sym => fsteps; ftactic =>
            clear hm4; rcases h with ⟨rt2, Rrt, hmrt, pool2, R5, hm5, h⟩; dsimp only at h
            sym => fsteps; ftactic => clear hm3 hmrt hm5; cstep1 hsub h ci; exact hJ (ci, ()) _ h
        · rw [ite_eq_right henv] at h; cnot henv; sym => fsteps; ftactic =>
            clear hm3 hm4; exact h

theorem lean__tc_infer_type_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferTypeCoreSpec Γc xs m Q X →
      Func.wp Γ lean__tc_infer_type_core.body xs m Q X := by
  dsimp [lean__tc_infer_type_core]; rintro ⟨rt, tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_type_core_body; dsimp only [leanTcInferTypeCoreSpec] at h
  cstep1 hsub h hlb; by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0] at h; sym => fsteps; ftactic =>
      cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩
      by_cases he2 : e2 ≠ 0#32
      · rw [ite_eq_left he2] at h; sym => fsteps
      · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
  rw [ite_eq_right hlb0] at h; cnot hlb0; sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun p m1 =>
      tc = p.1 ∧ (if p.2.1 = 0#32 then
        mTcErrCode Γc tc 14#32 (fun ec m' => Q (false, 0#64, ec, ()) m') m1
      else cCall0 Γc "lk_tc_sync_env" t1 (tc, ()) (
        mTcStPool tc (fun st pool =>
          leanTcInferCoreCache Γc rt tc pool
            (if io = true then st + 64#64 else st + 40#64) e io Q)) m1)) ?_ ?_
    · rintro _ ⟨_, ok, pad, ⟨⟩⟩ m1 ⟨rfl, hg⟩; dsimp only [Blocks.get] at hg ⊢
      by_cases hok0 : ok = 0#32
      · rw [ite_eq_left hok0] at hg; subst hok0; rcases hg with ⟨e1, Re1, hme1, hg⟩
        by_cases he1 : e1 ≠ 0#32
        · rw [ite_eq_left he1] at hg; sym => fsteps
        · rw [ite_eq_right he1] at hg; cnot he1; sym => fsteps; ftactic =>
            clear hme1; cstep0 hsub hg; rcases hg with ⟨e2, Re2, hme2, hg⟩
            by_cases he2 : e2 ≠ 0#32
            · rw [ite_eq_left he2] at hg; sym => fsteps
            · rw [ite_eq_right he2] at hg; cnot he2; sym => fsteps
      rw [ite_eq_right hok0] at hg; sym => fsteps; ftactic =>
        cstep0 hsub hg; rcases hg with ⟨st, R1, hm1, pool, R2, hm2, hg⟩
        sym => fsteps_nogrp; ftactic =>
          clear hm1 hm2
          refine wp_join_group (fun (cache, ()) m2 =>
            leanTcInferCoreCache Γc rt tc pool cache e io Q m2) ?_ ?_
          · rintro _ ⟨cache, ⟨⟩⟩ m2 hpc; dsimp only [Blocks.get, leanTcInferCoreCache] at hpc ⊢
            cstep1 hsub hpc hit; by_cases hoom : hit = 2#64
            · rw [ite_eq_left hoom] at hpc; subst hoom; sym => fsteps; ftactic =>
                cstep0 hsub hpc; rcases hpc with ⟨e2, Re2, hme2, hpc⟩
                by_cases he2 : e2 ≠ 0#32
                · rw [ite_eq_left he2] at hpc; sym => fsteps; ftactic => clear hme2; crexit hpc
                · rw [ite_eq_right he2] at hpc; cnot he2; sym => fsteps; ftactic =>
                    clear hme2; crexit hpc
            rw [ite_eq_right hoom] at hpc; by_cases hhit : hit ≠ 0#64
            · rw [ite_eq_left hhit] at hpc; sym => fsteps; ftactic => cstep0 hsub hpc; crexit hpc
            rw [ite_eq_right hhit] at hpc; cnot hhit; sym => fsteps; ftactic =>
              cstep1 hsub hpc tag
              refine wp_join_group (fun (r, ()) m4 =>
                cCall1 Γc "lk_expr_map_insert" t5 i32 (rt, pool, cache, e, r, ()) (fun ins m5 =>
                  if ins = 2#32 then mTcFailOom Γc tc (fun ec => cDec Γc rt r
                    (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                  else scopedRecDepthExit tc (fun m'' => Q (true, r, 0#32, ()) m'') m5) m4) ?_ ?_
              · rintro _ ⟨r, ⟨⟩⟩ m4 hr; dsimp only [Blocks.get] at hr ⊢
                cstep1 hsub hr ins; by_cases hi2 : ins = 2#32
                · rw [ite_eq_left hi2] at hr; subst hi2; sym => fsteps; ftactic =>
                    cstep0 hsub hr; rcases hr with ⟨e2, Re2, hme2, hr⟩
                    by_cases he2 : e2 ≠ 0#32
                    · rw [ite_eq_left he2] at hr; sym => fsteps; ftactic =>
                        clear hme2; cdec hsub hr; crexit hr
                    · rw [ite_eq_right he2] at hr; cnot he2; sym => fsteps; ftactic =>
                        clear hme2; cdec hsub hr; crexit hr
                · rw [ite_eq_right hi2] at hr; sym => fsteps; ftactic => crexit hr
              · intro Jr hJr
                by_cases h9 : tag = 9#32
                · rw [ite_eq_left h9] at hpc; subst h9; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h9] at hpc
                by_cases h10 : tag = 10#32
                · rw [ite_eq_left h10] at hpc; subst h10; sym => fsteps; ftactic =>
                    cstep1 hsub hpc ch; cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h10] at hpc
                by_cases h11 : tag = 11#32
                · rw [ite_eq_left h11] at hpc; subst h11; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h11] at hpc
                by_cases h1 : tag = 1#32
                · rw [ite_eq_left h1] at hpc; subst h1; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h1] at hpc
                by_cases h20 : tag = 2#32 ∨ tag = 0#32
                · rw [ite_eq_left h20] at hpc
                  rcases h20 with rfl | rfl <;> (sym => fsteps; ftactic =>
                    cstep0 hsub hpc; rcases hpc with ⟨e2, Re2, hme2, hpc⟩
                    by_cases he2 : e2 ≠ 0#32
                    · rw [ite_eq_left he2] at hpc; sym => fsteps; ftactic =>
                        clear hme2; cdec hsub hpc; crexit hpc
                    · rw [ite_eq_right he2] at hpc; cnot he2; sym => fsteps; ftactic =>
                        clear hme2; cdec hsub hpc; crexit hpc)
                rw [ite_eq_right h20] at hpc
                have h2 : tag ≠ 2#32 := fun hx => h20 (Or.inl hx)
                have h0 : tag ≠ 0#32 := fun hx => h20 (Or.inr hx)
                by_cases h3 : tag = 3#32
                · rw [ite_eq_left h3] at hpc; subst h3; sym => fsteps; ftactic =>
                    cstep1 hsub hpc u
                    refine wp_join_group (fun () m6 =>
                      cInc Γc u (cCall1 Γc "lk_level_mk_succ" t2 i64 (rt, u, ()) (fun su =>
                        mAdoptExpr Γc tc su (fun ec => cDec Γc rt 1#64
                          (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m'')))
                          (fun suOk => cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, suOk, ())
                            (fun tRaw =>
                            mAdoptExpr Γc tc tRaw (fun ec => cDec Γc rt 1#64 (cDec Γc rt 1#64
                              (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))))
                              (fun tOk => cDec Γc rt 1#64 (cDec Γc rt 1#64
                                (fun m4 => cCall1 Γc "lk_expr_map_insert" t5 i32
                                  (rt, pool, cache, e, tOk, ()) (fun ins m5 =>
                                    if ins = 2#32 then mTcFailOom Γc tc (fun ec => cDec Γc rt tOk
                                      (scopedRecDepthExit tc
                                        (fun m'' => Q (false, 0#64, ec, ()) m''))) m5
                                    else scopedRecDepthExit tc
                                      (fun m'' => Q (true, tOk, 0#32, ()) m'') m5) m4))))))) m6)
                      ?_ ?_
                    · rintro _ ⟨⟩ m6 hs; dsimp only [Blocks.get] at hs ⊢
                      cstep0 hsub hs; cstep1 hsub hs su; dsimp only [mAdoptExpr] at hs
                      by_cases hsu : su = 0#64
                      · rw [ite_eq_left hsu] at hs; subst hsu; sym => fsteps; ftactic =>
                          cstep0 hsub hs; rcases hs with ⟨e2, Re2, hme2, hs⟩
                          by_cases he2 : e2 ≠ 0#32
                          · rw [ite_eq_left he2] at hs; sym => fsteps; ftactic =>
                              clear hme2; cdec hsub hs; crexit hs
                          · rw [ite_eq_right he2] at hs; cnot he2; sym => fsteps; ftactic =>
                              clear hme2; cdec hsub hs; crexit hs
                      rw [ite_eq_right hsu] at hs; sym => fsteps; ftactic =>
                        cstep1 hsub hs tRaw; dsimp only [mAdoptExpr] at hs
                        by_cases ht0 : tRaw = 0#64
                        · rw [ite_eq_left ht0] at hs; subst ht0; sym => fsteps; ftactic =>
                            cstep0 hsub hs; rcases hs with ⟨e2, Re2, hme2, hs⟩
                            by_cases he2 : e2 ≠ 0#32
                            · rw [ite_eq_left he2] at hs; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hs; cdec hsub hs; crexit hs
                            · rw [ite_eq_right he2] at hs; cnot he2; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hs; cdec hsub hs; crexit hs
                        · rw [ite_eq_right ht0] at hs; sym => fsteps; ftactic =>
                            cdec hsub hs; sym => fsteps; ftactic =>
                              cdec hsub hs; sym => fsteps; ftactic => exact hs
                    · intro Js hJs; cases io
                      · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                          cstep1 hsub hpc okL; by_cases hokL : okL = 0#32
                          · rw [ite_eq_left hokL] at hpc; subst hokL
                            rcases hpc with ⟨e1, Re1, hme1, hpc⟩; by_cases he1 : e1 ≠ 0#32
                            · rw [ite_eq_left he1] at hpc; sym => fsteps; ftactic =>
                                clear hme1; cdec hsub hpc; crexit hpc
                            · rw [ite_eq_right he1] at hpc; cnot he1; sym => fsteps; ftactic =>
                                clear hme1; cstep0 hsub hpc; rcases hpc with ⟨e2, Re2, hme2, hpc⟩
                                by_cases he2 : e2 ≠ 0#32
                                · rw [ite_eq_left he2] at hpc; sym => fsteps; ftactic =>
                                    clear hme2; cdec hsub hpc; crexit hpc
                                · rw [ite_eq_right he2] at hpc; cnot he2; sym => fsteps; ftactic =>
                                    clear hme2; cdec hsub hpc; crexit hpc
                          · rw [ite_eq_right hokL] at hpc; sym => fsteps; ftactic => exact hpc
                      · simp only [Bool.true_eq_false, ↓reduceIte] at hpc
                        sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h3] at hpc
                by_cases h4 : tag = 4#32
                · rw [ite_eq_left h4] at hpc; subst h4; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h4] at hpc
                by_cases h6 : tag = 6#32
                · rw [ite_eq_left h6] at hpc; subst h6; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h6] at hpc
                by_cases h7 : tag = 7#32
                · rw [ite_eq_left h7] at hpc; subst h7; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h7] at hpc
                by_cases h5 : tag = 5#32
                · rw [ite_eq_left h5] at hpc; subst h5; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h5] at hpc
                by_cases h8 : tag = 8#32
                · rw [ite_eq_left h8] at hpc; subst h8; sym => fsteps; ftactic =>
                    cstepE hsub hpc okT t errT; cases okT
                    · simp only [↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; crexit hpc
                    · simp only [Bool.true_eq_false, ↓reduceIte] at hpc; sym => fsteps; ftactic =>
                        cdec hsub hpc; sym => fsteps; ftactic => exact hpc
                rw [ite_eq_right h8] at hpc; sym => fsteps; ftactic =>
                  cstep0 hsub hpc; rcases hpc with ⟨e2, Re2, hme2, hpc⟩
                  by_cases he2 : e2 ≠ 0#32
                  · rw [ite_eq_left he2] at hpc; sym => fsteps; ftactic =>
                      clear hme2; cdec hsub hpc; crexit hpc
                  · rw [ite_eq_right he2] at hpc; cnot he2; sym => fsteps; ftactic =>
                      clear hme2; cdec hsub hpc; crexit hpc
          · intro Jc hJc; cases io
            · simp only [Bool.false_eq_true, ↓reduceIte] at hg; sym => fsteps; ftactic => exact hg
            · simp only [↓reduceIte] at hg; sym => fsteps; ftactic => exact hg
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

theorem lean__tc_infer_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcInferSpec Γc xs m Q X → Func.wp Γ lean__tc_infer.body xs m Q X := by
  dsimp [lean__tc_infer]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_infer_body; dsimp only [leanTcInferSpec] at h
  cstepE hsub h ok v err; sym => fsteps

theorem lean__tc_check_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcCheckSpec Γc xs m Q X → Func.wp Γ lean__tc_check.body xs m Q X := by
  dsimp [lean__tc_check]; rintro ⟨rt, tc, e, lparams, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_check_body; dsimp only [leanTcCheckSpec] at h
  rcases h with ⟨prevLp, R0, hm0, h1⟩; sym => fsteps; ftactic =>
    refine wp_cCall hsub (h1 _ (by framecalc)) ?_
    clear hm0 h1; rintro ⟨ok, v, err, ⟨⟩⟩ _ hc; rcases hc with ⟨old1, R1, hm1, h2⟩
    sym => fsteps; ftactic => apply h2; framecalc

-- Thin `extern "C"` wrapper WP proofs for `Infer.lean` (`6` fns)
theorem lk_tc_infer_fvar_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferFvarSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_fvar.body xs m Q X := by
  dsimp [lk_tc_infer_fvar]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_fvar_body; dsimp only [lkTcInferFvarSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_lit_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferLitSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_lit.body xs m Q X := by
  dsimp [lk_tc_infer_lit]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_lit_body; dsimp only [lkTcInferLitSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_constant_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferConstantSpec Γc xs m Q X →
      Func.wp Γ lk_tc_infer_constant.body xs m Q X := by
  dsimp [lk_tc_infer_constant]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_constant_body; dsimp only [lkTcInferConstantSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_type_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferTypeCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_infer_type_core.body xs m Q X := by
  dsimp [lk_tc_infer_type_core]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_type_core_body; dsimp only [lkTcInferTypeCoreSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_infer_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferSpec Γc xs m Q X → Func.wp Γ lk_tc_infer.body xs m Q X := by
  dsimp [lk_tc_infer]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_body; dsimp only [lkTcInferSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_check_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcCheckSpec Γc xs m Q X → Func.wp Γ lk_tc_check.body xs m Q X := by
  dsimp [lk_tc_check]; rintro ⟨tc, e, lp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_check_body; dsimp only [lkTcCheckSpec, cWrapExpE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepE hsub h ok v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h
      sym => fsteps; ftactic => cdec hsub h; sym => fsteps

/-! ## 4. `Recursor.lean` FrameCalc WP Specs & Proofs (`3` `c0++1` + `3` `extern "C"` = `6` fns) -/

@[expose] def leanTcReduceRecursorSpec (Γc : Env) : Spec t3bb tExpOE :=
  fun (rt, tc, e, cr, cp, ()) m Q _ =>
    let doInd (m1 : Mem 64) : Prop :=
      cCall Γc "lean__tc_inductive_reduce_rec" t3bb tExpOE (rt, tc, e, cr, cp, ()) Q m1
    mRd64 tc (fun st => mRd64 (st + 16#64) (fun env m0 =>
      if env ≠ 0#64 then
        cCall1 Γc "lk_env_is_quot_init" t1 i32 (env, ()) (fun qi m1 =>
          if qi ≠ 0#32 then
            cCall Γc "lean__tc_quot_reduce_rec" t3 tExpOE (rt, tc, e, ())
              (fun (ok, hasV, qr, err, ()) m2 =>
                if ok = false then Q (false, false, 0#64, err, ()) m2
                else if hasV = true then Q (true, true, qr, 0#32, ()) m2
                else doInd m2) m1
          else doInd m1) m0
      else doInd m0)) m

/-- Body of `lean__tc_quot_reduce_rec` after `mkPos` selection (`5` for `lift`, `4` for `ind`). -/
@[expose] def leanTcQuotReduceBody (Γc : Env) (rt tc e mkPos : BitVec 64) (Q : Post tExpOE)
    (m2 : Mem 64) : Prop :=
  collectAppArgsSpec Γc rt e (fun data sz hd m3 =>
    let freeRet (res : Tup Val tExpOE) (m4 : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m' => Q res m') m4
    if hd = 0#64 then
      mTcFailOom Γc tc (fun ec => freeRet (false, false, 0#64, ec, ())) m3
    else if mkPos.ult sz = false then freeRet (true, false, 0#64, 0#32, ()) m3
    else mRd64 (data + mkPos * 8#64) (fun maj =>
      cCall1 Γc "lk_tc_whnf" t2 i64 (tc, maj, ()) (fun rawMk =>
        mAdoptTcRes Γc rt tc rawMk
          (fun ec => freeRet (false, false, 0#64, ec, ()))
          (fun mk m4 =>
            let decFree (res : Tup Val tExpOE) (m5 : Mem 64) : Prop :=
              cDec Γc rt mk (freeRet res) m5
            cCall1 Γc "lk_expr_get_app_fn" t1 i64 (mk, ()) (fun mkFn =>
            cTag Γc mkFn (fun mt m5 =>
              if mt ≠ 4#32 then decFree (true, false, 0#64, 0#32, ()) m5
              else cGet Γc mkFn 0#32 (fun mkNm =>
                cCall1 Γc "lk_tc_is_quot_name" t1 i32 (mkNm, ()) (fun mq m6 =>
                  if mq ≠ 1#32 then decFree (true, false, 0#64, 0#32, ()) m6
                  else cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (mk, ()) (fun ma m7 =>
                    if ma ≠ 3#64 then decFree (true, false, 0#64, 0#32, ()) m7
                    else mRd64 (data + 24#64) (fun f =>
                      cGet Γc mk 1#32 (fun a =>
                      cInc Γc f (cInc Γc a (
                      cCall1 Γc "lk_expr_mk_app" t3 i64 (rt, f, a, ()) (fun rRaw =>
                        mAdoptExpr Γc tc rRaw
                          (fun ec => decFree (false, false, 0#64, ec, ()))
                          (fun r m8 =>
                            let ea := mkPos + 1#64
                            if ea.ult sz = true then
                              cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, r, data, ea, sz - ea, ())
                                (fun r2 m9 =>
                                  if r2 = 0#64 then
                                    mTcFailOom Γc tc (fun ec =>
                                      cDec Γc rt 1#64 (decFree (false, false, 0#64, ec, ()))) m9
                                  else cDec Γc rt 1#64 (decFree (true, true, r2, 0#32, ())) m9) m8
                            else decFree (true, true, r, 0#32, ()) m8))))))
                      m7) m6)) m5)) m4))) m3) m2

@[expose] def leanTcQuotReduceRecSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, tc, e, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_fn" t1 i64 (e, ()) (fun fn =>
    cTag Γc fn (fun ft m1 =>
      if ft ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m1
      else cGet Γc fn 0#32 (fun fnNm =>
        cCall1 Γc "lk_tc_is_quot_name" t1 i32 (fnNm, ()) (fun qk m2 =>
          if qk ≠ 2#32 ∧ qk ≠ 3#32 then Q (true, false, 0#64, 0#32, ()) m2
          else leanTcQuotReduceBody Γc rt tc e (if qk = 2#32 then 5#64 else 4#64) Q m2)) m1)) m

@[expose] def leanTcMkNullaryCnstrSpec (Γc : Env) : Spec t5 tExpOE :=
  fun (rt, tc, inductVal, ty, numParams, ()) m Q _ =>
    collectAppArgsSpec Γc rt ty (fun data sz d m1 =>
      let freeRet (res : Tup Val tExpOE) (m2 : Mem 64) : Prop :=
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m' => Q res m') m2
      if d = 0#64 then mTcFailOom Γc tc (fun ec => freeRet (false, false, 0#64, ec, ())) m1
      else cTag Γc d (fun dt m2 =>
        if dt ≠ 4#32 then freeRet (true, false, 0#64, 0#32, ()) m2
        else cCall1 Γc "lk_induct_val_ctors" t1 i64 (inductVal, ()) (fun ctors m3 =>
          if ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64 then
            freeRet (true, false, 0#64, 0#32, ()) m3
          else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun cn =>
            cGet Γc d 1#32 (fun lvls =>
              cInc Γc cn (cInc Γc lvls (
              cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, cn, lvls, ()) (fun cRaw =>
                mAdoptExpr Γc tc cRaw
                  (fun ec => freeRet (false, false, 0#64, ec, ()))
                  (fun c m4 =>
                    let cnt := if numParams.ult sz = true then numParams else sz
                    cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, c, data, 0#64, cnt, ()) (fun r m5 =>
                      if r = 0#64 then
                        mTcFailOom Γc tc (fun ec =>
                          cDec Γc rt 1#64 (freeRet (false, false, 0#64, ec, ()))) m5
                      else cDec Γc rt 1#64 (freeRet (true, true, r, 0#32, ())) m5) m4)))))) m3) m2)
        m1) m

/-- Thin `extern "C"` wrapper specs for `Recursor.lean`. -/
@[expose] def lkTcReduceRecursorSpec (Γc : Env) : Spec t2ii [i64] :=
  fun (tc, e, cr, cp, ()) =>
    cWrapExpOE Γc "lean__tc_reduce_recursor" t3bb tc
      (fun rt => (rt, tc, e, decide (cr ≠ 0#32), decide (cp ≠ 0#32), ()))
@[expose] def lkTcQuotReduceRecSpec (Γc : Env) : Spec t2 [i64] :=
  fun (tc, e, ()) => cWrapExpOE Γc "lean__tc_quot_reduce_rec" t3 tc (fun rt => (rt, tc, e, ()))
@[expose] def lkTcMkNullaryCnstrSpec (Γc : Env) : Spec t4 [i64] :=
  fun (tc, iv, ty, np, ()) =>
    cWrapExpOE Γc "lean__tc_mk_nullary_cnstr" t5 tc (fun rt => (rt, tc, iv, ty, np, ()))

theorem lean__tc_reduce_recursor_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcReduceRecursorSpec Γc xs m Q X →
      Func.wp Γ lean__tc_reduce_recursor.body xs m Q X := by
  dsimp [lean__tc_reduce_recursor]; rintro ⟨rt, tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_reduce_recursor_body; dsimp only [leanTcReduceRecursorSpec] at h
  rcases h with ⟨st, R1, hm1, env, R2, hm2, h⟩; sym => fsteps_nogrp; ftactic =>
    clear hm1 hm2
    refine wp_join_group (fun () m1 =>
      cCall Γc "lean__tc_inductive_reduce_rec" t3bb tExpOE (rt, tc, e, cr, cp, ()) Q m1) ?_ ?_
    · rintro _ ⟨⟩ m1 hind; dsimp only [Blocks.get]; cstepOE hsub hind ok hv r err; sym => fsteps
    · intro J hJ; by_cases henv : env ≠ 0#64
      · rw [ite_eq_left henv] at h; sym => fsteps; ftactic =>
          cstep1 hsub h qi; by_cases hqi : qi ≠ 0#32
          · rw [ite_eq_left hqi] at h; sym => fsteps; ftactic =>
              cstepOE hsub h ok hv qr err; cases ok
              · simp only [↓reduceIte] at h; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
              · simp only [Bool.false_eq_true, ↓reduceIte] at h; sym => fsteps; ftactic => exact h
              · simp only [↓reduceIte] at h; sym => fsteps
          · rw [ite_eq_right hqi] at h; cnot hqi; sym => fsteps; ftactic => exact h
      · rw [ite_eq_right henv] at h; cnot henv; sym => fsteps; ftactic => exact h

theorem lean__tc_mk_nullary_cnstr_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcMkNullaryCnstrSpec Γc xs m Q X →
      Func.wp Γ lean__tc_mk_nullary_cnstr.body xs m Q X := by
  dsimp [lean__tc_mk_nullary_cnstr]; rintro ⟨rt, tc, inductVal, ty, numParams, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_mk_nullary_cnstr_body; dsimp only [leanTcMkNullaryCnstrSpec] at h
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun (x : Tup Val t4) m1 =>
      let data := x.1; let sz := x.2.1; let d := x.2.2.2.1
      let freeRet (res : Tup Val tExpOE) (m2 : Mem 64) : Prop :=
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m' => Q res m') m2
      if d = 0#64 then mTcFailOom Γc tc (fun ec => freeRet (false, false, 0#64, ec, ())) m1
      else cTag Γc d (fun dt m2 =>
        if dt ≠ 4#32 then freeRet (true, false, 0#64, 0#32, ()) m2
        else cCall1 Γc "lk_induct_val_ctors" t1 i64 (inductVal, ()) (fun ctors m3 =>
          if ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64 then freeRet (true, false, 0#64, 0#32, ()) m3
          else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun cn =>
            cGet Γc d 1#32 (fun lvls =>
              cInc Γc cn (cInc Γc lvls (
              cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, cn, lvls, ()) (fun cRaw =>
                mAdoptExpr Γc tc cRaw
                  (fun ec => freeRet (false, false, 0#64, ec, ()))
                  (fun c m4 =>
                    let cnt := if numParams.ult sz = true then numParams else sz
                    cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, c, data, 0#64, cnt, ()) (fun r m5 =>
                      if r = 0#64 then
                        mTcFailOom Γc tc (fun ec =>
                          cDec Γc rt 1#64 (freeRet (false, false, 0#64, ec, ()))) m5
                      else cDec Γc rt 1#64 (freeRet (true, true, r, 0#32, ())) m5) m4)))))) m3) m2)
        m1) ?_ ?_
    · rintro _ ⟨data, sz, cap, d, ⟨⟩⟩ m1 hd; dsimp only [Blocks.get, mAdoptExpr] at hd ⊢
      by_cases hd0 : d = 0#64
      · rw [ite_eq_left hd0] at hd; subst hd0; sym => fsteps; ftactic =>
          cstep0 hsub hd; rcases hd with ⟨e2, Re2, hme2, hd⟩
          by_cases he2 : e2 ≠ 0#32
          · rw [ite_eq_left he2] at hd; sym => fsteps; ftactic =>
              clear hme2; cstep0 hsub hd; sym => fsteps
          · rw [ite_eq_right he2] at hd; cnot he2; sym => fsteps; ftactic =>
              clear hme2; cstep0 hsub hd; sym => fsteps
      rw [ite_eq_right hd0] at hd; sym => fsteps; ftactic =>
        cstep1 hsub hd dt; by_cases hdt : dt ≠ 4#32
        · rw [ite_eq_left hdt] at hd; sym => fsteps; ftactic => cstep0 hsub hd; sym => fsteps
        rw [ite_eq_right hdt] at hd; cnot hdt; sym => fsteps; ftactic =>
          cstep1 hsub hd ctors; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun (okC, ()) m3 =>
              (okC = true → ctors ≠ 0#64 ∧ (ctors &&& 1#64) = 0#64) ∧
              (if okC = false then
                cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                  (fun m' => Q (true, false, 0#64, 0#32, ()) m') m3
               else cCall1 Γc "lk_list_head" t1 i64 (ctors, ()) (fun cn =>
                cGet Γc d 1#32 (fun lvls =>
                  cInc Γc cn (cInc Γc lvls (
                  cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, cn, lvls, ()) (fun cRaw =>
                    mAdoptExpr Γc tc cRaw
                      (fun ec => cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                        (fun m' => Q (false, false, 0#64, ec, ()) m'))
                      (fun c m4 =>
                        let cnt := if numParams.ult sz = true then numParams else sz
                        cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, c, data, 0#64, cnt, ())
                          (fun r m5 =>
                            if r = 0#64 then
                              mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64
                                (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                  (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
                            else cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                              (fun m' => Q (true, true, r, 0#32, ()) m')) m5) m4)))))) m3)) ?_ ?_
            · rintro _ ⟨okC, ⟨⟩⟩ m3 ⟨_, hd⟩; cases okC
              · simp only [↓reduceIte] at hd; sym => fsteps; ftactic =>
                  cstep0 hsub hd; sym => fsteps
              simp only [Bool.true_eq_false, ↓reduceIte] at hd; sym => fsteps; ftactic =>
                cstep1 hsub hd cn; cstep1 hsub hd lvls; cstep0 hsub hd; cstep0 hsub hd
                cstep1 hsub hd cRaw; dsimp only [mAdoptExpr] at hd
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun (x : Tup Val tExpE) m4 =>
                    let ok := x.1; let c := x.2.1; let ec := x.2.2.1
                    if ok = false then
                      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                        (fun m' => Q (false, false, 0#64, ec, ()) m') m4
                    else
                      let cnt := if numParams.ult sz = true then numParams else sz
                      cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, c, data, 0#64, cnt, ())
                        (fun r m5 =>
                          if r = 0#64 then mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64
                            (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                              (fun m' => Q (false, false, 0#64, ec, ()) m'))) m5
                          else cDec Γc rt 1#64 (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                            (fun m' => Q (true, true, r, 0#32, ()) m')) m5) m4) ?_ ?_
                  · rintro _ ⟨ok, c, ec, ⟨⟩⟩ m4 hmk; cases ok
                    · simp only [↓reduceIte] at hmk; sym => fsteps; ftactic =>
                        cstep0 hsub hmk; sym => fsteps
                    simp only [Bool.true_eq_false, ↓reduceIte] at hmk
                    cases hlt : numParams.ult sz
                    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hmk
                      sym => fsteps; ftactic =>
                        cstep1 hsub hmk r; by_cases hr0 : r = 0#64
                        · rw [ite_eq_left hr0] at hmk; subst hr0; sym => fsteps; ftactic =>
                            cstep0 hsub hmk; rcases hmk with ⟨e2, Re2, hme2, hmk⟩
                            by_cases he2 : e2 ≠ 0#32
                            · rw [ite_eq_left he2] at hmk; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hmk; cstep0 hsub hmk; sym => fsteps
                            · rw [ite_eq_right he2] at hmk; cnot he2; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hmk; cstep0 hsub hmk; sym => fsteps
                        · rw [ite_eq_right hr0] at hmk; sym => fsteps; ftactic =>
                            cdec hsub hmk; cstep0 hsub hmk; sym => fsteps
                    · simp only [hlt, ↓reduceIte] at hmk; sym => fsteps; ftactic =>
                        cstep1 hsub hmk r; by_cases hr0 : r = 0#64
                        · rw [ite_eq_left hr0] at hmk; subst hr0; sym => fsteps; ftactic =>
                            cstep0 hsub hmk; rcases hmk with ⟨e2, Re2, hme2, hmk⟩
                            by_cases he2 : e2 ≠ 0#32
                            · rw [ite_eq_left he2] at hmk; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hmk; cstep0 hsub hmk; sym => fsteps
                            · rw [ite_eq_right he2] at hmk; cnot he2; sym => fsteps; ftactic =>
                                clear hme2; cdec hsub hmk; cstep0 hsub hmk; sym => fsteps
                        · rw [ite_eq_right hr0] at hmk; sym => fsteps; ftactic =>
                            cdec hsub hmk; cstep0 hsub hmk; sym => fsteps
                  · intro Ja hJa; by_cases hc0 : cRaw = 0#64
                    · rw [ite_eq_left hc0] at hd; subst hc0; sym => fsteps; ftactic =>
                        cstep0 hsub hd; rcases hd with ⟨e2, Re2, hme2, hd⟩
                        by_cases he2 : e2 ≠ 0#32
                        · rw [ite_eq_left he2] at hd; sym => fsteps; ftactic =>
                            clear hme2; exact hd
                        · rw [ite_eq_right he2] at hd; cnot he2; sym => fsteps; ftactic =>
                            clear hme2; exact hd
                    · rw [ite_eq_right hc0] at hd; sym => fsteps; ftactic => exact hd
            · intro Jc2 hJc2; by_cases hcn : ctors = 0#64
              · rw [ite_eq_left (Or.inl hcn)] at hd; subst hcn; sym => fsteps; ftactic =>
                  exact ⟨(fun hc => by cases hc), hd⟩
              by_cases hsc : (ctors &&& 1#64) ≠ 0#64
              · rw [ite_eq_left (Or.inr hsc)] at hd; sym => fsteps; ftactic =>
                  exact ⟨(fun hc => by cases hc), hd⟩
              rw [ite_eq_right (fun hc => hc.elim hcn hsc)] at hd
              have hsc0 : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not hsc
              sym => fsteps; ftactic => exact ⟨(fun _ => ⟨hcn, hsc0⟩), hd⟩
    · intro Jc hJc; cstep1 hsub h n; by_cases hn : n = 0#64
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

theorem lean__tc_quot_reduce_rec_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcQuotReduceRecSpec Γc xs m Q X →
      Func.wp Γ lean__tc_quot_reduce_rec.body xs m Q X := by
  dsimp [lean__tc_quot_reduce_rec]; rintro ⟨rt, tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_quot_reduce_rec_body; dsimp only [leanTcQuotReduceRecSpec] at h
  cstep1 hsub h fn; cstep1 hsub h ft; by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft] at h; sym => fsteps
  rw [ite_eq_right hft] at h; cnot hft; sym => fsteps; ftactic =>
    cstep1 hsub h fnNm; cstep1 hsub h qk
    refine wp_join_group (fun (mkPos, ()) m2 =>
      leanTcQuotReduceBody Γc rt tc e mkPos Q m2) ?_ ?_
    · rintro _ ⟨mkPos, ⟨⟩⟩ m2 hq; dsimp only [Blocks.get, leanTcQuotReduceBody] at hq ⊢
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_group (fun (x : Tup Val t4) m3 =>
          let data := x.1; let sz := x.2.1; let hd := x.2.2.2.1
          let freeRet (res : Tup Val tExpOE) (m4 : Mem 64) : Prop :=
            cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m' => Q res m') m4
          if hd = 0#64 then mTcFailOom Γc tc (fun ec => freeRet (false, false, 0#64, ec, ())) m3
          else if mkPos.ult sz = false then freeRet (true, false, 0#64, 0#32, ()) m3
          else mRd64 (data + mkPos * 8#64) (fun maj =>
            cCall1 Γc "lk_tc_whnf" t2 i64 (tc, maj, ()) (fun rawMk =>
              mAdoptTcRes Γc rt tc rawMk (fun ec => freeRet (false, false, 0#64, ec, ()))
                (fun mk m4 =>
                  let decFree (res : Tup Val tExpOE) (m5 : Mem 64) : Prop :=
                    cDec Γc rt mk (freeRet res) m5
                  cCall1 Γc "lk_expr_get_app_fn" t1 i64 (mk, ()) (fun mkFn =>
                  cTag Γc mkFn (fun mt m5 =>
                    if mt ≠ 4#32 then decFree (true, false, 0#64, 0#32, ()) m5
                    else cGet Γc mkFn 0#32 (fun mkNm =>
                      cCall1 Γc "lk_tc_is_quot_name" t1 i32 (mkNm, ()) (fun mq m6 =>
                        if mq ≠ 1#32 then decFree (true, false, 0#64, 0#32, ()) m6
                        else cCall1 Γc "lk_expr_get_app_num_args" t1 i64 (mk, ()) (fun ma m7 =>
                          if ma ≠ 3#64 then decFree (true, false, 0#64, 0#32, ()) m7
                          else mRd64 (data + 24#64) (fun f =>
                            cGet Γc mk 1#32 (fun a =>
                            cInc Γc f (cInc Γc a (
                            cCall1 Γc "lk_expr_mk_app" t3 i64 (rt, f, a, ()) (fun rRaw =>
                              mAdoptExpr Γc tc rRaw
                                (fun ec => decFree (false, false, 0#64, ec, ()))
                                (fun r m8 =>
                                  let ea := mkPos + 1#64
                                  if ea.ult sz = true then
                                    cCall1 Γc "lk_tc_mk_app_slice" t5 i64
                                      (rt, r, data, ea, sz - ea, ()) (fun r2 m9 =>
                                        if r2 = 0#64 then mTcFailOom Γc tc (fun ec =>
                                          cDec Γc rt 1#64 (decFree (false, false, 0#64, ec, ()))) m9
                                        else cDec Γc rt 1#64
                                          (decFree (true, true, r2, 0#32, ())) m9)
                                      m8
                                  else decFree (true, true, r, 0#32, ()) m8))))))
                            m7) m6)) m5)) m4)))
            m3) ?_ ?_
        · rintro _ ⟨data, sz, cap, hd, ⟨⟩⟩ m3 hb
          dsimp only [Blocks.get, mAdoptTcRes, mAdoptExpr] at hb ⊢
          by_cases hd0 : hd = 0#64
          · rw [ite_eq_left hd0] at hb; subst hd0; sym => fsteps; ftactic =>
              cstep0 hsub hb; rcases hb with ⟨e2, Re2, hme2, hb⟩
              by_cases he2 : e2 ≠ 0#32
              · rw [ite_eq_left he2] at hb; sym => fsteps; ftactic =>
                  clear hme2; cstep0 hsub hb; sym => fsteps
              · rw [ite_eq_right he2] at hb; cnot he2; sym => fsteps; ftactic =>
                  clear hme2; cstep0 hsub hb; sym => fsteps
          rw [ite_eq_right hd0] at hb; cases hlt : mkPos.ult sz
          · simp only [hlt, ↓reduceIte] at hb; sym => fsteps; ftactic =>
              cstep0 hsub hb; sym => fsteps
          simp only [hlt, Bool.true_eq_false, ↓reduceIte] at hb
          rcases hb with ⟨maj, Rmaj, hmaj, hb⟩; sym => fsteps; ftactic =>
            clear hmaj; cstep1 hsub hb rawMk; rcases hb with ⟨e1, Re1, hme1, hb⟩
            by_cases he1 : e1 ≠ 0#32
            · rw [ite_eq_left he1] at hb; by_cases hr0 : rawMk ≠ 0#64
              · rw [ite_eq_left hr0] at hb; sym => fsteps; ftactic =>
                  clear hme1; cdec hsub hb; rcases hb with ⟨e2, Re2, hme2, hb⟩
                  sym => fsteps; ftactic => clear hme2; cstep0 hsub hb; sym => fsteps
              · rw [ite_eq_right hr0] at hb; cnot hr0; sym => fsteps; ftactic =>
                  clear hme1; cstep0 hsub hb; sym => fsteps
            rw [ite_eq_right he1] at hb; cnot he1; by_cases hr0 : rawMk = 0#64
            · rw [ite_eq_left hr0] at hb; subst hr0; sym => fsteps; ftactic =>
                clear hme1; cstep0 hsub hb; rcases hb with ⟨e2, Re2, hme2, hb⟩
                by_cases he2 : e2 ≠ 0#32
                · rw [ite_eq_left he2] at hb; sym => fsteps; ftactic =>
                    clear hme2; cstep0 hsub hb; sym => fsteps
                · rw [ite_eq_right he2] at hb; cnot he2; sym => fsteps; ftactic =>
                    clear hme2; cstep0 hsub hb; sym => fsteps
            rw [ite_eq_right hr0] at hb; sym => fsteps; ftactic =>
              clear hme1; cstep1 hsub hb mkFn; sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun () m5 =>
                  cDec Γc rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                    (fun m' => Q (true, false, 0#64, 0#32, ()) m')) m5) ?_ ?_
                · rintro _ ⟨⟩ m5 hn; cdec hsub hn; cstep0 hsub hn; sym => fsteps
                · intro Jn hJn; cstep1 hsub hb mt; by_cases hmt : mt ≠ 4#32
                  · rw [ite_eq_left hmt] at hb; sym => fsteps; ftactic => exact hb
                  rw [ite_eq_right hmt] at hb; cnot hmt; sym => fsteps; ftactic =>
                    cstep1 hsub hb mkNm; cstep1 hsub hb mq; by_cases hmq : mq ≠ 1#32
                    · rw [ite_eq_left hmq] at hb; sym => fsteps; ftactic => exact hb
                    rw [ite_eq_right hmq] at hb; cnot hmq; sym => fsteps; ftactic =>
                      cstep1 hsub hb ma; by_cases hma : ma ≠ 3#64
                      · rw [ite_eq_left hma] at hb; sym => fsteps; ftactic => exact hb
                      rw [ite_eq_right hma] at hb; cnot hma; rcases hb with ⟨f, Rf, hmf, hb⟩
                      sym => fsteps; ftactic =>
                        clear hmf; cstep1 hsub hb a; cstep0 hsub hb; cstep0 hsub hb
                        cstep1 hsub hb rRaw; dsimp only [mAdoptExpr] at hb
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_join_group (fun (x : Tup Val tExpE) m8 =>
                            let ok := x.1; let r := x.2.1; let ec := x.2.2.1
                            if ok = false then
                              cDec Γc rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                (fun m' => Q (false, false, 0#64, ec, ()) m')) m8
                            else
                              let ea := mkPos + 1#64
                              if ea.ult sz = true then
                                cCall1 Γc "lk_tc_mk_app_slice" t5 i64
                                  (rt, r, data, ea, sz - ea, ()) (fun r2 m9 =>
                                    if r2 = 0#64 then mTcFailOom Γc tc (fun ec => cDec Γc rt 1#64
                                      (cDec Γc rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2
                                        (rt, data, ())
                                        (fun m' => Q (false, false, 0#64, ec, ()) m')))) m9
                                    else cDec Γc rt 1#64 (cDec Γc rt rawMk
                                      (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                        (fun m' => Q (true, true, r2, 0#32, ()) m'))) m9) m8
                              else cDec Γc rt rawMk
                                (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                                (fun m' => Q (true, true, r, 0#32, ()) m')) m8) ?_ ?_
                          · rintro _ ⟨ok, r, ec, ⟨⟩⟩ m8 hr; cases ok
                            · simp only [↓reduceIte] at hr; sym => fsteps; ftactic =>
                                cdec hsub hr; cstep0 hsub hr; sym => fsteps
                            simp only [Bool.true_eq_false, ↓reduceIte] at hr
                            cases hea : (mkPos + 1#64).ult sz
                            · simp only [hea, Bool.false_eq_true, ↓reduceIte] at hr
                              sym => fsteps; ftactic => cdec hsub hr; cstep0 hsub hr; sym => fsteps
                            · simp only [hea, ↓reduceIte] at hr; sym => fsteps; ftactic =>
                                cstep1 hsub hr r2; by_cases hr2 : r2 = 0#64
                                · rw [ite_eq_left hr2] at hr; subst hr2
                                  sym => fsteps; ftactic =>
                                    cstep0 hsub hr; rcases hr with ⟨e2, Re2, hme2, hr⟩
                                    by_cases he2 : e2 ≠ 0#32
                                    · rw [ite_eq_left he2] at hr; sym => fsteps; ftactic =>
                                        clear hme2; cdec hsub hr; cdec hsub hr; cstep0 hsub hr
                                        sym => fsteps
                                    · rw [ite_eq_right he2] at hr; cnot he2
                                      sym => fsteps; ftactic =>
                                        clear hme2; cdec hsub hr; cdec hsub hr; cstep0 hsub hr
                                        sym => fsteps
                                · rw [ite_eq_right hr2] at hr; sym => fsteps; ftactic =>
                                    cdec hsub hr; sym => fsteps; ftactic =>
                                      cdec hsub hr; cstep0 hsub hr; sym => fsteps
                          · intro Ja hJa; by_cases hr1 : rRaw = 0#64
                            · rw [ite_eq_left hr1] at hb; subst hr1; sym => fsteps; ftactic =>
                                cstep0 hsub hb; rcases hb with ⟨e2, Re2, hme2, hb⟩
                                by_cases he2 : e2 ≠ 0#32
                                · rw [ite_eq_left he2] at hb; sym => fsteps; ftactic =>
                                    clear hme2; exact hb
                                · rw [ite_eq_right he2] at hb; cnot he2; sym => fsteps; ftactic =>
                                    clear hme2; exact hb
                            · rw [ite_eq_right hr1] at hb; sym => fsteps; ftactic => exact hb
        · intro Jc hJc; cstep1 hsub hq n; by_cases hn : n = 0#64
          · rw [ite_eq_left hn] at hq; subst hn; sym => fsteps; ftactic => exact hq
          · rw [ite_eq_right hn] at hq
            have hgt : (0#64 : BitVec 64).ult n = true := by
              simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
              have : n.toNat ≠ 0 := fun hz => hn (BitVec.eq_of_toNat_eq hz); omega
            sym => fsteps; ftactic =>
              cstep1 hsub hq raw; by_cases hr : raw = 0#64
              · rw [ite_eq_left hr] at hq; subst hr; sym => fsteps; ftactic => exact hq
              · rw [ite_eq_right hr] at hq; sym => fsteps; ftactic =>
                  cstep1 hsub hq hd; exact hJc (raw, n, n, hd, ()) _ hq
    · intro Jm hJm; by_cases h2 : qk = 2#32
      · rw [ite_eq_right (fun hc => hc.1 h2), ite_eq_left h2] at h; subst h2
        sym => fsteps; ftactic => exact h
      · by_cases h3 : qk = 3#32
        · rw [ite_eq_right (fun hc => hc.2 h3), ite_eq_right h2] at h; subst h3
          sym => fsteps; ftactic => exact h
        · rw [ite_eq_left ⟨h2, h3⟩] at h; sym => fsteps

-- Thin `extern "C"` wrapper WP proofs for `Recursor.lean` (`3` fns)
theorem lk_tc_reduce_recursor_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcReduceRecursorSpec Γc xs m Q X →
      Func.wp Γ lk_tc_reduce_recursor.body xs m Q X := by
  dsimp [lk_tc_reduce_recursor]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_reduce_recursor_body; dsimp only [lkTcReduceRecursorSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_quot_reduce_rec_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcQuotReduceRecSpec Γc xs m Q X →
      Func.wp Γ lk_tc_quot_reduce_rec.body xs m Q X := by
  dsimp [lk_tc_quot_reduce_rec]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_quot_reduce_rec_body; dsimp only [lkTcQuotReduceRecSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

theorem lk_tc_mk_nullary_cnstr_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcMkNullaryCnstrSpec Γc xs m Q X →
      Func.wp Γ lk_tc_mk_nullary_cnstr.body xs m Q X := by
  dsimp [lk_tc_mk_nullary_cnstr]; rintro ⟨tc, iv, ty, np, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_mk_nullary_cnstr_body; dsimp only [lkTcMkNullaryCnstrSpec, cWrapExpOE] at h
  rcases h with ⟨st, R1, h1, rt, R2, h2, h⟩; sym => fsteps; ftactic =>
    clear h1 h2; cstepOE hsub h ok hv v err; cases ok
    · simp only [↓reduceIte] at h; rcases h with ⟨e0, Re, hme, h⟩
      by_cases he0 : e0 = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left he0] at h; rcases he0 with ⟨rfl, herr⟩
        sym => fsteps; ftactic => clear hme; cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right he0] at h; by_cases hz : e0 = 0#32
        · subst hz; have hne : err = 0#32 := Decidable.of_not_not (fun hc => he0 ⟨rfl, hc⟩)
          subst hne; sym => fsteps
        · sym => fsteps
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; cases hv
      · simp only [↓reduceIte] at h; sym => fsteps
      · simp only [Bool.true_eq_false, ↓reduceIte] at h
        sym => fsteps; ftactic => cdec hsub h; sym => fsteps

/-! ## 5. `DefEq.lean` FrameCalc WP Specs & Proofs — Part 1 (`6` fns) -/

/-- App-spine argument comparison loop for `lean__tc_is_def_eq_args`. -/
@[expose] def leanTcDefEqArgsLoop (Γc : Env) (rt tc : BitVec 64) (Q : Post tExpB) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, t, s, m =>
    let exitChk (m1 : Mem 64) : Prop :=
      cTag Γc t (fun tt m2 =>
        if tt ≠ 5#32 then
          cTag Γc s (fun ts m3 => Q (true, decide (ts ≠ 5#32), 0#32, ()) m3) m2
        else Q (true, false, 0#32, ()) m2) m1
    cTag Γc t (fun tt m1 =>
      if tt = 5#32 then
        cTag Γc s (fun ts m2 =>
          if ts = 5#32 then
            cGet Γc t 1#32 (fun ta =>
            cGet Γc s 1#32 (fun sa =>
            cCall Γc "lean__tc_is_def_eq" t4 tExpB (rt, tc, ta, sa, ()) (fun (ok, eq, err, ()) m3 =>
              if ok = false then Q (false, false, err, ()) m3
              else if eq = false then Q (true, false, 0#32, ()) m3
              else cGet Γc t 0#32 (fun tf =>
                cGet Γc s 0#32 (fun sf => leanTcDefEqArgsLoop Γc rt tc Q n tf sf)) m3))) m2
          else exitChk m2) m1
      else exitChk m1) m

@[expose] def leanTcIsDefEqArgsSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t0, s0, ()) m Q _ => ∃ n : Nat, leanTcDefEqArgsLoop Γc rt tc Q n t0 s0 m

/-- Body of `lean__tc_is_def_eq_offset` after `is_nat_zero` fast check. -/
@[expose] def leanTcOffsetBody (Γc : Env) (rt tc t s : BitVec 64) (Q : Post tExpU) (m0 : Mem 64) :
    Prop :=
  cCall1 Γc "lk_tc_is_nat_succ" t2 i64 (tc, t, ()) (fun rawPt =>
    mAdoptTcOptRes Γc rt tc rawPt (fun ec m' => Q (false, 0#32, ec, ()) m')
      (cCall1 Γc "lk_tc_is_nat_succ" t2 i64 (tc, s, ()) (fun rawPs =>
        mAdoptTcOptRes Γc rt tc rawPs (fun ec m' => Q (false, 0#32, ec, ()) m')
          (Q (true, 2#32, 0#32, ()))
          (fun ps => cDec Γc rt ps (fun m' => Q (true, 2#32, 0#32, ()) m'))))
      (fun pt =>
        cCall1 Γc "lk_tc_is_nat_succ" t2 i64 (tc, s, ()) (fun rawPs =>
          mAdoptTcOptRes Γc rt tc rawPs
            (fun ec => cDec Γc rt pt (fun m' => Q (false, 0#32, ec, ()) m'))
            (cDec Γc rt pt (fun m' => Q (true, 2#32, 0#32, ()) m'))
            (fun ps =>
              cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, pt, ps, ())
                (fun (ok, eq, err, ()) m3 =>
                  if ok = false then
                    cDec Γc rt ps (cDec Γc rt pt (fun m' => Q (false, 0#32, err, ()) m')) m3
                  else cDec Γc rt ps (cDec Γc rt pt
                    (fun m' => Q (true, if eq then 1#32 else 0#32, 0#32, ()) m')) m3))))) m0

@[expose] def leanTcIsDefEqOffsetSpec (Γc : Env) : Spec t4 tExpU :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cCall1 Γc "lk_tc_is_nat_zero" t1 i32 (t, ()) (fun zt m1 =>
      if zt ≠ 0#32 then
        cCall1 Γc "lk_tc_is_nat_zero" t1 i32 (s, ()) (fun zs m2 =>
          if zs ≠ 0#32 then Q (true, 1#32, 0#32, ()) m2
          else leanTcOffsetBody Γc rt tc t s Q m2) m1
      else leanTcOffsetBody Γc rt tc t s Q m1) m

@[expose] def leanTcIsDefEqSpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, tc, t, s, ()) m Q _ =>
    cCall Γc "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, t, s, ()) (fun (ok, r, err, ()) m1 =>
      if ok = false then Q (false, false, err, ()) m1
      else if r = true then
        mTcStPool tc (fun st pool =>
        cCall1 Γc "lk_expr_pset_insert" t5 i32 (rt, pool, st + 160#64, t, s, ()) (fun ins m2 =>
          if ins = 2#32 then mTcFailOom Γc tc (fun ec m' => Q (false, false, ec, ()) m') m2
          else Q (true, true, 0#32, ()) m2)) m1
      else Q (true, false, 0#32, ()) m1) m

@[expose] def lkTcIsDefEqArgsSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) => cWrapExpB Γc "lean__tc_is_def_eq_args" t4 tc (fun rt => (rt, tc, t, s, ()))
@[expose] def lkTcIsDefEqOffsetSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) =>
    cWrapExpU Γc "lean__tc_is_def_eq_offset" t4 tc (fun rt => (rt, tc, t, s, ()))
@[expose] def lkTcIsDefEqSpec (Γc : Env) : Spec t3 [i32] :=
  fun (tc, t, s, ()) => cWrapExpB Γc "lean__tc_is_def_eq" t4 tc (fun rt => (rt, tc, t, s, ()))

theorem lean__tc_is_def_eq_args_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqArgsSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_args.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_args]; rintro ⟨rt, tc, t0, s0, ⟨⟩⟩ m Q X ⟨n0, hn0⟩
  unfold Func.wp lean__tc_is_def_eq_args_body
  refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun s => (s.2.1, s.2.2, ())) (fun s => s.1)
    (fun s ml => leanTcDefEqArgsLoop Γc rt tc Q s.1 s.2.1 s.2.2 ml)
    (fun L hL => hL (n0, t0, s0) _ hn0) ?_
  rintro L ⟨n, t, s⟩ ml hInv ih; dsimp only [Blocks.get]
  cases n with | zero => exact hInv.elim | succ n =>
  dsimp only [leanTcDefEqArgsLoop] at hInv
  refine wp_join_group (fun () m1 =>
    cTag Γc t (fun tt m2 =>
      if tt ≠ 5#32 then
        cTag Γc s (fun ts m3 => Q (true, decide (ts ≠ 5#32), 0#32, ()) m3) m2
      else Q (true, false, 0#32, ()) m2) m1) ?_ ?_
  · rintro _ ⟨⟩ m1 hx; sym => fsteps; ftactic =>
      dsimp only [cTag] at hx; cstep1 hsub hx tt; by_cases htt : tt ≠ 5#32
      · rw [ite_eq_left htt] at hx; sym => fsteps; ftactic =>
          cstep1 hsub hx ts
          by_cases hts : ts ≠ 5#32
          · simp only [hts] at hx; sym => fsteps
          · simp only [hts, decide_false] at hx; sym => fsteps
      · rw [ite_eq_right htt] at hx; cnot htt; sym => fsteps
  · intro J hJ; cstep1 hsub hInv tt; by_cases htt : tt = 5#32
    · rw [ite_eq_left htt] at hInv; subst htt; sym => fsteps; ftactic =>
        cstep1 hsub hInv ts; by_cases hts : ts = 5#32
        · rw [ite_eq_left hts] at hInv; subst hts; sym => fsteps; ftactic =>
            cstep1 hsub hInv ta; cstep1 hsub hInv sa; cstepE hsub hInv ok eq err; cases ok
            · simp only [↓reduceIte] at hInv; sym => fsteps
            simp only [Bool.true_eq_false, ↓reduceIte] at hInv; cases eq
            · simp only [↓reduceIte] at hInv; sym => fsteps
            simp only [Bool.true_eq_false, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
              cstep1 hsub hInv tf; cstep1 hsub hInv sf
              exact ih (n, tf, sf) _ (Nat.lt_succ_self n) hInv
        · rw [ite_eq_right hts] at hInv; sym => fsteps; ftactic => exact hInv
    · rw [ite_eq_right htt] at hInv; sym => fsteps; ftactic => exact hInv

theorem lean__tc_is_def_eq_offset_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqOffsetSpec Γc xs m Q X →
      Func.wp Γ lean__tc_is_def_eq_offset.body xs m Q X := by
  dsimp [lean__tc_is_def_eq_offset]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_offset_body; dsimp only [leanTcIsDefEqOffsetSpec] at h
  refine wp_join_group (fun () m0 => leanTcOffsetBody Γc rt tc t s Q m0) ?_ ?_
  · rintro _ ⟨⟩ m0 hb; dsimp only [leanTcOffsetBody, mAdoptTcOptRes] at hb
    cstep1 hsub hb rawPt; rcases hb with ⟨e1, Re1, hme1, hb⟩; by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at hb; by_cases hr0 : rawPt ≠ 0#64
      · rw [ite_eq_left hr0] at hb; sym => fsteps; ftactic =>
          clear hme1; cdec hsub hb; rcases hb with ⟨e2, Re2, hme2, hb⟩; sym => fsteps
      · rw [ite_eq_right hr0] at hb; cnot hr0; sym => fsteps
    rw [ite_eq_right he1] at hb; cnot he1; by_cases hr0 : rawPt = 0#64
    · rw [ite_eq_left hr0] at hb; subst hr0; sym => fsteps; ftactic =>
        clear hme1; cstep1 hsub hb rawPs; dsimp only [mAdoptTcOptRes] at hb
        rcases hb with ⟨e2, Re2, hme2, hb⟩; by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at hb; by_cases hr1 : rawPs ≠ 0#64
          · rw [ite_eq_left hr1] at hb; sym => fsteps; ftactic =>
              clear hme2; cdec hsub hb; rcases hb with ⟨e3, Re3, hme3, hb⟩; sym => fsteps
          · rw [ite_eq_right hr1] at hb; cnot hr1; sym => fsteps
        rw [ite_eq_right he2] at hb; cnot he2; by_cases hr1 : rawPs = 0#64
        · rw [ite_eq_left hr1] at hb; subst hr1; sym => fsteps
        · rw [ite_eq_right hr1] at hb; sym => fsteps; ftactic =>
            clear hme2; cdec hsub hb; sym => fsteps
    rw [ite_eq_right hr0] at hb; sym => fsteps; ftactic =>
      clear hme1; cstep1 hsub hb rawPs; dsimp only [mAdoptTcOptRes] at hb
      rcases hb with ⟨e2, Re2, hme2, hb⟩; by_cases he2 : e2 ≠ 0#32
      · rw [ite_eq_left he2] at hb; by_cases hr1 : rawPs ≠ 0#64
        · rw [ite_eq_left hr1] at hb; sym => fsteps; ftactic =>
            clear hme2; cdec hsub hb; rcases hb with ⟨e3, Re3, hme3, hb⟩
            sym => fsteps; ftactic => clear hme3; cdec hsub hb; sym => fsteps
        · rw [ite_eq_right hr1] at hb; cnot hr1; sym => fsteps; ftactic =>
            clear hme2; cdec hsub hb; sym => fsteps
      rw [ite_eq_right he2] at hb; cnot he2; by_cases hr1 : rawPs = 0#64
      · rw [ite_eq_left hr1] at hb; subst hr1; sym => fsteps; ftactic =>
          clear hme2; cdec hsub hb; sym => fsteps
      rw [ite_eq_right hr1] at hb; sym => fsteps; ftactic =>
        clear hme2; cstepE hsub hb ok eq err; cases ok
        · simp only [↓reduceIte] at hb; sym => fsteps; ftactic =>
            cdec hsub hb; cdec hsub hb; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at hb; cases eq <;>
          (sym => fsteps; ftactic => cdec hsub hb; cdec hsub hb; sym => fsteps)
  · intro J hJ; cstep1 hsub h zt; by_cases hzt : zt ≠ 0#32
    · rw [ite_eq_left hzt] at h; sym => fsteps; ftactic =>
        cstep1 hsub h zs; by_cases hzs : zs ≠ 0#32
        · rw [ite_eq_left hzs] at h; sym => fsteps
        · rw [ite_eq_right hzs] at h; cnot hzs; sym => fsteps; ftactic => exact h
    · rw [ite_eq_right hzt] at h; cnot hzt; sym => fsteps; ftactic => exact h

theorem lean__tc_is_def_eq_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, leanTcIsDefEqSpec Γc xs m Q X → Func.wp Γ lean__tc_is_def_eq.body xs m Q X := by
  dsimp [lean__tc_is_def_eq]; rintro ⟨rt, tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__tc_is_def_eq_body; dsimp only [leanTcIsDefEqSpec] at h
  cstepE hsub h ok r err; cases ok
  · simp only [↓reduceIte] at h; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at h; cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; sym => fsteps
  simp only [↓reduceIte] at h; rcases h with ⟨st, R1, hm1, pool, R2, hm2, h⟩
  sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h ins; by_cases hi2 : ins = 2#32
    · rw [ite_eq_left hi2] at h; subst hi2; sym => fsteps; ftactic =>
        cstep0 hsub h; rcases h with ⟨e2, Re2, hme2, h⟩; by_cases he2 : e2 ≠ 0#32
        · rw [ite_eq_left he2] at h; sym => fsteps
        · rw [ite_eq_right he2] at h; cnot he2; sym => fsteps
    · rw [ite_eq_right hi2] at h; sym => fsteps

theorem lk_tc_is_def_eq_args_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqArgsSpec Γc xs m Q X → Func.wp Γ lk_tc_is_def_eq_args.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_args]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_args_body; dsimp only [lkTcIsDefEqArgsSpec, cWrapExpB] at h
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

theorem lk_tc_is_def_eq_offset_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqOffsetSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_offset.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_offset]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_offset_body; dsimp only [lkTcIsDefEqOffsetSpec, cWrapExpU] at h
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
    · simp only [Bool.true_eq_false, ↓reduceIte] at h; sym => fsteps

theorem lk_tc_is_def_eq_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqSpec Γc xs m Q X → Func.wp Γ lk_tc_is_def_eq.body xs m Q X := by
  dsimp [lk_tc_is_def_eq]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_body; dsimp only [lkTcIsDefEqSpec, cWrapExpB] at h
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

private theorem lkTcCoreWpPart1_std3_bundle : True := by
  let _ := @lean__tc_ensure_sort_core_wp; let _ := @lean__tc_ensure_pi_core_wp
  let _ := @lean__tc_ensure_sort_wp; let _ := @lean__tc_ensure_pi_wp
  let _ := @lean__tc_ensure_type_wp; let _ := @lean__tc_is_prop_wp
  let _ := @lean__tc_whnf_fvar_wp; let _ := @lean__tc_reduce_proj_wp
  let _ := @lean__tc_whnf_core_wp; let _ := @lean__tc_whnf_wp
  let _ := @lk_tc_ensure_sort_core_wp; let _ := @lk_tc_ensure_pi_core_wp
  let _ := @lk_tc_ensure_sort_wp; let _ := @lk_tc_ensure_pi_wp
  let _ := @lk_tc_ensure_type_wp; let _ := @lk_tc_is_prop_wp
  let _ := @lk_tc_whnf_fvar_wp; let _ := @lk_tc_reduce_proj_wp
  let _ := @lk_tc_whnf_core_wp; let _ := @lk_tc_whnf_wp
  let _ := @lean__tc_infer_fvar_wp; let _ := @lean__tc_infer_lit_wp
  let _ := @lean__tc_infer_constant_wp; let _ := @lean__tc_infer_type_core_wp
  let _ := @lean__tc_infer_wp; let _ := @lean__tc_check_wp
  let _ := @lk_tc_infer_fvar_wp; let _ := @lk_tc_infer_lit_wp
  let _ := @lk_tc_infer_constant_wp; let _ := @lk_tc_infer_type_core_wp
  let _ := @lk_tc_infer_wp; let _ := @lk_tc_check_wp
  let _ := @lean__tc_reduce_recursor_wp; let _ := @lean__tc_mk_nullary_cnstr_wp
  let _ := @lean__tc_quot_reduce_rec_wp; let _ := @lk_tc_reduce_recursor_wp
  let _ := @lk_tc_quot_reduce_rec_wp; let _ := @lk_tc_mk_nullary_cnstr_wp
  let _ := @lean__tc_is_def_eq_args_wp; let _ := @lean__tc_is_def_eq_offset_wp
  let _ := @lean__tc_is_def_eq_wp; let _ := @lk_tc_is_def_eq_args_wp
  let _ := @lk_tc_is_def_eq_offset_wp; let _ := @lk_tc_is_def_eq_wp
  trivial

#assert_std3 lkTcCoreWpPart1_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
