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
# Core TypeChecker FrameCalc WP Proofs (`34` Core Cyclic Entrypoints)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`)
FrameCalc `Func.wp Γ` verification for `34` core cyclic `TypeChecker` entrypoints across `Whnf`
(`10`), `Infer` (`8`), `Recursor` (`3`), and `DefEq` (`13`). The cyclic `34`-function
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

/-! ## 1. Compositional Exit-Free CPS & Memory Combinators -/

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

/-- Write two consecutive 64-bit cells at `a` and `a + 8`. -/
@[expose] def mWrPair64 (a v0 v1 : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
    (cell64 a o0 ⋆ cell64 (a + 8#64) o1 ⋆ R) m ∧
    ∀ m', (cell64 a v0 ⋆ cell64 (a + 8#64) v1 ⋆ R) m' → k m'

/-- Read-modify-write 64-bit cell at `a` via `f`, passing old value to `k`. -/
@[expose] def mUpd64 (a : BitVec 64) (f : BitVec 64 → BitVec 64)
    (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 64) (R : Mem 64 → Prop),
    (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a (f old) ⋆ R) m' → k old m'

/-- Dereference `tc->st->rt`. -/
@[expose] def mTcRt (tc : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 st k) m

/-- Dereference `tc->st`, `st->rt`, `st->pool`. -/
@[expose] def mTcStRtPool (tc : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mRd64 tc (fun st => mRd64 st (fun rt => mRd64 (st + 8#64) (fun pool => k st rt pool))) m

/-- Dereference `tc->st`, `st->rt`, `st->pool`, `st->env`. -/
@[expose] def mTcStRtPoolEnv (tc : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mTcStRtPool tc (fun st rt pool => mRd64 (st + 16#64) (fun env => k st rt pool env)) m

abbrev t1 : List Ty := [i64]
abbrev t2 : List Ty := [i64, i64]
abbrev t3 : List Ty := [i64, i64, i64]
abbrev t4 : List Ty := [i64, i64, i64, i64]
abbrev t5 : List Ty := [i64, i64, i64, i64, i64]
abbrev t2i : List Ty := [i64, i64, i32]
abbrev t2ii : List Ty := [i64, i64, i32, i32]
abbrev t2iii : List Ty := [i64, i64, i32, i32, i32]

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
abbrev cOom (Γc : Env) (tc : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cErr Γc tc 15#32 0#64 0#64 0#64 k
abbrev cWhnf (Γc : Env) (tc e : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_whnf" t2 t1 (tc, e, ()) (fun r => k r.1)
abbrev cWhnfCore (Γc : Env) (tc e : BitVec 64) (cr cp : BitVec 32)
    (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_whnf_core" t2ii t1 (tc, e, cr, cp, ()) (fun r => k r.1)
abbrev cWhnfCoreCached (Γc : Env) (tc e : BitVec 64) (cr cp cache : BitVec 32)
    (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_whnf_core_cached" t2iii t1 (tc, e, cr, cp, cache, ()) (fun r => k r.1)
abbrev cInfer (Γc : Env) (tc e : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_infer" t2 t1 (tc, e, ()) (fun r => k r.1)
abbrev cInferCore (Γc : Env) (tc e : BitVec 64) (io : BitVec 32)
    (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_infer_type_core" t2i t1 (tc, e, io, ()) (fun r => k r.1)
abbrev cDefEq (Γc : Env) (tc t s : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) (fun r => k r.1)
abbrev cDefEqCore (Γc : Env) (tc t s : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) :
    Mem 64 → Prop := cCall Γc "lk_tc_is_def_eq_core" t3 [i32] (tc, t, s, ()) (fun r => k r.1)
abbrev cEnsureSort (Γc : Env) (tc e s : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) :
    Mem 64 → Prop := cCall Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e, s, ()) (fun r => k r.1)
abbrev cEnsurePi (Γc : Env) (tc e s : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) :
    Mem 64 → Prop := cCall Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e, s, ()) (fun r => k r.1)
abbrev cIsProp (Γc : Env) (tc e : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_tc_is_prop" t2 [i32] (tc, e, ()) (fun r => k r.1)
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

/-- Helper specification for `ScopedRecDepth` entry (checks `diag.err`, `rec_depth < max_rec_depth`,
and `fuel ≠ 0`, bumping `rec_depth` and decrementing `fuel`). -/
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

/-- Helper specification for `ScopedRecDepth` destructor (`tc->rec_depth -= 1`). -/
@[expose] def scopedRecDepthExit (tc : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  mUpd64 (tc + 48#64) (fun rd => rd - 1#64) (fun _ => k) m

/-- Helper specification for `ScopedU64Vec::collect_app_args(e)` on fresh empty vector. -/
@[expose] def collectAppArgsSpec (Γc : Env) (mh e : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_expr_get_app_num_args" [i64] i64 (e, ()) (fun n m1 =>
    if n = 0#64 then k 0#64 0#64 e m1
    else
      cCall1 Γc "lk_tc_u64_vec_alloc" [i64, i64, i64] i64 (mh, 0#64, n, ()) (fun raw m2 =>
        if raw = 0#64 then k 0#64 0#64 0#64 m2
        else
          cCall1 Γc "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] i64 (e, raw, n, ())
            (fun hd m3 => k raw n hd m3) m2) m1) m

end

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

local macro "crexit" hs:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _, hkr⟩ := $hs; sym => fsteps; ftactic => apply hkr; framecalc))

local macro "coom" hsub:ident hs:ident : tactic =>
  `(tactic| (sym => fsteps; ftactic => cstep0 $hsub $hs; sym => fsteps))

local macro "cdec1" hsub:ident hs:ident : tactic =>
  `(tactic| (sym => fsteps; ftactic => cdec $hsub $hs; sym => fsteps))

local macro "cdec2" hsub:ident hs:ident : tactic =>
  `(tactic| (sym => fsteps; ftactic => cdec $hsub $hs; cdec $hsub $hs; sym => fsteps))

local macro "cret1" hsub:ident hs:ident : tactic =>
  `(tactic| (sym => fsteps; ftactic => cstep1 $hsub $hs r; sym => fsteps))
local macro "ciL" h:ident c:ident : tactic =>
  `(tactic| (rw [ite_eq_left $c] at $h:ident; subst $c; sym => fsteps))
local macro "ciO" s:ident h:ident c:ident : tactic =>
  `(tactic| (rw [ite_eq_left $c] at $h:ident; subst $c; coom $s $h))
local macro "ciD" s:ident h:ident c:ident : tactic =>
  `(tactic| (rw [ite_eq_left $c] at $h:ident; subst $c; cdec1 $s $h))
local macro "ciR" h:ident c:ident : tactic =>
  `(tactic| (rw [ite_eq_right $c] at $h:ident; cnot $c))

/-! ## 2. `Whnf.lean` FrameCalc WP Specs & Proofs (`10` Core Entrypoints) -/

public section

@[expose] def lkTcEnsureSortCoreSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, s, ()) m Q _ =>
    cTag Γc e (fun t m1 =>
      if t = 3#32 then cInc Γc e (fun m2 => Q (e, ()) m2) m1
      else cWhnf Γc tc e (fun nw m2 =>
        if nw = 0#64 then Q (0#64, ()) m2
        else cTag Γc nw (fun t2 m3 =>
          if t2 = 3#32 then Q (nw, ()) m3
          else mTcRt tc (fun rt =>
            cDec Γc rt nw (cErr Γc tc 7#32 s 0#64 0#64 (fun m4 => Q (0#64, ()) m4))) m3) m2) m1) m

@[expose] def lkTcEnsurePiCoreSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, s, ()) m Q _ =>
    cTag Γc e (fun t m1 =>
      if t = 7#32 then cInc Γc e (fun m2 => Q (e, ()) m2) m1
      else cWhnf Γc tc e (fun nw m2 =>
        if nw = 0#64 then Q (0#64, ()) m2
        else cTag Γc nw (fun t2 m3 =>
          if t2 = 7#32 then Q (nw, ()) m3
          else mTcRt tc (fun rt =>
            cDec Γc rt nw (cErr Γc tc 6#32 s 0#64 0#64 (fun m4 => Q (0#64, ()) m4))) m3) m2) m1) m

@[expose] def lkTcEnsureSortSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, s, ()) m Q _ => cEnsureSort Γc tc e s (fun r m' => Q (r, ()) m') m

@[expose] def lkTcEnsurePiSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, s, ()) m Q _ => cEnsurePi Γc tc e s (fun r m' => Q (r, ()) m') m

@[expose] def lkTcEnsureTypeSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    cInfer Γc tc e (fun ty m1 =>
      if ty = 0#64 then Q (0#64, ()) m1
      else mTcRt tc (fun rt =>
        cEnsureSort Γc tc ty e (fun s =>
        cDec Γc rt ty (fun m' => Q (s, ()) m'))) m1) m

@[expose] def lkTcIsPropSpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (tc, e, ()) m Q _ =>
    cInfer Γc tc e (fun ty m1 =>
      if ty = 0#64 then Q (2#32, ()) m1
      else mTcRt tc (fun rt =>
        cEnsureSort Γc tc ty ty (fun s m2 =>
          if s = 0#64 then cDec Γc rt ty (fun m' => Q (2#32, ()) m') m2
          else cGet Γc s 0#32 (fun u =>
            cCall1 Γc "lk_level_normalizes_to_zero" [i64, i64] i32 (rt, u, ()) (fun z m3 =>
              if z = 2#32 then
                cOom Γc tc (cDec Γc rt s (cDec Γc rt ty (fun m' => Q (2#32, ()) m'))) m3
              else
                cDec Γc rt s (cDec Γc rt ty (fun m' =>
                  Q (if z ≠ 0#32 then 1#32 else 0#32, ()) m')) m3)) m2)) m1) m

@[expose] def lkTcWhnfFvarSpec (Γc : Env) : Spec [i64, i64, i32, i32] [i64] :=
  fun (tc, e, cr, cp, ()) m Q _ =>
    cCall1 Γc "lk_lctx_whnf_fvar" [i64, i64] i64 (tc + 8#64, e, ()) (fun v m1 =>
      if v ≠ 0#64 then
        mTcRt tc (fun rt =>
          cWhnfCore Γc tc v cr cp (fun r => cDec Γc rt v (fun m' => Q (r, ()) m'))) m1
      else cInc Γc e (fun m' => Q (e, ()) m') m1) m

@[expose] def lkTcReduceProjSpec (Γc : Env) : Spec [i64, i64, i32, i32] [i64] :=
  fun (tc, e, cr, cp, ()) m Q _ =>
    cGet Γc e 1#32 (fun idxNat =>
    cCall1 Γc "lk_tc_to_proj_idx" [i64] i64 (idxNat, ()) (fun idx m1 =>
      if idx = 0xFFFFFFFFFFFFFFFF#64 then Q (0#64, ()) m1
      else cGet Γc e 2#32 (fun inner m2 =>
        let afterC (c : BitVec 64) (m3 : Mem 64) : Prop :=
          if c = 0#64 then Q (0#64, ()) m3
          else mTcRt tc (fun rt =>
            cGet Γc e 0#32 (fun sn =>
            cCall1 Γc "lk_tc_reduce_proj_core" [i64, i64, i64, i64] i64 (tc, c, sn, idx, ())
              (fun r => cDec Γc rt c (fun m' => Q (r, ()) m')))) m3
        if cp ≠ 0#32 then cWhnfCore Γc tc inner cr cp afterC m2
        else cWhnf Γc tc inner afterC m2) m1)) m

/-- Loop-invariant CPS step for `lk_tc_whnf_core_beta` peeling leading `LK_EXPR_LAM` binders. -/
@[expose] def lkTcWhnfBetaLoop (Γc : Env) (tc rt revArgs numArgs : BitVec 64)
    (cr cp : BitVec 32) (Q : Post [i64]) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, curF, mCnt, m =>
    let finish (m1 : Mem 64) : Prop :=
      cGet Γc curF 2#32 (fun body =>
      cCall1 Γc "lk_expr_instantiate" [i64, i64, i64, i64] i64
        (rt, body, mCnt, revArgs + (numArgs - mCnt) * 8#64, ()) (fun inst m2 =>
        if inst = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m2
        else cCall1 Γc "lk_apply_rev_args" [i64, i64, i64, i64] i64
          (rt, inst, revArgs, numArgs - mCnt, ()) (fun appE m3 =>
          if appE = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m3
          else cWhnfCoreCached Γc tc appE cr cp 0#32
            (fun r => cDec Γc rt appE (fun m' => Q (r, ()) m')) m3) m2)) m1
    cGet Γc curF 2#32 (fun bd =>
    cTag Γc bd (fun t m1 =>
      if t = 6#32 then
        if mCnt.ult numArgs = true then
          cGet Γc curF 2#32 (fun nxt => lkTcWhnfBetaLoop Γc tc rt revArgs numArgs cr cp Q n
            nxt (mCnt + 1#64)) m1
        else finish m1
      else finish m1)) m

@[expose] def lkTcWhnfCoreBetaSpec (Γc : Env) : Spec [i64, i64, i64, i64, i32, i32] [i64] :=
  fun (tc, fLam, revArgs, numArgs, cr, cp, ()) m Q _ =>
    mTcRt tc (fun rt m0 =>
      ∃ n : Nat, lkTcWhnfBetaLoop Γc tc rt revArgs numArgs cr cp Q n fLam 1#64 m0) m

/-- Fuel-bounded `while (1)` reduction loop of `lk_tc_whnf`. -/
@[expose] def lkTcWhnfLoop (Γc : Env) (tc st rt pool e : BitVec 64) (Q : Post [i64]) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, t, m =>
    cWhnfCore Γc tc t 0#32 0#32 (fun t1 m1 =>
      if t1 = 0#64 then cDec Γc rt t (fun m' => Q (0#64, ()) m') m1
      else cCall1 Γc "lk_tc_reduce_nat" [i64, i64] i64 (tc, t1, ()) (fun v m2 =>
        mRd32 (tc + 72#64) (fun err m2' =>
          if err ≠ 0#32 then
            (if v ≠ 0#64 then cDec Γc rt v else id)
              (cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (0#64, ()) m'))) m2'
          else if v ≠ 0#64 then
            cCall1 Γc "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
              (rt, pool, st + 112#64, e, v, ()) (fun ins m3 =>
              if ins = 2#32 then
                cDec Γc rt v (cOom Γc tc (cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (0#64, ()) m'))))
                  m3
              else cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (v, ()) m')) m3) m2'
          else cCall1 Γc "lk_tc_unfold_definition" [i64, i64] i64 (tc, t1, ()) (fun nxt m3 =>
            mRd32 (tc + 72#64) (fun err2 m3' =>
              if err2 ≠ 0#32 then
                (if nxt ≠ 0#64 then cDec Γc rt nxt else id)
                  (cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (0#64, ()) m'))) m3'
              else if nxt ≠ 0#64 then
                ∃ (fl : BitVec 64) (Rfl : Mem 64 → Prop),
                  (cell64 (tc + 64#64) fl ⋆ Rfl) m3' ∧
                  if fl = 0#64 then
                    cDec Γc rt nxt (cErr Γc tc 17#32 0#64 0#64 0#64
                      (cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (0#64, ()) m')))) m3'
                  else
                    ∀ m4, (cell64 (tc + 64#64) (fl - 1#64) ⋆ Rfl) m4 →
                      cDec Γc rt t (cDec Γc rt t1 (lkTcWhnfLoop Γc tc st rt pool e Q n nxt)) m4
              else
                cCall1 Γc "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
                  (rt, pool, st + 112#64, e, t1, ()) (fun ins m4 =>
                  if ins = 2#32 then
                    cOom Γc tc (cDec Γc rt t1 (cDec Γc rt t (fun m' => Q (0#64, ()) m'))) m4
                  else cDec Γc rt 1#64 (cDec Γc rt t (fun m' => Q (t1, ()) m')) m4) m3') m3) m2')
          m2) m1) m

/-- Continuation of `lk_tc_whnf` after `fvar` / easy-tag bypass. -/
@[expose] def lkTcWhnfAfterFvar (Γc : Env) (tc e : BitVec 64) (Q : Post [i64]) (m2 : Mem 64) :
    Prop :=
  cCall0 Γc "lk_tc_sync_env" [i64] (tc, ()) (
  mTcStRtPool tc (fun st rt pool =>
  cCall1 Γc "lk_expr_map_find" [i64, i64, i64, i64] i64
    (rt, pool, st + 112#64, e, ()) (fun hit m3 =>
    if hit = 2#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m3
    else if hit ≠ 0#64 then cInc Γc hit (fun m' => Q (hit, ()) m') m3
    else
      let runLoop (m4 : Mem 64) : Prop :=
        cInc Γc e (fun m5 => ∃ n : Nat, lkTcWhnfLoop Γc tc st rt pool e Q n e m5) m4
      mRd64 (tc + 104#64) (fun hooks m4 =>
        if hooks ≠ 0#64 then
          cCall1 Γc "lk_tc_accel_dispatch" [i64, i64] i64 (tc, e, ()) (fun ar =>
          mRd32 (tc + 72#64) (fun errA m5 =>
            if errA ≠ 0#32 then
              (if ar ≠ 0#64 then cDec Γc rt ar else id) (fun m' => Q (0#64, ()) m') m5
            else if ar ≠ 0#64 then
              cCall1 Γc "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
                (rt, pool, st + 112#64, e, ar, ()) (fun ins m6 =>
                if ins = 2#32 then
                  cDec Γc rt ar (cOom Γc tc (fun m' => Q (0#64, ()) m')) m6
                else Q (ar, ()) m6) m5
            else runLoop m5)) m4
        else runLoop m4) m3))) m2

@[expose] def lkTcWhnfSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    mRd32 (tc + 72#64) (fun err0 m0 =>
      if err0 ≠ 0#32 then Q (0#64, ()) m0
      else cTag Γc e (fun tag m1 =>
        if tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32 then
          cInc Γc e (fun m' => Q (e, ()) m') m1
        else if tag = 10#32 then
          cGet Γc e 1#32 (fun inner => cWhnf Γc tc inner (fun r m' => Q (r, ()) m')) m1
        else if tag = 1#32 then
          cCall1 Γc "lk_lctx_is_let_fvar" [i64, i64] i32 (tc + 8#64, e, ()) (fun il m2 =>
            if il = 0#32 then cInc Γc e (fun m' => Q (e, ()) m') m2
            else lkTcWhnfAfterFvar Γc tc e Q m2) m1
        else lkTcWhnfAfterFvar Γc tc e Q m1) m0) m

theorem lk_tc_ensure_sort_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsureSortCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_ensure_sort_core.body xs m Q X := by
  dsimp [lk_tc_ensure_sort_core]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_sort_core_body; dsimp only [lkTcEnsureSortCoreSpec] at h
  cstep1 hsub h t; by_cases ht : t = 3#32; · rw [ite_eq_left ht] at h; subst ht; coom hsub h
  rw [ite_eq_right ht] at h; sym => fsteps; ftactic =>
    cstep1 hsub h nw; by_cases hnw : nw = 0#64; · ciL h hnw
    rw [ite_eq_right hnw] at h; sym => fsteps; ftactic =>
      cstep1 hsub h t2; by_cases ht2 : t2 = 3#32; · ciL h ht2
      rw [ite_eq_right ht2] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩
      sym => fsteps; ftactic => clear hm1 hm2; cdec hsub h; cstep0 hsub h; sym => fsteps

theorem lk_tc_ensure_pi_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsurePiCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_ensure_pi_core.body xs m Q X := by
  dsimp [lk_tc_ensure_pi_core]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_pi_core_body; dsimp only [lkTcEnsurePiCoreSpec] at h
  cstep1 hsub h t; by_cases ht : t = 7#32; · rw [ite_eq_left ht] at h; subst ht; coom hsub h
  rw [ite_eq_right ht] at h; sym => fsteps; ftactic =>
    cstep1 hsub h nw; by_cases hnw : nw = 0#64; · ciL h hnw
    rw [ite_eq_right hnw] at h; sym => fsteps; ftactic =>
      cstep1 hsub h t2; by_cases ht2 : t2 = 7#32; · ciL h ht2
      rw [ite_eq_right ht2] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩
      sym => fsteps; ftactic => clear hm1 hm2; cdec hsub h; cstep0 hsub h; sym => fsteps

theorem lk_tc_ensure_sort_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsureSortSpec Γc xs m Q X → Func.wp Γ lk_tc_ensure_sort.body xs m Q X := by
  dsimp [lk_tc_ensure_sort]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_sort_body; dsimp only [lkTcEnsureSortSpec] at h
  cstep1 hsub h r; sym => fsteps

theorem lk_tc_ensure_pi_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsurePiSpec Γc xs m Q X → Func.wp Γ lk_tc_ensure_pi.body xs m Q X := by
  dsimp [lk_tc_ensure_pi]; rintro ⟨tc, e, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_pi_body; dsimp only [lkTcEnsurePiSpec] at h
  cstep1 hsub h r; sym => fsteps

theorem lk_tc_ensure_type_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcEnsureTypeSpec Γc xs m Q X → Func.wp Γ lk_tc_ensure_type.body xs m Q X := by
  dsimp [lk_tc_ensure_type]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_ensure_type_body; dsimp only [lkTcEnsureTypeSpec] at h
  cstep1 hsub h ty; by_cases h0 : ty = 0#64; · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩
  sym => fsteps; ftactic => clear hm1 hm2; cstep1 hsub h s; cdec hsub h; sym => fsteps

theorem lk_tc_is_prop_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsPropSpec Γc xs m Q X → Func.wp Γ lk_tc_is_prop.body xs m Q X := by
  dsimp [lk_tc_is_prop]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_prop_body; dsimp only [lkTcIsPropSpec] at h
  cstep1 hsub h ty; by_cases hty : ty = 0#64; · rw [ite_eq_left hty] at h; subst hty; sym => fsteps
  rw [ite_eq_right hty] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩
  sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h s; by_cases hs : s = 0#64
    · rw [ite_eq_left hs] at h; subst hs; cdec1 hsub h
    rw [ite_eq_right hs] at h; sym => fsteps; ftactic =>
      cstep1 hsub h u; cstep1 hsub h z; by_cases hz2 : z = 2#32
      · rw [ite_eq_left hz2] at h; subst hz2; sym => fsteps; ftactic =>
          cstep0 hsub h; cdec hsub h; cdec hsub h; sym => fsteps
      rw [ite_eq_right hz2] at h; by_cases hz0 : z ≠ 0#32
      · rw [ite_eq_left hz0] at h; cdec2 hsub h
      · rw [ite_eq_right hz0] at h; cnot hz0; cdec2 hsub h

theorem lk_tc_whnf_fvar_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfFvarSpec Γc xs m Q X → Func.wp Γ lk_tc_whnf_fvar.body xs m Q X := by
  dsimp [lk_tc_whnf_fvar]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_fvar_body; dsimp only [lkTcWhnfFvarSpec] at h
  sym => fsteps; ftactic =>
    cstep1 hsub h v; by_cases hv : v ≠ 0#64
    · rw [ite_eq_left hv] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩
      sym => fsteps; ftactic => clear hm1 hm2; cstep1 hsub h r; cdec hsub h; sym => fsteps
    · rw [ite_eq_right hv] at h; cnot hv; coom hsub h

theorem lk_tc_reduce_proj_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcReduceProjSpec Γc xs m Q X → Func.wp Γ lk_tc_reduce_proj.body xs m Q X := by
  dsimp [lk_tc_reduce_proj]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_reduce_proj_body; dsimp only [lkTcReduceProjSpec] at h
  cstep1 hsub h idxNat; cstep1 hsub h idx; by_cases hbad : idx = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hbad] at h; subst hbad; sym => fsteps
  rw [ite_eq_right hbad] at h; sym => fsteps; ftactic =>
    cstep1 hsub h inner
    refine wp_join_group (fun (c, ()) m3 =>
      if c = 0#64 then Q (0#64, ()) m3
      else mTcRt tc (fun rt => cGet Γc e 0#32 (fun sn =>
        cCall1 Γc "lk_tc_reduce_proj_core" [i64, i64, i64, i64] i64 (tc, c, sn, idx, ())
          (fun r => cDec Γc rt c (fun m' => Q (r, ()) m')))) m3) ?_ ?_
    · rintro _ ⟨c, ⟨⟩⟩ m3 hpc; dsimp only [Blocks.get] at hpc ⊢
      by_cases hc0 : c = 0#64; · rw [ite_eq_left hc0] at hpc; subst hc0; sym => fsteps
      rw [ite_eq_right hc0] at hpc; rcases hpc with ⟨st, R1, hm1, rt, R2, hm2, hpc⟩
      sym => fsteps; ftactic =>
        clear hm1 hm2; cstep1 hsub hpc sn; cstep1 hsub hpc r; cdec hsub hpc; sym => fsteps
    · intro J hJ; by_cases hcp : cp ≠ 0#32
      · rw [ite_eq_left hcp] at h; sym => fsteps; ftactic => cstep1 hsub h c; exact hJ (c, ()) _ h
      · ciR h hcp; sym => fsteps; ftactic => cstep1 hsub h c; exact hJ (c, ()) _ h

theorem lk_tc_whnf_core_beta_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfCoreBetaSpec Γc xs m Q X →
      Func.wp Γ lk_tc_whnf_core_beta.body xs m Q X := by
  dsimp [lk_tc_whnf_core_beta]; rintro ⟨tc, fLam, revArgs, numArgs, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_core_beta_body; dsimp only [lkTcWhnfCoreBetaSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, n0, hn0⟩; sym => fsteps_nogrp; ftactic =>
    clear hm1 hm2
    refine wp_while_record_mem (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
      (fun s => (s.2.1, s.2.2, ())) (fun s => s.1)
      (fun s ml => lkTcWhnfBetaLoop Γc tc rt revArgs numArgs cr cp Q s.1 s.2.1 s.2.2 ml)
      (fun L hL => hL (n0, fLam, 1#64) _ hn0) ?_
    rintro L ⟨n, curF, mCnt⟩ ml hInv ih; dsimp only [Blocks.get]
    cases n with | zero => exact hInv.elim | succ n =>
    dsimp only [lkTcWhnfBetaLoop] at hInv
    refine wp_join_group (fun () m1 =>
      cGet Γc curF 2#32 (fun body =>
      cCall1 Γc "lk_expr_instantiate" [i64, i64, i64, i64] i64
        (rt, body, mCnt, revArgs + (numArgs - mCnt) * 8#64, ()) (fun inst m2 =>
        if inst = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m2
        else cCall1 Γc "lk_apply_rev_args" [i64, i64, i64, i64] i64
          (rt, inst, revArgs, numArgs - mCnt, ()) (fun appE m3 =>
          if appE = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m3
          else cWhnfCoreCached Γc tc appE cr cp 0#32 (fun r =>
            cDec Γc rt appE (fun m' => Q (r, ()) m')) m3) m2)) m1) ?_ ?_
    · rintro _ ⟨⟩ m1 hf; dsimp only [Blocks.get]; cstep1 hsub hf body; sym => fsteps; ftactic =>
        cstep1 hsub hf inst; by_cases hi0 : inst = 0#64; · ciO hsub hf hi0
        rw [ite_eq_right hi0] at hf; sym => fsteps; ftactic =>
          cstep1 hsub hf appE; by_cases ha0 : appE = 0#64; · ciO hsub hf ha0
          rw [ite_eq_right ha0] at hf; sym => fsteps; ftactic =>
            cstep1 hsub hf r; cdec hsub hf; sym => fsteps
    · intro J hJ; cstep1 hsub hInv bd; cstep1 hsub hInv t; by_cases ht : t = 6#32
      · rw [ite_eq_left ht] at hInv; subst ht; cases hlt : mCnt.ult numArgs
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hInv
          sym => fsteps; ftactic => exact hInv
        · simp only [hlt, ↓reduceIte] at hInv; sym => fsteps; ftactic =>
            cstep1 hsub hInv nxt; sym => fsteps; ftactic =>
              exact ih (n, nxt, mCnt + 1#64) _ (Nat.lt_succ_self n) hInv
      · rw [ite_eq_right ht] at hInv; sym => fsteps; ftactic => exact hInv

theorem lk_tc_whnf_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcWhnfSpec Γc xs m Q X → Func.wp Γ lk_tc_whnf.body xs m Q X := by
  dsimp [lk_tc_whnf]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_whnf_body; dsimp only [lkTcWhnfSpec] at h
  rcases h with ⟨err0, R0, hm0, h⟩
  by_cases herr0 : err0 ≠ 0#32; · rw [ite_eq_left herr0] at h; sym => fsteps
  rw [ite_eq_right herr0] at h; cnot herr0; sym => fsteps; ftactic =>
    clear hm0; cstep1 hsub h tag
    refine wp_join_group (fun () m1 => cInc Γc e (fun m' => Q (e, ()) m') m1)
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
        cstep1 hsub h inner; cstep1 hsub h r; sym => fsteps
    rw [ite_eq_right hmd] at h; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun () m2 => lkTcWhnfAfterFvar Γc tc e Q m2) ?_ ?_
      · rintro _ ⟨⟩ m2 hp; dsimp only [Blocks.get, lkTcWhnfAfterFvar] at hp ⊢
        cstep0 hsub hp; rcases hp with ⟨st, R1, hm1, rt, R2, hm2, pool, R3, hm3, hp⟩
        sym => fsteps; ftactic =>
          clear hm1 hm2 hm3; cstep1 hsub hp hit
          by_cases hoom : hit = 2#64; · rw [ite_eq_left hoom] at hp; subst hoom; coom hsub hp
          rw [ite_eq_right hoom] at hp; by_cases hhit : hit ≠ 0#64
          · rw [ite_eq_left hhit] at hp; coom hsub hp
          rw [ite_eq_right hhit] at hp; cnot hhit; sym => fsteps_nogrp; ftactic =>
            let Ploop (m4 : Mem 64) : Prop :=
              cInc Γc e (fun m5 => ∃ n : Nat, lkTcWhnfLoop Γc tc st rt pool e Q n e m5) m4
            refine wp_join_group (fun () m4 => Ploop m4) ?_ ?_
            · rintro _ ⟨⟩ m4 hl; dsimp only [Blocks.get, Ploop] at hl ⊢
              cstep0 hsub hl; rcases hl with ⟨n0, hn0⟩; sym => fsteps_nogrp; ftactic =>
                refine wp_while_record_mem (ts := [i64, i64]) (α := Nat × BitVec 64)
                  (fun s => (rt, s.2, ())) (fun s => s.1)
                  (fun s ml => lkTcWhnfLoop Γc tc st rt pool e Q s.1 s.2 ml)
                  (fun L hL => hL (n0, e) _ hn0) ?_
                rintro L ⟨n, t⟩ ml hInv ih; dsimp only [Blocks.get]
                cases n with | zero => exact hInv.elim | succ n =>
                dsimp only [lkTcWhnfLoop] at hInv; sym => fsteps; ftactic =>
                cstep1 hsub hInv t1; by_cases ht1 : t1 = 0#64
                · rw [ite_eq_left ht1] at hInv; subst ht1; cdec1 hsub hInv
                rw [ite_eq_right ht1] at hInv; sym => fsteps; ftactic =>
                  cstep1 hsub hInv v; rcases hInv with ⟨err, Re, hme, hInv⟩
                  by_cases hev : err ≠ 0#32
                  · rw [ite_eq_left hev] at hInv; sym => fsteps_nogrp; ftactic =>
                      clear hme
                      refine wp_join_group (fun () m' =>
                        cDec Γc rt t1 (cDec Γc rt t (fun m'' => Q (0#64, ()) m'')) m')
                        (fun _ _ _ hd => by
                          dsimp only [Blocks.get]; cdec hsub hd; cdec hsub hd; sym => fsteps) ?_
                      intro J hJ; by_cases hv0 : v ≠ 0#64
                      · rw [ite_eq_left hv0] at hInv; sym => fsteps; ftactic =>
                          cdec hsub hInv; exact hJ () _ hInv
                      · ciR hInv hv0; sym => fsteps; ftactic => exact hInv
                  rw [ite_eq_right hev] at hInv; cnot hev; by_cases hv0 : v ≠ 0#64
                  · rw [ite_eq_left hv0] at hInv; sym => fsteps; ftactic =>
                      clear hme; cstep1 hsub hInv ins; by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2] at hInv; subst hi2; sym => fsteps; ftactic =>
                          cdec hsub hInv; cstep0 hsub hInv
                          cdec hsub hInv; cdec hsub hInv; sym => fsteps
                      · rw [ite_eq_right hi2] at hInv; cdec2 hsub hInv
                  rw [ite_eq_right hv0] at hInv; cnot hv0; sym => fsteps; ftactic =>
                    clear hme; cstep1 hsub hInv nxt; rcases hInv with ⟨err2, Re2, hme2, hInv⟩
                    by_cases he2 : err2 ≠ 0#32
                    · rw [ite_eq_left he2] at hInv; sym => fsteps_nogrp; ftactic =>
                        clear hme2
                        refine wp_join_group (fun () m' =>
                          cDec Γc rt t1 (cDec Γc rt t (fun m'' => Q (0#64, ()) m'')) m')
                          (fun _ _ _ hd => by
                            dsimp only [Blocks.get]; cdec hsub hd; cdec hsub hd; sym => fsteps) ?_
                        intro J hJ; by_cases hn0 : nxt ≠ 0#64
                        · rw [ite_eq_left hn0] at hInv; sym => fsteps; ftactic =>
                            cdec hsub hInv; exact hJ () _ hInv
                        · ciR hInv hn0; sym => fsteps; ftactic => exact hInv
                    rw [ite_eq_right he2] at hInv; cnot he2; by_cases hn0 : nxt ≠ 0#64
                    · rw [ite_eq_left hn0] at hInv; rcases hInv with ⟨fl, Rfl, hmfl, hInv⟩
                      by_cases hfl0 : fl = 0#64
                      · rw [ite_eq_left hfl0] at hInv; subst hfl0; sym => fsteps; ftactic =>
                          clear hme2 hmfl; cdec hsub hInv; cstep0 hsub hInv
                          cdec hsub hInv; cdec hsub hInv; sym => fsteps
                      · rw [ite_eq_right hfl0] at hInv; sym => fsteps; ftactic =>
                          clear hme2; refine wp_cCall hsub (hInv _ (by framecalc)) ?_
                          clear hInv; rintro _ _ hstep; cdec hsub hstep
                          exact ih (n, nxt) _ (Nat.lt_succ_self n) hstep
                    rw [ite_eq_right hn0] at hInv; cnot hn0; sym => fsteps; ftactic =>
                      clear hme2; cstep1 hsub hInv ins; by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2] at hInv; subst hi2; sym => fsteps; ftactic =>
                          cstep0 hsub hInv; cdec hsub hInv; cdec hsub hInv; sym => fsteps
                      · rw [ite_eq_right hi2] at hInv; cdec2 hsub hInv
            · intro J hJ; rcases hp with ⟨hooks, Rh, hmh, hp⟩; by_cases hhk : hooks ≠ 0#64
              · rw [ite_eq_left hhk] at hp; sym => fsteps; ftactic =>
                  clear hmh; cstep1 hsub hp ar; rcases hp with ⟨errA, ReA, hmeA, hp⟩
                  by_cases hea : errA ≠ 0#32
                  · rw [ite_eq_left hea] at hp; sym => fsteps_nogrp; ftactic =>
                      clear hmeA
                      refine wp_join_group (fun () m' => Q (0#64, ()) m')
                        (fun _ _ _ hq => by sym => fsteps) ?_
                      intro J2 hJ2; by_cases har0 : ar ≠ 0#64
                      · rw [ite_eq_left har0] at hp; sym => fsteps; ftactic =>
                          cdec hsub hp; exact hJ2 () _ hp
                      · rw [ite_eq_right har0] at hp; cnot har0; sym => fsteps; ftactic => exact hp
                  rw [ite_eq_right hea] at hp; cnot hea; by_cases har0 : ar ≠ 0#64
                  · rw [ite_eq_left har0] at hp; sym => fsteps; ftactic =>
                      clear hmeA; cstep1 hsub hp ins; by_cases hi2 : ins = 2#32
                      · rw [ite_eq_left hi2] at hp; subst hi2; sym => fsteps; ftactic =>
                          cdec hsub hp; cstep0 hsub hp; sym => fsteps
                      · rw [ite_eq_right hi2] at hp; sym => fsteps
                  · rw [ite_eq_right har0] at hp; cnot har0; sym => fsteps; ftactic =>
                      clear hmeA; exact hp
              · rw [ite_eq_right hhk] at hp; cnot hhk; sym => fsteps; ftactic => clear hmh; exact hp
      · intro J hJ; by_cases hfv : tag = 1#32
        · rw [ite_eq_left hfv] at h; subst hfv; sym => fsteps; ftactic =>
            cstep1 hsub h il; by_cases hil : il = 0#32
            · rw [ite_eq_left hil] at h; subst hil; coom hsub h
            · rw [ite_eq_right hil] at h; sym => fsteps; ftactic => exact h
        · rw [ite_eq_right hfv] at h; sym => fsteps; ftactic => exact h

/-! ## 3. `Infer.lean` FrameCalc WP Specs & Proofs (`8` Core Entrypoints) -/

@[expose] def lkTcInferFvarSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    cCall1 Γc "lk_lctx_find_decl_fvar" [i64, i64] i64 (tc + 8#64, e, ()) (fun d m1 =>
      if d = 0#64 then cErr Γc tc 13#32 e 0#64 0#64 (fun m' => Q (0#64, ()) m') m1
      else cGet Γc d 3#32 (fun ty => cInc Γc ty (fun m' => Q (ty, ()) m')) m1) m

@[expose] def lkTcInferLitSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    let mkTy (lit : BitVec 64) (m2 : Mem 64) : Prop :=
      mTcRt tc (fun rt =>
      cCall1 Γc "lk_lit_type" [i64, i64] i64 (rt, lit, ()) (fun ty m3 =>
        if ty = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m3
        else Q (ty, ()) m3)) m2
    cGet Γc e 0#32 (fun lit =>
    cTag Γc lit (fun t m1 =>
      if t = 0#32 then
        cGet Γc lit 0#32 (fun nv =>
        cCall1 Γc "lk_nat_size_in_bytes" [i64] i64 (nv, ()) (fun nb =>
        cCall1 Γc "lk_tc_check_nat_size" [i64, i64] i32 (tc, nb, ()) (fun ok m2 =>
          if ok = 0#32 then Q (0#64, ()) m2 else mkTy lit m2))) m1
      else mkTy lit m1)) m

/-- Level-list checking loop of `lk_tc_infer_constant`. -/
@[expose] def lkTcCheckLevelsLoop (Γc : Env) (tc : BitVec 64) (onOk : Mem 64 → Prop)
    (Q : Post [i64]) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cur, m =>
    if (cur &&& 1#64) = 0#64 then
      cCall1 Γc "lk_list_head" [i64] i64 (cur, ()) (fun hd =>
      cCall1 Γc "lk_tc_check_level" [i64, i64] i32 (tc, hd, ()) (fun ok m1 =>
        if ok = 0#32 then Q (0#64, ()) m1
        else cCall1 Γc "lk_list_tail" [i64] i64 (cur, ())
          (fun tl => lkTcCheckLevelsLoop Γc tc onOk Q n tl) m1)) m
    else onOk m

/-- Continuation of `lk_tc_infer_constant` after `lk_env_find` returns `ci`. -/
@[expose] def lkTcInferConstAfterCi (Γc : Env) (tc rt pool e nm ls ci : BitVec 64)
    (io : BitVec 32) (Q : Post [i64]) (m1 : Mem 64) : Prop :=
  if ci = 0#64 then cErr Γc tc 1#32 e 0#64 nm (fun m' => Q (0#64, ()) m') m1
  else cCall1 Γc "lk_cinfo_lparams" [i64] i64 (ci, ()) (fun ps =>
    cCall1 Γc "lk_list_length" [i64] i64 (ps, ()) (fun np =>
    cCall1 Γc "lk_list_length" [i64] i64 (ls, ()) (fun nl m2 =>
      if np ≠ nl then cErr Γc tc 13#32 e 0#64 nm (fun m' => Q (0#64, ()) m') m2
      else
        let instTy (m3 : Mem 64) : Prop :=
          cCall1 Γc "lk_cinfo_type" [i64] i64 (ci, ()) (fun cty =>
          cCall1 Γc "lk_expr_instantiate_lparams" [i64, i64, i64, i64, i64] i64
            (rt, pool, cty, ps, ls, ()) (fun res m4 =>
            if res = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m4
            else Q (res, ()) m4)) m3
        if io = 0#32 then
          let checkPartial (m3 : Mem 64) : Prop :=
            let runLvls (m4 : Mem 64) : Prop :=
              ∃ n : Nat, lkTcCheckLevelsLoop Γc tc instTy Q n ls m4
            cCall1 Γc "lk_cinfo_is_defn" [i64] i32 (ci, ()) (fun isd m4 =>
              if isd ≠ 0#32 then
                cCall1 Γc "lk_cinfo_val" [i64] i64 (ci, ()) (fun dv =>
                cCall1 Γc "lk_defn_val_safety" [i64] i32 (dv, ()) (fun dsf m5 =>
                  if dsf = 2#32 then
                    mRd32 (tc + 32#64) (fun ds m6 =>
                      if ds = 1#32 then
                        cErr Γc tc 13#32 e 0#64 nm (fun m' => Q (0#64, ()) m') m6
                      else runLvls m6) m5
                  else runLvls m5)) m4
              else runLvls m4) m3
          cCall1 Γc "lk_cinfo_is_unsafe" [i64] i32 (ci, ()) (fun isu m3 =>
            if isu ≠ 0#32 then
              mRd32 (tc + 32#64) (fun ds m4 =>
                if ds ≠ 0#32 then
                  cErr Γc tc 13#32 e 0#64 nm (fun m' => Q (0#64, ()) m') m4
                else checkPartial m4) m3
            else checkPartial m3) m2
        else instTy m2))) m1

@[expose] def lkTcInferConstantSpec (Γc : Env) : Spec [i64, i64, i32] [i64] :=
  fun (tc, e, io, ()) m Q _ =>
    mTcStRtPoolEnv tc (fun _ rt pool env =>
    cGet Γc e 0#32 (fun nm =>
    cGet Γc e 1#32 (fun ls =>
      if env ≠ 0#64 then
        cCall1 Γc "lk_env_find" [i64, i64, i64] i64 (pool, env, nm, ())
          (fun ci => lkTcInferConstAfterCi Γc tc rt pool e nm ls ci io Q)
      else lkTcInferConstAfterCi Γc tc rt pool e nm ls 0#64 io Q))) m

@[expose] def lkTcInferLetCheckOneSpec (Γc : Env) : Spec [i64, i64, i64, i64] [i32] :=
  fun (tc, dnm, ty, val, ()) m Q _ =>
    mTcRt tc (fun rt =>
    cInferCore Γc tc ty 0#32 (fun tt m1 =>
      if tt = 0#64 then Q (0#32, ()) m1
      else cEnsureSort Γc tc tt ty (fun ts m2 =>
        if ts = 0#64 then cDec Γc rt tt (fun m' => Q (0#32, ()) m') m2
        else cDec Γc rt ts (
          cInferCore Γc tc val 0#32 (fun vt m3 =>
            if vt = 0#64 then cDec Γc rt tt (fun m' => Q (0#32, ()) m') m3
            else cDefEq Γc tc vt ty (fun eq m4 =>
              if eq = 2#32 then cDec Γc rt vt (cDec Γc rt tt (fun m' => Q (0#32, ()) m')) m4
              else if eq = 0#32 then
                cErr Γc tc 8#32 vt ty dnm
                  (cDec Γc rt vt (cDec Γc rt tt (fun m' => Q (0#32, ()) m'))) m4
              else cDec Γc rt vt (cDec Γc rt tt (fun m' => Q (1#32, ()) m')) m4) m3)) m2) m1)) m

@[expose] def lkTcInferTypeDispatchSpec (Γc : Env) : Spec [i64, i64, i32] [i64] :=
  fun (tc, e, io, ()) m Q _ =>
    mTcRt tc (fun rt =>
    cTag Γc e (fun tag m1 =>
      if tag = 9#32 then
        cCall1 Γc "lk_tc_infer_lit" t2 i64 (tc, e, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 10#32 then
        cGet Γc e 1#32 (fun ch => cInferCore Γc tc ch io (fun r m' => Q (r, ()) m')) m1
      else if tag = 11#32 then
        cCall1 Γc "lk_tc_infer_proj" t2i i64 (tc, e, io, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 1#32 then
        cCall1 Γc "lk_tc_infer_fvar" t2 i64 (tc, e, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 2#32 ∨ tag = 0#32 then
        cErr Γc tc 13#32 e 0#64 0#64 (fun m' => Q (0#64, ()) m') m1
      else if tag = 3#32 then
        cGet Γc e 0#32 (fun u m2 =>
          let mkSort (m3 : Mem 64) : Prop :=
            cInc Γc u (
            cCall1 Γc "lk_level_mk_succ" [i64, i64] i64 (rt, u, ()) (fun su m4 =>
              if su = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m4
              else cCall1 Γc "lk_expr_mk_sort" [i64, i64] i64 (rt, su, ()) (fun r m5 =>
                if r = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m5
                else Q (r, ()) m5) m4)) m3
          if io = 0#32 then
            cCall1 Γc "lk_tc_check_level" [i64, i64] i32 (tc, u, ()) (fun ok m3 =>
              if ok = 0#32 then Q (0#64, ()) m3 else mkSort m3) m2
          else mkSort m2) m1
      else if tag = 4#32 then
        cCall1 Γc "lk_tc_infer_constant" t2i i64 (tc, e, io, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 6#32 then
        cCall1 Γc "lk_tc_infer_lambda" t2i i64 (tc, e, io, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 7#32 then
        cCall1 Γc "lk_tc_infer_pi" t2i i64 (tc, e, io, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 5#32 then
        cCall1 Γc "lk_tc_infer_app" t2i i64 (tc, e, io, ()) (fun r m' => Q (r, ()) m') m1
      else if tag = 8#32 then
        cCall1 Γc "lk_tc_infer_let" t2i i64 (tc, e, io, ()) (fun r m' => Q (r, ()) m') m1
      else cErr Γc tc 13#32 e 0#64 0#64 (fun m' => Q (0#64, ()) m') m1)) m

/-- Cache lookup/dispatch/insert body of `lk_tc_infer_type_core`. -/
@[expose] def lkTcInferCoreCache (Γc : Env) (tc rt pool cache e : BitVec 64) (io : BitVec 32)
    (Q : Post [i64]) (m2 : Mem 64) : Prop :=
  cCall1 Γc "lk_expr_map_find" [i64, i64, i64, i64] i64 (rt, pool, cache, e, ()) (fun hit m3 =>
    if hit = 2#64 then cOom Γc tc (scopedRecDepthExit tc (fun m' => Q (0#64, ()) m')) m3
    else if hit ≠ 0#64 then cInc Γc hit (scopedRecDepthExit tc (fun m' => Q (hit, ()) m')) m3
    else cCall1 Γc "lk_tc_infer_type_dispatch" [i64, i64, i32] i64 (tc, e, io, ()) (fun r m4 =>
      if r = 0#64 then scopedRecDepthExit tc (fun m' => Q (0#64, ()) m') m4
      else cCall1 Γc "lk_expr_map_insert" [i64, i64, i64, i64, i64] i32
        (rt, pool, cache, e, r, ()) (fun ins m5 =>
        if ins = 2#32 then
          cDec Γc rt r (cOom Γc tc (scopedRecDepthExit tc (fun m' => Q (0#64, ()) m'))) m5
        else scopedRecDepthExit tc (fun m' => Q (r, ()) m') m5) m4) m3) m2

@[expose] def lkTcInferTypeCoreSpec (Γc : Env) : Spec [i64, i64, i32] [i64] :=
  fun (tc, e, io, ()) m Q _ =>
    cCall1 Γc "lk_expr_has_loose_bvars" [i64] i32 (e, ()) (fun hlb m1 =>
      if hlb ≠ 0#32 then cErr Γc tc 13#32 e 0#64 0#64 (fun m' => Q (0#64, ()) m') m1
      else scopedRecDepthEnter Γc tc (fun m' => Q (0#64, ()) m') (
        cCall0 Γc "lk_tc_sync_env" [i64] (tc, ()) (
        mTcStRtPool tc (fun st rt pool =>
          lkTcInferCoreCache Γc tc rt pool (if io ≠ 0#32 then st + 64#64 else st + 40#64)
            e io Q))) m1) m

@[expose] def lkTcInferSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ => cInferCore Γc tc e 1#32 (fun r m' => Q (r, ()) m') m

@[expose] def lkTcCheckSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (tc, e, lparams, ()) m Q _ =>
    mUpd64 (tc + 40#64) (fun _ => lparams) (fun prevLp =>
    cInferCore Γc tc e 0#32 (fun r =>
    mWr64 (tc + 40#64) prevLp (fun m' => Q (r, ()) m'))) m

theorem lk_tc_infer_fvar_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferFvarSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_fvar.body xs m Q X := by
  dsimp [lk_tc_infer_fvar]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_fvar_body; dsimp only [lkTcInferFvarSpec] at h
  sym => fsteps; ftactic =>
    cstep1 hsub h d; by_cases hd : d = 0#64
    · rw [ite_eq_left hd] at h; subst hd; sym => fsteps; ftactic => cstep0 hsub h; sym => fsteps
    · rw [ite_eq_right hd] at h; sym => fsteps; ftactic =>
        cstep1 hsub h ty; cstep0 hsub h; sym => fsteps

theorem lk_tc_infer_lit_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferLitSpec Γc xs m Q X → Func.wp Γ lk_tc_infer_lit.body xs m Q X := by
  dsimp [lk_tc_infer_lit]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_lit_body; dsimp only [lkTcInferLitSpec] at h
  cstep1 hsub h lit
  refine wp_join_group (fun () m2 =>
    mTcRt tc (fun rt => cCall1 Γc "lk_lit_type" [i64, i64] i64 (rt, lit, ()) (fun ty m3 =>
      if ty = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m3 else Q (ty, ()) m3)) m2) ?_ ?_
  · rintro _ ⟨⟩ m2 hm2; dsimp only [Blocks.get]
    rcases hm2 with ⟨st, R1, h1, rt, R2, h2, hm2⟩
    sym => fsteps; ftactic =>
      clear h1 h2; cstep1 hsub hm2 ty; by_cases hty : ty = 0#64
      · rw [ite_eq_left hty] at hm2; subst hty; sym => fsteps; ftactic =>
          cstep0 hsub hm2; sym => fsteps
      · rw [ite_eq_right hty] at hm2; sym => fsteps
  · intro J hJ; cstep1 hsub h t; by_cases ht : t = 0#32
    · rw [ite_eq_left ht] at h; subst ht; sym => fsteps; ftactic =>
        cstep1 hsub h nv; cstep1 hsub h nb; cstep1 hsub h ok; by_cases hok : ok = 0#32
        · rw [ite_eq_left hok] at h; subst hok; sym => fsteps
        · rw [ite_eq_right hok] at h; sym => fsteps; ftactic => exact h
    · rw [ite_eq_right ht] at h; sym => fsteps; ftactic => exact h

theorem lk_tc_infer_constant_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferConstantSpec Γc xs m Q X →
      Func.wp Γ lk_tc_infer_constant.body xs m Q X := by
  dsimp [lk_tc_infer_constant]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_constant_body; dsimp only [lkTcInferConstantSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, pool, R3, hm3, env, R4, hm4, h⟩
  sym => fsteps; ftactic =>
    clear hm1 hm2 hm3 hm4; cstep1 hsub h nm; cstep1 hsub h ls
    refine wp_join_group (fun (ci, ()) m1 =>
      lkTcInferConstAfterCi Γc tc rt pool e nm ls ci io Q m1) ?_ ?_
    · rintro _ ⟨ci, ⟨⟩⟩ m1 hci; dsimp only [Blocks.get, lkTcInferConstAfterCi] at hci ⊢
      by_cases hci0 : ci = 0#64; · ciO hsub hci hci0
      rw [ite_eq_right hci0] at hci; sym => fsteps; ftactic =>
        cstep1 hsub hci ps; cstep1 hsub hci np; cstep1 hsub hci nl
        by_cases hlen : np ≠ nl; · rw [ite_eq_left hlen] at hci; coom hsub hci
        ciR hci hlen; sym => fsteps_nogrp; ftactic =>
          let Pinst (m3 : Mem 64) : Prop :=
            cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
            cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, ps, ls, ())
              (fun res m4 =>
                if res = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m4
                else Q (res, ()) m4)) m3
          refine wp_join_group (fun () m3 => Pinst m3) ?_ ?_
          · rintro _ ⟨⟩ m3 hi; dsimp only [Blocks.get, Pinst] at hi ⊢
            cstep1 hsub hi cty; cstep1 hsub hi res; by_cases hr0 : res = 0#64; · ciO hsub hi hr0
            rw [ite_eq_right hr0] at hi; sym => fsteps
          · intro Jinst hJinst; by_cases hio : io = 0#32
            · rw [ite_eq_left hio] at hci; subst hio; sym => fsteps_nogrp; ftactic =>
                let Ppart (m3 : Mem 64) : Prop :=
                  let runLvls (m4 : Mem 64) : Prop :=
                    ∃ n : Nat, lkTcCheckLevelsLoop Γc tc Pinst Q n ls m4
                  cCall1 Γc "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m4 =>
                    if isd ≠ 0#32 then cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                      cCall1 Γc "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m5 =>
                        if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m6 =>
                          if ds = 1#32 then
                            cErr Γc tc 13#32 e 0#64 nm (fun m' => Q (0#64, ()) m') m6
                          else runLvls m6) m5 else runLvls m5)) m4 else runLvls m4) m3
                refine wp_join_group (fun () m3 => Ppart m3) ?_ ?_
                · rintro _ ⟨⟩ m3 hp; dsimp only [Blocks.get, Ppart] at hp ⊢
                  refine wp_join_group (fun () m4 =>
                    ∃ n : Nat, lkTcCheckLevelsLoop Γc tc Pinst Q n ls m4) ?_ ?_
                  · rintro _ ⟨⟩ m4 ⟨n0, hn0⟩
                    refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
                      (fun s => (s.2, ())) (fun s => s.1)
                      (fun s ml => lkTcCheckLevelsLoop Γc tc Pinst Q s.1 s.2 ml)
                      (fun L hL => hL (n0, ls) _ hn0) ?_
                    rintro L ⟨n, cur⟩ ml hInv ih; dsimp only [Blocks.get]
                    cases n with | zero => exact hInv.elim | succ n =>
                    dsimp only [lkTcCheckLevelsLoop] at hInv; by_cases hsc : (cur &&& 1#64) = 0#64
                    · rw [ite_eq_left hsc] at hInv; sym => fsteps; ftactic =>
                        cstep1 hsub hInv hd; cstep1 hsub hInv ok
                        by_cases hok : ok = 0#32; · ciL hInv hok
                        rw [ite_eq_right hok] at hInv; sym => fsteps; ftactic =>
                          cstep1 hsub hInv tl; exact ih (n, tl) _ (Nat.lt_succ_self n) hInv
                    · rw [ite_eq_right hsc] at hInv; sym => fsteps
                  · intro Jlvl hJlvl; cstep1 hsub hp isd; by_cases hisd : isd ≠ 0#32
                    · rw [ite_eq_left hisd] at hp; sym => fsteps; ftactic =>
                        cstep1 hsub hp dv; cstep1 hsub hp dsf; by_cases hdsf : dsf = 2#32
                        · rw [ite_eq_left hdsf] at hp; subst hdsf
                          rcases hp with ⟨ds, Rds, hmds, hp⟩
                          by_cases hds1 : ds = 1#32
                          · rw [ite_eq_left hds1] at hp; subst hds1; sym => fsteps; ftactic =>
                              clear hmds; cstep0 hsub hp; sym => fsteps
                          · rw [ite_eq_right hds1] at hp; sym => fsteps; ftactic =>
                              clear hmds; exact hp
                        · rw [ite_eq_right hdsf] at hp; sym => fsteps; ftactic => exact hp
                    · ciR hp hisd; sym => fsteps; ftactic => exact hp
                · intro Jp hJp; cstep1 hsub hci isu; by_cases hisu : isu ≠ 0#32
                  · rw [ite_eq_left hisu] at hci; rcases hci with ⟨ds, Rds, hmds, hci⟩
                    by_cases hds0 : ds ≠ 0#32
                    · rw [ite_eq_left hds0] at hci; sym => fsteps; ftactic =>
                        clear hmds; cstep0 hsub hci; sym => fsteps
                    · ciR hci hds0; sym => fsteps; ftactic => clear hmds; exact hci
                  · ciR hci hisu; sym => fsteps; ftactic => exact hci
            · rw [ite_eq_right hio] at hci; sym => fsteps; ftactic => exact hci
    · intro J hJ; by_cases henv : env ≠ 0#64
      · rw [ite_eq_left henv] at h; sym => fsteps; ftactic =>
          cstep1 hsub h ci; exact hJ (ci, ()) _ h
      · ciR h henv; sym => fsteps; ftactic => exact h

theorem lk_tc_infer_let_check_one_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferLetCheckOneSpec Γc xs m Q X →
      Func.wp Γ lk_tc_infer_let_check_one.body xs m Q X := by
  dsimp [lk_tc_infer_let_check_one]; rintro ⟨tc, dnm, ty, val, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_let_check_one_body; dsimp only [lkTcInferLetCheckOneSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h tt; by_cases htt : tt = 0#64; · ciL h htt
    rw [ite_eq_right htt] at h; sym => fsteps; ftactic =>
      cstep1 hsub h ts; by_cases hts : ts = 0#64; · ciD hsub h hts
      rw [ite_eq_right hts] at h; sym => fsteps; ftactic =>
        cdec hsub h; cstep1 hsub h vt; by_cases hvt : vt = 0#64; · ciD hsub h hvt
        rw [ite_eq_right hvt] at h; sym => fsteps; ftactic =>
          cstep1 hsub h eq; by_cases he2 : eq = 2#32
          · rw [ite_eq_left he2] at h; subst he2; cdec2 hsub h
          rw [ite_eq_right he2] at h; by_cases he0 : eq = 0#32
          · rw [ite_eq_left he0] at h; subst he0; sym => fsteps; ftactic =>
              cstep0 hsub h; cdec hsub h; cdec hsub h; sym => fsteps
          · rw [ite_eq_right he0] at h; cdec2 hsub h

theorem lk_tc_infer_type_dispatch_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferTypeDispatchSpec Γc xs m Q X →
      Func.wp Γ lk_tc_infer_type_dispatch.body xs m Q X := by
  dsimp [lk_tc_infer_type_dispatch]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_type_dispatch_body; dsimp only [lkTcInferTypeDispatchSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h tag
    by_cases h9 : tag = 9#32; · rw [ite_eq_left h9] at h; subst h9; cret1 hsub h
    rw [ite_eq_right h9] at h
    by_cases h10 : tag = 10#32
    · rw [ite_eq_left h10] at h; subst h10; sym => fsteps; ftactic =>
        cstep1 hsub h ch; cstep1 hsub h r; sym => fsteps
    rw [ite_eq_right h10] at h
    by_cases h11 : tag = 11#32; · rw [ite_eq_left h11] at h; subst h11; cret1 hsub h
    rw [ite_eq_right h11] at h
    by_cases h1 : tag = 1#32; · rw [ite_eq_left h1] at h; subst h1; cret1 hsub h
    rw [ite_eq_right h1] at h
    by_cases h20 : tag = 2#32 ∨ tag = 0#32
    · rw [ite_eq_left h20] at h; rcases h20 with rfl | rfl <;> coom hsub h
    rw [ite_eq_right h20] at h
    have h2 : tag ≠ 2#32 := fun hx => h20 (Or.inl hx)
    have h0 : tag ≠ 0#32 := fun hx => h20 (Or.inr hx)
    by_cases h3 : tag = 3#32
    · rw [ite_eq_left h3] at h; subst h3; sym => fsteps; ftactic =>
        cstep1 hsub h u
        refine wp_join_group (fun () m3 =>
          cInc Γc u (cCall1 Γc "lk_level_mk_succ" t2 i64 (rt, u, ()) (fun su m4 =>
            if su = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m4
            else cCall1 Γc "lk_expr_mk_sort" t2 i64 (rt, su, ()) (fun r m5 =>
              if r = 0#64 then cOom Γc tc (fun m' => Q (0#64, ()) m') m5
              else Q (r, ()) m5) m4)) m3) ?_ ?_
        · rintro _ ⟨⟩ m3 hs; dsimp only [Blocks.get]; cstep0 hsub hs; cstep1 hsub hs su
          by_cases hsu : su = 0#64; · ciO hsub hs hsu
          rw [ite_eq_right hsu] at hs; sym => fsteps; ftactic =>
            cstep1 hsub hs r; by_cases hr0 : r = 0#64; · ciO hsub hs hr0
            rw [ite_eq_right hr0] at hs; sym => fsteps
        · intro J hJ; by_cases hio : io = 0#32
          · rw [ite_eq_left hio] at h; subst hio; sym => fsteps; ftactic =>
              cstep1 hsub h ok; by_cases hok : ok = 0#32; · ciL h hok
              rw [ite_eq_right hok] at h; sym => fsteps; ftactic => exact h
          · rw [ite_eq_right hio] at h; sym => fsteps; ftactic => exact h
    rw [ite_eq_right h3] at h
    by_cases h4 : tag = 4#32; · rw [ite_eq_left h4] at h; subst h4; cret1 hsub h
    rw [ite_eq_right h4] at h
    by_cases h6 : tag = 6#32; · rw [ite_eq_left h6] at h; subst h6; cret1 hsub h
    rw [ite_eq_right h6] at h
    by_cases h7 : tag = 7#32; · rw [ite_eq_left h7] at h; subst h7; cret1 hsub h
    rw [ite_eq_right h7] at h
    by_cases h5 : tag = 5#32; · rw [ite_eq_left h5] at h; subst h5; cret1 hsub h
    rw [ite_eq_right h5] at h
    by_cases h8 : tag = 8#32; · rw [ite_eq_left h8] at h; subst h8; cret1 hsub h
    rw [ite_eq_right h8] at h; coom hsub h

theorem lk_tc_infer_type_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferTypeCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_infer_type_core.body xs m Q X := by
  dsimp [lk_tc_infer_type_core]; rintro ⟨tc, e, io, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_type_core_body; dsimp only [lkTcInferTypeCoreSpec] at h
  cstep1 hsub h hlb; by_cases hlb0 : hlb ≠ 0#32
  · rw [ite_eq_left hlb0] at h; sym => fsteps; ftactic => cstep0 hsub h; sym => fsteps
  · rw [ite_eq_right hlb0] at h; have hlbz : hlb = 0#32 := Decidable.of_not_not hlb0; subst hlbz
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun p m1 =>
        tc = p.1 ∧ (if p.2.1 = 0#32 then Q (0#64, ()) m1 else
          cCall0 Γc "lk_tc_sync_env" [i64] (tc, ()) (
          mTcStRtPool tc (fun st rt pool =>
            lkTcInferCoreCache Γc tc rt pool (if io ≠ 0#32 then st + 64#64 else st + 40#64)
              e io Q)) m1)) ?_ ?_
      · rintro _ ⟨_, ok, pad, ⟨⟩⟩ m1 ⟨rfl, hg⟩; dsimp only [Blocks.get] at hg ⊢
        by_cases hok0 : ok = 0#32
        · rw [ite_eq_left hok0] at hg; subst hok0; sym => fsteps
        · rw [ite_eq_right hok0] at hg; sym => fsteps; ftactic =>
            cstep0 hsub hg; rcases hg with ⟨st, R1, hm1, rt, R2, hm2, pool, R3, hm3, hg⟩
            sym => fsteps_nogrp; ftactic =>
              clear hm1 hm2 hm3
              refine wp_join_group (fun (cache, ()) m2 =>
                lkTcInferCoreCache Γc tc rt pool cache e io Q m2) ?_ ?_
              · rintro _ ⟨cache, ⟨⟩⟩ m2 hpc; dsimp only [Blocks.get, lkTcInferCoreCache] at hpc ⊢
                cstep1 hsub hpc hit; by_cases hoom : hit = 2#64
                · rw [ite_eq_left hoom] at hpc; subst hoom; sym => fsteps; ftactic =>
                    cstep0 hsub hpc; crexit hpc
                · rw [ite_eq_right hoom] at hpc; by_cases hhit : hit ≠ 0#64
                  · rw [ite_eq_left hhit] at hpc; sym => fsteps; ftactic =>
                      cstep0 hsub hpc; crexit hpc
                  · rw [ite_eq_right hhit] at hpc; cnot hhit; sym => fsteps; ftactic =>
                      cstep1 hsub hpc r; by_cases hr0 : r = 0#64
                      · rw [ite_eq_left hr0] at hpc; subst hr0; crexit hpc
                      · rw [ite_eq_right hr0] at hpc; sym => fsteps; ftactic =>
                          cstep1 hsub hpc ins; by_cases hi2 : ins = 2#32
                          · rw [ite_eq_left hi2] at hpc; subst hi2; sym => fsteps; ftactic =>
                              cdec hsub hpc; cstep0 hsub hpc; crexit hpc
                          · rw [ite_eq_right hi2] at hpc; crexit hpc
              · intro Jc hJc; by_cases hio : io ≠ 0#32
                · simp only [hio] at hg; sym => fsteps; ftactic => exact hg
                · have hio0 : io = 0#32 := Decidable.of_not_not hio; subst hio0
                  simp only [not_true_eq_false, ↓reduceIte] at hg
                  sym => fsteps; ftactic => exact hg
      · intro Jg hJg; rcases h with ⟨err, Re, hme, h⟩
        by_cases herr : err ≠ 0#32
        · rw [ite_eq_left herr] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩
        · rw [ite_eq_right herr] at h; have hez : err = 0#32 := Decidable.of_not_not herr; subst hez
          rcases h with ⟨rd, maxRd, fuel, Rr, hmr, h⟩
          cases hult : rd.ult maxRd
          · simp only [hult, ↓reduceIte] at h
            sym => fsteps; ftactic =>
              clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
          · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
            by_cases hfl0 : fuel = 0#64
            · rw [ite_eq_left hfl0] at h; subst hfl0
              sym => fsteps; ftactic =>
                clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
            · rw [ite_eq_right hfl0] at h
              sym => fsteps; ftactic =>
                clear hme
                refine ⟨rfl, h _ (by framecalc)⟩

theorem lk_tc_infer_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcInferSpec Γc xs m Q X → Func.wp Γ lk_tc_infer.body xs m Q X := by
  dsimp [lk_tc_infer]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_infer_body; dsimp only [lkTcInferSpec] at h
  cstep1 hsub h r; sym => fsteps

theorem lk_tc_check_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcCheckSpec Γc xs m Q X → Func.wp Γ lk_tc_check.body xs m Q X := by
  dsimp [lk_tc_check]; rintro ⟨tc, e, lparams, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_check_body; dsimp only [lkTcCheckSpec] at h
  rcases h with ⟨prevLp, R0, hm0, h1⟩
  sym => fsteps; ftactic =>
    refine wp_cCall hsub (h1 _ (by framecalc)) ?_
    clear hm0 h1; rintro ⟨r, ⟨⟩⟩ _ hc
    rcases hc with ⟨old1, R1, hm1, h2⟩
    sym => fsteps; ftactic => apply h2; framecalc

/-! ## 4. `Recursor.lean` FrameCalc WP Specs & Proofs (`3` Core Entrypoints) -/

@[expose] def lkTcReduceRecursorSpec (Γc : Env) : Spec [i64, i64, i32, i32] [i64] :=
  fun (tc, e, cr, cp, ()) m Q _ =>
    let doInd (m1 : Mem 64) : Prop :=
      cCall1 Γc "lk_tc_inductive_reduce_rec" [i64, i64, i32, i32] i64 (tc, e, cr, cp, ())
        (fun r m' => Q (r, ()) m') m1
    mRd64 tc (fun st => mRd64 (st + 16#64) (fun env m0 =>
      if env ≠ 0#64 then
        cCall1 Γc "lk_env_is_quot_init" [i64] i32 (env, ()) (fun qi m1 =>
          if qi ≠ 0#32 then
            cCall1 Γc "lk_tc_quot_reduce_rec" [i64, i64] i64 (tc, e, ()) (fun qr m2 =>
              if qr ≠ 0#64 then Q (qr, ()) m2
              else mRd32 (tc + 72#64) (fun err m3 =>
                if err ≠ 0#32 then Q (0#64, ()) m3 else doInd m3) m2) m1
          else doInd m1) m0
      else doInd m0)) m

/-- Body of `lk_tc_quot_reduce_rec` after `mkPos` selection (`5` for `lift`, `4` for `ind`). -/
@[expose] def lkTcQuotReduceBody (Γc : Env) (tc e mkPos : BitVec 64) (Q : Post [i64])
    (m2 : Mem 64) : Prop :=
  mTcRt tc (fun rt =>
  collectAppArgsSpec Γc rt e (fun data sz hd m3 =>
    let freeRet (r : BitVec 64) (m4 : Mem 64) : Prop :=
      cCall0 Γc "lk_tc_u64_vec_free" [i64, i64] (rt, data, ()) (fun m' => Q (r, ()) m') m4
    if hd = 0#64 then cOom Γc tc (freeRet 0#64) m3
    else if mkPos.ult sz = false then freeRet 0#64 m3
    else mRd64 (data + mkPos * 8#64) (fun maj =>
      cWhnf Γc tc maj (fun mk m4 =>
        if mk = 0#64 then freeRet 0#64 m4
        else
          let decFree (r : BitVec 64) (m5 : Mem 64) : Prop := cDec Γc rt mk (freeRet r) m5
          cCall1 Γc "lk_expr_get_app_fn" [i64] i64 (mk, ()) (fun mkFn =>
          cTag Γc mkFn (fun mt m5 =>
            if mt ≠ 4#32 then decFree 0#64 m5
            else cGet Γc mkFn 0#32 (fun mkNm =>
              cCall1 Γc "lk_tc_is_quot_name" [i64] i32 (mkNm, ()) (fun mq m6 =>
                if mq ≠ 1#32 then decFree 0#64 m6
                else cCall1 Γc "lk_expr_get_app_num_args" [i64] i64 (mk, ()) (fun ma m7 =>
                  if ma ≠ 3#64 then decFree 0#64 m7
                  else mRd64 (data + 24#64) (fun f =>
                    cGet Γc mk 1#32 (fun a =>
                    cInc Γc f (cInc Γc a (
                    cCall1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, f, a, ()) (fun r m8 =>
                      if r = 0#64 then cOom Γc tc (decFree 0#64) m8
                      else
                        let ea := mkPos + 1#64
                        if ea.ult sz = true then
                          cCall1 Γc "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] i64
                            (rt, r, data, ea, sz - ea, ()) (fun r2 m9 =>
                            if r2 = 0#64 then cOom Γc tc (decFree 0#64) m9
                            else decFree r2 m9) m8
                        else decFree r m8))))) m7) m6)) m5)) m4)) m3)) m2

@[expose] def lkTcQuotReduceRecSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_fn" [i64] i64 (e, ()) (fun fn =>
    cTag Γc fn (fun ft m1 =>
      if ft ≠ 4#32 then Q (0#64, ()) m1
      else cGet Γc fn 0#32 (fun fnNm =>
        cCall1 Γc "lk_tc_is_quot_name" [i64] i32 (fnNm, ()) (fun qk m2 =>
          if qk ≠ 2#32 ∧ qk ≠ 3#32 then Q (0#64, ()) m2
          else lkTcQuotReduceBody Γc tc e (if qk = 2#32 then 5#64 else 4#64) Q m2)) m1)) m

@[expose] def lkTcMkNullaryCnstrSpec (Γc : Env) : Spec [i64, i64, i64, i64] [i64] :=
  fun (tc, inductVal, ty, numParams, ()) m Q _ =>
    mTcRt tc (fun rt =>
    collectAppArgsSpec Γc rt ty (fun data sz d m1 =>
      let freeRet (r : BitVec 64) (m2 : Mem 64) : Prop :=
        cCall0 Γc "lk_tc_u64_vec_free" [i64, i64] (rt, data, ()) (fun m' => Q (r, ()) m') m2
      if d = 0#64 then cOom Γc tc (freeRet 0#64) m1
      else cTag Γc d (fun dt m2 =>
        if dt ≠ 4#32 then freeRet 0#64 m2
        else cCall1 Γc "lk_induct_val_ctors" [i64] i64 (inductVal, ()) (fun ctors m3 =>
          if (ctors &&& 1#64) ≠ 0#64 then freeRet 0#64 m3
          else cCall1 Γc "lk_list_head" [i64] i64 (ctors, ()) (fun cn =>
            cGet Γc d 1#32 (fun lvls =>
              cInc Γc cn (cInc Γc lvls (
              cCall1 Γc "lk_expr_mk_const" [i64, i64, i64] i64 (rt, cn, lvls, ()) (fun c m4 =>
                if c = 0#64 then cOom Γc tc (freeRet 0#64) m4
                else
                  let cnt := if numParams.ult sz = true then numParams else sz
                  cCall1 Γc "lk_tc_mk_app_slice" [i64, i64, i64, i64, i64] i64
                    (rt, c, data, 0#64, cnt, ()) (fun r m5 =>
                    if r = 0#64 then cOom Γc tc (freeRet 0#64) m5
                    else freeRet r m5) m4))))) m3) m2) m1)) m

theorem lk_tc_reduce_recursor_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcReduceRecursorSpec Γc xs m Q X →
      Func.wp Γ lk_tc_reduce_recursor.body xs m Q X := by
  dsimp [lk_tc_reduce_recursor]; rintro ⟨tc, e, cr, cp, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_reduce_recursor_body; dsimp only [lkTcReduceRecursorSpec] at h
  rcases h with ⟨st, R1, hm1, env, R2, hm2, h⟩; sym => fsteps_nogrp; ftactic =>
    clear hm1 hm2
    refine wp_join_group (fun () m1 => cCall1 Γc "lk_tc_inductive_reduce_rec" t2ii i64
      (tc, e, cr, cp, ()) (fun r m' => Q (r, ()) m') m1)
      (fun _ _ _ hi => by dsimp only [Blocks.get]; cstep1 hsub hi r; sym => fsteps) ?_
    intro J hJ; by_cases henv : env ≠ 0#64
    · rw [ite_eq_left henv] at h; sym => fsteps; ftactic =>
        cstep1 hsub h qi; by_cases hqi : qi ≠ 0#32
        · rw [ite_eq_left hqi] at h; sym => fsteps; ftactic =>
            cstep1 hsub h qr; by_cases hqr : qr ≠ 0#64
            · rw [ite_eq_left hqr] at h; sym => fsteps
            ciR h hqr; rcases h with ⟨err, Re, hme, h⟩
            by_cases herr : err ≠ 0#32; · rw [ite_eq_left herr] at h; sym => fsteps
            ciR h herr; sym => fsteps; ftactic => clear hme; exact h
        · ciR h hqi; sym => fsteps; ftactic => exact h
    · ciR h henv; sym => fsteps; ftactic => exact h

private theorem wp_collect_app_args {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {mh e : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {bodies : Tup Cont [[i64, i64, i64, i64, i64]] → Blocks Val Cont rs [[i64, i64, i64, i64, i64]]}
    (hpre : collectAppArgsSpec Γc mh e P m)
    (hcont : ∀ (J : Cont [i64, i64, i64, i64, i64]) (data sz cap hd : BitVec 64) (m1 : Mem 64),
      P data sz hd m1 →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (mh, data, sz, cap, hd, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64, i64, i64]]) bodies fun Js =>
        .call (as := [i64]) (bs := [i64]) "lk_expr_get_app_num_args" (Arg.var e, ()) fun p1 =>
          .let_ { sig := [i64, i64], code := .cmp .eq i64 Ty.bool (by decide),
                  args := (Arg.var p1.1, Arg.imm 0, ()) } fun p2 =>
            .jnz (Arg.var p2.1)
              (.jump Js.1 (Arg.var mh, Arg.imm 0, Arg.imm 0, Arg.imm 0, Arg.var e, ()))
              (.group (sig := [[i64, i64]])
                (fun _ => .cons (fun p3 =>
                  .call (as := [i64, i64, i64]) (bs := [i64]) "lk_tc_u64_vec_fill_fwd"
                    (Arg.var e, Arg.var p3.1, Arg.var p1.1, ()) fun p =>
                    .jump Js.1 (Arg.var mh, Arg.var p3.1, Arg.var p1.1, Arg.var p3.2.1,
                      Arg.var p.1, ())) .nil)
                fun Js1 =>
                  .let_ { sig := [i64, i64], code := .cmp .ugt i64 Ty.bool (by decide),
                          args := (Arg.var p1.1, Arg.imm 0, ()) } fun p =>
                    .jnz (Arg.var p.1)
                      (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_tc_u64_vec_alloc"
                        (Arg.var mh, Arg.imm 0, Arg.var p1.1, ()) fun p =>
                        .let_ { sig := [i64, i64], code := .cmp .eq i64 Ty.bool (by decide),
                                args := (Arg.var p.1, Arg.imm 0, ()) } fun p3 =>
                          .jnz (Arg.var p3.1)
                            (.jump Js.1 (Arg.var mh, Arg.imm 0, Arg.imm 0, Arg.imm 0,
                              Arg.imm 0, ()))
                            (.jump Js1.1 (Arg.var p.1, Arg.var p1.1, ())))
                      (.jump Js1.1 (Arg.imm 0, Arg.imm 0, ())))) m := by
  refine wp_join_group (fun p m1 => p.1 = mh ∧ P p.2.1 p.2.2.1 p.2.2.2.2.1 m1)
    (fun J ⟨_, data, sz, cap, hd, ⟨⟩⟩ m1 ⟨rfl, hp⟩ => hcont J data sz cap hd m1 hp) ?_
  intro J hJ; unfold collectAppArgsSpec at hpre
  cstep1 hsub hpre n; by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0] at hpre; subst hn0; sym => fsteps; ftactic => exact ⟨rfl, hpre⟩
  · rw [ite_eq_right hn0] at hpre
    have hgt : (0#64 : BitVec 64).ult n = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq]
      have : n.toNat ≠ 0 := fun hz => hn0 (BitVec.eq_of_toNat_eq hz)
      omega
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun (raw, _) m2 =>
        cCall1 Γc "lk_tc_u64_vec_fill_fwd" [i64, i64, i64] i64 (e, raw, n, ())
          (fun hd m3 => P raw n hd m3) m2)
        (fun _ ⟨raw, cap, ⟨⟩⟩ m2 hf => by
          dsimp only [Blocks.get] at hf ⊢; cstep1 hsub hf hd; exact hJ _ _ ⟨rfl, hf⟩) ?_
      intro J1 hJ1; sym => fsteps; ftactic =>
        cstep1 hsub hpre raw; by_cases hraw : raw = 0#64
        · rw [ite_eq_left hraw] at hpre; subst hraw; sym => fsteps; ftactic => exact ⟨rfl, hpre⟩
        · rw [ite_eq_right hraw] at hpre; sym => fsteps; ftactic => exact hpre

theorem lk_tc_mk_nullary_cnstr_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcMkNullaryCnstrSpec Γc xs m Q X →
      Func.wp Γ lk_tc_mk_nullary_cnstr.body xs m Q X := by
  dsimp [lk_tc_mk_nullary_cnstr]; rintro ⟨tc, inductVal, ty, numParams, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_mk_nullary_cnstr_body; dsimp only [lkTcMkNullaryCnstrSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps_nogrp; ftactic =>
    clear hm1 hm2
    refine wp_collect_app_args hsub h fun _ data sz cap d m1 h => ?_
    dsimp only [Blocks.get]; by_cases hd0 : d = 0#64
    · rw [ite_eq_left hd0] at h; subst hd0; sym => fsteps; ftactic =>
        cstep0 hsub h; cstep0 hsub h; sym => fsteps
    rw [ite_eq_right hd0] at h; sym => fsteps; ftactic =>
      cstep1 hsub h dt; by_cases hdt : dt ≠ 4#32; · rw [ite_eq_left hdt] at h; coom hsub h
      ciR h hdt; sym => fsteps; ftactic =>
        cstep1 hsub h ctors; by_cases hsc : (ctors &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h; coom hsub h
        rw [ite_eq_right hsc] at h
        have hsc0 : (ctors &&& 1#64) = 0#64 := Decidable.of_not_not hsc
        sym => fsteps; ftactic =>
          cstep1 hsub h cn; cstep1 hsub h lvls; cstep0 hsub h; cstep0 hsub h; cstep1 hsub h c
          by_cases hc0 : c = 0#64
          · rw [ite_eq_left hc0] at h; subst hc0; sym => fsteps; ftactic =>
              cstep0 hsub h; cstep0 hsub h; sym => fsteps
          rw [ite_eq_right hc0] at h; sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun (cnt, ()) m4 =>
              cCall1 Γc "lk_tc_mk_app_slice" t5 i64 (rt, c, data, 0#64, cnt, ()) (fun r m5 =>
                if r = 0#64 then cOom Γc tc (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                  (fun m' => Q (0#64, ()) m')) m5
                else cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                  (fun m' => Q (r, ()) m') m5) m4) ?_ ?_
            · rintro _ ⟨cnt, ⟨⟩⟩ m4 hm4; dsimp only [Blocks.get] at hm4 ⊢
              cstep1 hsub hm4 r; by_cases hr0 : r = 0#64
              · rw [ite_eq_left hr0] at hm4; subst hr0; sym => fsteps; ftactic =>
                  cstep0 hsub hm4; cstep0 hsub hm4; sym => fsteps
              · rw [ite_eq_right hr0] at hm4; coom hsub hm4
            · intro J hJ; cases hlt : numParams.ult sz
              · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
                sym => fsteps; ftactic => exact h
              · simp only [hlt, ↓reduceIte] at h; sym => fsteps; ftactic => exact h

theorem lk_tc_quot_reduce_rec_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcQuotReduceRecSpec Γc xs m Q X →
      Func.wp Γ lk_tc_quot_reduce_rec.body xs m Q X := by
  dsimp [lk_tc_quot_reduce_rec]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_quot_reduce_rec_body; dsimp only [lkTcQuotReduceRecSpec] at h
  cstep1 hsub h fn; cstep1 hsub h ft; by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft] at h; sym => fsteps
  ciR h hft; sym => fsteps; ftactic =>
    cstep1 hsub h fnNm; cstep1 hsub h qk
    refine wp_join_group (fun (mkPos, ()) m2 => lkTcQuotReduceBody Γc tc e mkPos Q m2) ?_ ?_
    · rintro _ ⟨mkPos, ⟨⟩⟩ m2 hm2; dsimp only [Blocks.get, lkTcQuotReduceBody] at hm2 ⊢
      rcases hm2 with ⟨st, R1, h1, rt, R2, h2, hm2⟩; sym => fsteps_nogrp; ftactic =>
        clear h1 h2
        refine wp_collect_app_args hsub hm2 fun _ data sz cap hd m3 hm3 => ?_
        dsimp only [Blocks.get]; by_cases hhd : hd = 0#64
        · rw [ite_eq_left hhd] at hm3; subst hhd; sym => fsteps; ftactic =>
            cstep0 hsub hm3; cstep0 hsub hm3; sym => fsteps
        rw [ite_eq_right hhd] at hm3; cases hlt : mkPos.ult sz
        · simp only [hlt, ↓reduceIte] at hm3; coom hsub hm3
        simp only [hlt, Bool.true_eq_false, ↓reduceIte] at hm3
        rcases hm3 with ⟨maj, Rmj, hmj, hm3⟩; sym => fsteps; ftactic =>
          clear hmj; cstep1 hsub hm3 mk; by_cases hmk0 : mk = 0#64; · ciO hsub hm3 hmk0
          rw [ite_eq_right hmk0] at hm3; sym => fsteps; ftactic =>
            cstep1 hsub hm3 mkFn
            refine wp_join_group (fun () m5 => cDec Γc rt mk (cCall0 Γc "lk_tc_u64_vec_free" t2
              (rt, data, ()) (fun m' => Q (0#64, ()) m')) m5)
              (fun _ _ _ hd0 => by
                dsimp only [Blocks.get]; cdec hsub hd0; cstep0 hsub hd0; sym => fsteps) ?_
            intro Jfail hJfail; cstep1 hsub hm3 mt; by_cases hmt : mt ≠ 4#32
            · rw [ite_eq_left hmt] at hm3; sym => fsteps; ftactic => exact hm3
            ciR hm3 hmt; sym => fsteps; ftactic =>
              cstep1 hsub hm3 mkNm; cstep1 hsub hm3 mq; by_cases hmq : mq ≠ 1#32
              · rw [ite_eq_left hmq] at hm3; sym => fsteps; ftactic => exact hm3
              ciR hm3 hmq; sym => fsteps; ftactic =>
                cstep1 hsub hm3 ma; by_cases hma : ma ≠ 3#64
                · rw [ite_eq_left hma] at hm3; sym => fsteps; ftactic => exact hm3
                ciR hm3 hma; rcases hm3 with ⟨f, Rf, hmf, hm3⟩; sym => fsteps; ftactic =>
                  clear hmf; cstep1 hsub hm3 a; cstep0 hsub hm3; cstep0 hsub hm3
                  cstep1 hsub hm3 r; by_cases hr0 : r = 0#64
                  · rw [ite_eq_left hr0] at hm3; subst hr0; sym => fsteps; ftactic =>
                      cstep0 hsub hm3; cdec hsub hm3; cstep0 hsub hm3; sym => fsteps
                  rw [ite_eq_right hr0] at hm3; sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group (fun (rf, ()) m9 =>
                      cDec Γc rt mk (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                        (fun m' => Q (rf, ()) m')) m9)
                      (fun _ ⟨rf, ⟨⟩⟩ m9 hd9 => by
                        dsimp only [Blocks.get] at hd9 ⊢; cdec hsub hd9; cstep0 hsub hd9
                        sym => fsteps) ?_
                    intro Jret hJret; cases hgt : (mkPos + 1#64).ult sz
                    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hm3
                      sym => fsteps; ftactic => exact hm3
                    simp only [hgt, ↓reduceIte] at hm3; sym => fsteps; ftactic =>
                      cstep1 hsub hm3 r2; by_cases hr2 : r2 = 0#64
                      · rw [ite_eq_left hr2] at hm3; subst hr2; sym => fsteps; ftactic =>
                          cstep0 hsub hm3; cdec hsub hm3; cstep0 hsub hm3; sym => fsteps
                      · rw [ite_eq_right hr2] at hm3; sym => fsteps; ftactic => exact hm3
    · intro J hJ; by_cases h2 : qk = 2#32
      · rw [ite_eq_right (fun hx => hx.1 h2), ite_eq_left h2] at h; subst h2
        sym => fsteps; ftactic => exact h
      · by_cases h3 : qk = 3#32
        · rw [ite_eq_right (fun hx => hx.2 h3), ite_eq_right h2] at h; subst h3
          sym => fsteps; ftactic => exact h
        · rw [ite_eq_left ⟨h2, h3⟩] at h; sym => fsteps

/-! ## 5. `DefEq.lean` FrameCalc WP Specs & Proofs (`13` Core Entrypoints) -/

@[expose] def tcToLbool (r : BitVec 32) : BitVec 32 := if r = 2#32 then 3#32 else r
@[expose] def lboolToTc (r : BitVec 32) : BitVec 32 := if r = 3#32 then 2#32 else r

@[expose] def lkTcExprPairFreeSpec (Γc : Env) : Spec [i64, i64] [] :=
  fun (rt, pair, ()) m Q _ =>
    if pair ≠ 0#64 then
      mRd64 pair (fun p0 =>
      cDec Γc rt p0 (
      mRd64 (pair + 8#64) (fun p1 =>
      cDec Γc rt p1 (
      cCall0 Γc "c0_mheap_free" [i64, i64] (rt, pair, ()) (fun m' => Q () m'))))) m
    else Q () m

@[expose] def lkTcIsDefEqBindingFinishSpec (Γc : Env) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (tc, t, s, sData, sN, ()) m Q _ =>
    mTcRt tc (fun rt =>
    cCall1 Γc "lk_expr_instantiate_rev" t4 i64 (rt, t, sN, sData, ()) (fun ti m1 =>
      if ti = 0#64 then cOom Γc tc (fun m' => Q (2#32, ()) m') m1
      else cCall1 Γc "lk_expr_instantiate_rev" [i64, i64, i64, i64] i64 (rt, s, sN, sData, ())
        (fun si m2 =>
          if si = 0#64 then cOom Γc tc (cDec Γc rt ti (fun m' => Q (2#32, ()) m')) m2
          else cDefEq Γc tc ti si (fun r =>
            cDec Γc rt si (cDec Γc rt ti (fun m' => Q (r, ()) m'))) m2) m1)) m

/-- App-spine argument comparison loop for `lk_tc_is_def_eq_args`. -/
@[expose] def lkTcDefEqArgsLoop (Γc : Env) (tc : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, t, s, m =>
    let exitChk (m1 : Mem 64) : Prop :=
      cTag Γc t (fun tt m2 =>
        if tt ≠ 5#32 then
          cTag Γc s (fun ts m3 => Q (if ts ≠ 5#32 then 1#32 else 0#32, ()) m3) m2
        else Q (0#32, ()) m2) m1
    cTag Γc t (fun tt m1 =>
      if tt = 5#32 then
        cTag Γc s (fun ts m2 =>
          if ts = 5#32 then
            cGet Γc t 1#32 (fun ta =>
            cGet Γc s 1#32 (fun sa =>
            cDefEq Γc tc ta sa (fun eq m3 =>
              if eq ≠ 1#32 then Q (eq, ()) m3
              else cGet Γc t 0#32 (fun tf =>
                cGet Γc s 0#32 (fun sf => lkTcDefEqArgsLoop Γc tc Q n tf sf)) m3))) m2
          else exitChk m2) m1
      else exitChk m1) m

@[expose] def lkTcIsDefEqArgsSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t0, s0, ()) m Q _ => ∃ n : Nat, lkTcDefEqArgsLoop Γc tc Q n t0 s0 m

@[expose] def lkTcIsDefEqProofIrrelSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    mTcRt tc (fun rt =>
    cInfer Γc tc t (fun tt m1 =>
      if tt = 0#64 then Q (3#32, ()) m1
      else cIsProp Γc tc tt (fun p m2 =>
        if p = 2#32 then cDec Γc rt tt (fun m' => Q (3#32, ()) m') m2
        else if p = 0#32 then cDec Γc rt tt (fun m' => Q (2#32, ()) m') m2
        else cInfer Γc tc s (fun st0 m3 =>
          if st0 = 0#64 then cDec Γc rt tt (fun m' => Q (3#32, ()) m') m3
          else cDefEq Γc tc tt st0 (fun eq =>
            cDec Γc rt st0 (cDec Γc rt tt (fun m' => Q (tcToLbool eq, ()) m'))) m3) m2) m1)) m

/-- Body of `lk_tc_is_def_eq_offset` after `is_nat_zero` fast check. -/
@[expose] def lkTcOffsetBody (Γc : Env) (tc t s : BitVec 64) (Q : Post [i32]) (m0 : Mem 64) :
    Prop :=
  mTcRt tc (fun rt =>
  cCall1 Γc "lk_tc_is_nat_succ" [i64, i64] i64 (tc, t, ()) (fun pt =>
  mRd32 (tc + 72#64) (fun e1 m1 =>
    if e1 ≠ 0#32 then
      (if pt ≠ 0#64 then cDec Γc rt pt else id) (fun m' => Q (3#32, ()) m') m1
    else
      let opt := if pt ≠ 0#64 then pt else 1#64
      cCall1 Γc "lk_tc_is_nat_succ" [i64, i64] i64 (tc, s, ()) (fun ps =>
      mRd32 (tc + 72#64) (fun e2 m2 =>
        if e2 ≠ 0#32 then
          (if ps ≠ 0#64 then cDec Γc rt ps else id)
            (cDec Γc rt opt (fun m' => Q (3#32, ()) m')) m2
        else
          let ops := if ps ≠ 0#64 then ps else 1#64
          if pt ≠ 0#64 ∧ ps ≠ 0#64 then
            cDefEqCore Γc tc pt ps (fun r =>
              cDec Γc rt ops (cDec Γc rt opt (fun m' => Q (tcToLbool r, ()) m'))) m2
          else cDec Γc rt ops (cDec Γc rt opt (fun m' => Q (2#32, ()) m')) m2)) m1))) m0

@[expose] def lkTcIsDefEqOffsetSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    cCall1 Γc "lk_tc_is_nat_zero" [i64] i32 (t, ()) (fun zt m1 =>
      if zt ≠ 0#32 then
        cCall1 Γc "lk_tc_is_nat_zero" [i64] i32 (s, ()) (fun zs m2 =>
          if zs ≠ 0#32 then Q (1#32, ()) m2 else lkTcOffsetBody Γc tc t s Q m2) m1
      else lkTcOffsetBody Γc tc t s Q m1) m

@[expose] def lkTcIsDefEqUnitLikeSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    mTcRt tc (fun rt =>
    cInfer Γc tc t (fun tt0 m1 =>
      if tt0 = 0#64 then Q (2#32, ()) m1
      else cWhnf Γc tc tt0 (fun tTy m2 =>
        if tTy = 0#64 then cDec Γc rt tt0 (fun m' => Q (2#32, ()) m') m2
        else cCall1 Γc "lk_tc_is_unit_like" [i64, i64] i32 (tc, tTy, ()) (fun ul m3 =>
          if ul ≠ 1#32 then cDec Γc rt tTy (cDec Γc rt tt0 (fun m' => Q (ul, ()) m')) m3
          else cInfer Γc tc s (fun sTy m4 =>
            if sTy = 0#64 then cDec Γc rt tTy (cDec Γc rt tt0 (fun m' => Q (2#32, ()) m')) m4
            else cDefEqCore Γc tc tTy sTy (fun r =>
              cDec Γc rt sTy (cDec Γc rt tTy (cDec Γc rt tt0 (fun m' => Q (r, ()) m')))) m4) m3)
          m2) m1)) m

@[expose] def lkTcTryUnfoldProjAppSpec (Γc : Env) : Spec [i64, i64] [i64] :=
  fun (tc, e, ()) m Q _ =>
    cCall1 Γc "lk_expr_get_app_fn" [i64] i64 (e, ()) (fun f =>
    cTag Γc f (fun ft m1 =>
      if ft ≠ 11#32 then Q (0#64, ()) m1
      else cWhnfCore Γc tc e 0#32 0#32 (fun en m2 =>
        if en = 0#64 then Q (0#64, ()) m2
        else mTcStRtPool tc (fun _ rt pool =>
          let afterSame (same : BitVec 32) (m3 : Mem 64) : Prop :=
            if same = 2#32 then cDec Γc rt en (cOom Γc tc (fun m' => Q (0#64, ()) m')) m3
            else if same = 0#32 then Q (en, ()) m3
            else cDec Γc rt en (fun m' => Q (0#64, ()) m') m3
          if en = e then afterSame 1#32
          else cCall1 Γc "lk_expr_eqv" [i64, i64, i64, i64] i32 (rt, pool, en, e, ()) afterSame) m2)
        m1)) m

@[expose] def lkTcTryStrLitExpSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    cTag Γc t (fun tt m1 =>
      if tt ≠ 9#32 then Q (2#32, ()) m1
      else cGet Γc t 0#32 (fun l =>
        cTag Γc l (fun lt m2 =>
          if lt ≠ 1#32 then Q (2#32, ()) m2
          else cCall1 Γc "lk_is_str_oflist_app" [i64] i32 (s, ()) (fun iso m3 =>
            if iso = 0#32 then Q (2#32, ()) m3
            else mTcRt tc (fun rt =>
              cCall1 Γc "lk_str_lit_to_ctor" [i64, i64] i64 (rt, t, ()) (fun sc m4 =>
                if sc = 0#64 then cOom Γc tc (fun m' => Q (3#32, ()) m') m4
                else cWhnf Γc tc sc (fun wsc m5 =>
                  if wsc = 0#64 then cDec Γc rt sc (fun m' => Q (3#32, ()) m') m5
                  else cDefEqCore Γc tc wsc s (fun r =>
                    cDec Γc rt wsc (cDec Γc rt sc (fun m' => Q (tcToLbool r, ()) m'))) m5) m4))
              m3) m2)) m1) m

@[expose] def lkTcIsDefEqCorePreSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    let doPi (m1 : Mem 64) : Prop :=
      cCall1 Γc "lk_tc_is_def_eq_proof_irrel" [i64, i64, i64] i32 (tc, t, s, ())
        (fun r m' => Q (r, ()) m') m1
    mTcRt tc (fun rt =>
    cCall1 Γc "lk_tc_quick_is_def_eq" [i64, i64, i64] i32 (tc, t, s, ()) (fun r m1 =>
      if r ≠ 2#32 then Q (r, ()) m1
      else
        let chkBool (m2 : Mem 64) : Prop :=
          cCall1 Γc "lk_tc_is_bool_true" [i64] i32 (s, ()) (fun bs m3 =>
            if bs ≠ 0#32 then
              cWhnf Γc tc t (fun wt m4 =>
                if wt = 0#64 then Q (3#32, ()) m4
                else cCall1 Γc "lk_tc_is_bool_true" [i64] i32 (wt, ()) (fun bt =>
                  cDec Γc rt wt (fun m5 => if bt ≠ 0#32 then Q (1#32, ()) m5 else doPi m5)) m4) m3
            else doPi m3) m2
        cCall1 Γc "lk_expr_has_fvar" [i64] i32 (t, ()) (fun hf m2 =>
          if hf = 0#32 then chkBool m2
          else mRd32 (tc + 36#64) (fun er m3 =>
            if er ≠ 0#32 then chkBool m3 else doPi m3) m2) m1)) m

@[expose] def lkTcIsDefEqCoreFallbacksSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, tN, sN, ()) m Q _ =>
    cCall1 Γc "lk_tc_is_def_eq_app" t3 i32 (tc, tN, sN, ()) (fun a m1 =>
      if a ≠ 0#32 then Q (a, ()) m1
      else cCall1 Γc "lk_tc_try_eta_expansion_core" t3 i32 (tc, tN, sN, ()) (fun e1 m2 =>
        if e1 ≠ 0#32 then Q (e1, ()) m2
        else cCall1 Γc "lk_tc_try_eta_expansion_core" t3 i32 (tc, sN, tN, ()) (fun e2 m3 =>
          if e2 ≠ 0#32 then Q (e2, ()) m3
          else cCall1 Γc "lk_tc_try_eta_struct_core" t3 i32 (tc, tN, sN, ()) (fun es1 m4 =>
            if es1 ≠ 0#32 then Q (es1, ()) m4
            else cCall1 Γc "lk_tc_try_eta_struct_core" t3 i32 (tc, sN, tN, ()) (fun es2 m5 =>
              if es2 ≠ 0#32 then Q (es2, ()) m5
              else cCall1 Γc "lk_tc_try_string_lit_expansion_core" t3 i32 (tc, tN, sN, ())
                (fun sl1 m6 =>
                  if sl1 ≠ 2#32 then Q (lboolToTc sl1, ()) m6
                  else cCall1 Γc "lk_tc_try_string_lit_expansion_core" t3 i32
                    (tc, sN, tN, ()) (fun sl2 m7 =>
                      if sl2 ≠ 2#32 then Q (lboolToTc sl2, ()) m7
                      else cCall1 Γc "lk_tc_is_def_eq_unit_like" t3 i32 (tc, tN, sN, ())
                        (fun u m' => Q (u, ()) m') m7) m6) m5) m4) m3) m2) m1) m

/-- Tail phase of `lk_tc_is_def_eq_core_post`: non-cheap `whnf_core` then recursive / fallbacks. -/
@[expose] def lkTcDefEqPostWhnf (Γc : Env) (tc rt tN sN : BitVec 64) (Q : Post [i32])
    (m0 : Mem 64) : Prop :=
  cWhnfCore Γc tc tN 0#32 0#32 (fun tNN m1 =>
    if tNN = 0#64 then Q (2#32, ()) m1
    else cWhnfCore Γc tc sN 0#32 0#32 (fun sNN m2 =>
      if sNN = 0#64 then cDec Γc rt tNN (fun m' => Q (2#32, ()) m') m2
      else if tNN ≠ tN ∨ sNN ≠ sN then
        cDefEqCore Γc tc tNN sNN (fun r =>
          cDec Γc rt sNN (cDec Γc rt tNN (fun m' => Q (r, ()) m'))) m2
      else cCall1 Γc "lk_tc_is_def_eq_core_fallbacks" [i64, i64, i64] i32 (tc, tN, sN, ())
        (fun r => cDec Γc rt sNN (cDec Γc rt tNN (fun m' => Q (r, ()) m'))) m2) m1) m0

@[expose] def lkTcIsDefEqCorePostSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, tN, sN, ()) m Q _ =>
    mTcStRtPool tc (fun _ rt pool =>
    let doW := lkTcDefEqPostWhnf Γc tc rt tN sN Q
    cTag Γc tN (fun tk =>
    cTag Γc sN (fun sk m1 =>
      if tk = 4#32 ∧ sk = 4#32 then
        cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
        cCall1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, tn, sn, ()) (fun neq m2 =>
          if neq ≠ 0#32 then
            cGet Γc tN 1#32 (fun tl => cGet Γc sN 1#32 (fun sl =>
            cCall1 Γc "lk_tc_level_list_equiv" [i64, i64, i64] i32 (tc, tl, sl, ()) (fun leq m3 =>
              if leq ≠ 0#32 then Q (leq, ()) m3 else doW m3))) m2
          else doW m2))) m1
      else if tk = 1#32 ∧ sk = 1#32 then
        cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
        cCall1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, tn, sn, ()) (fun neq m2 =>
          if neq ≠ 0#32 then Q (1#32, ()) m2 else doW m2))) m1
      else if tk = 11#32 ∧ sk = 11#32 then
        cGet Γc tN 0#32 (fun tn => cGet Γc sN 0#32 (fun sn =>
        cCall1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, tn, sn, ()) (fun neq m2 =>
          if neq ≠ 0#32 then
            cGet Γc tN 1#32 (fun ti => cGet Γc sN 1#32 (fun si =>
            cCall1 Γc "lk_nat_beq" [i64, i64, i64] i64 (pool, ti, si, ()) (fun ieq m3 =>
              if ieq ≠ 0#64 then
                cGet Γc tN 2#32 (fun tc0 => cGet Γc sN 2#32 (fun sc0 =>
                cGet Γc tN 0#32 (fun snm => cGet Γc tN 1#32 (fun sidx =>
                cCall1 Γc "lk_tc_lazy_delta_proj_reduction" [i64, i64, i64, i64, i64] i32
                  (tc, tc0, sc0, snm, sidx, ()) (fun pr m4 =>
                    if pr ≠ 0#32 then Q (pr, ()) m4 else doW m4))))) m3
              else doW m3))) m2
          else doW m2))) m1
      else doW m1))) m

/-- Post-`ScopedExprPair` body of `lk_tc_is_def_eq_core`. -/
@[expose] def lkTcDefEqCorePairBody (Γc : Env) (tc rt t s pair : BitVec 64) (Q : Post [i32])
    (m0 : Mem 64) : Prop :=
  let exitPair (res : BitVec 32) (m' : Mem 64) : Prop :=
    cCall0 Γc "lk_tc_expr_pair_free" [i64, i64] (rt, pair, ())
      (scopedRecDepthExit tc (fun m'' => Q (res, ()) m'')) m'
  if pair = 0#64 then cOom Γc tc (exitPair 2#32) m0
  else
    let afterQuick (m1 : Mem 64) : Prop :=
      cCall1 Γc "lk_tc_lazy_delta_reduction" [i64, i64] i32 (tc, pair, ()) (fun r2 m2 =>
        if r2 ≠ 2#32 then exitPair (lboolToTc r2) m2
        else mRd64 pair (fun p0 => mRd64 (pair + 8#64) (fun p1 =>
          cCall1 Γc "lk_tc_is_def_eq_core_post" [i64, i64, i64] i32 (tc, p0, p1, ())
            (fun r3 => exitPair r3))) m2) m1
    mRd64 pair (fun a0 =>
      if a0 ≠ t then
        mRd64 pair (fun q0 => mRd64 (pair + 8#64) (fun q1 =>
        cCall1 Γc "lk_tc_quick_is_def_eq" [i64, i64, i64] i32 (tc, q0, q1, ()) (fun rq m1 =>
          if rq ≠ 2#32 then exitPair (lboolToTc rq) m1 else afterQuick m1)))
      else mRd64 (pair + 8#64) (fun a1 =>
        if a1 ≠ s then
          mRd64 pair (fun q0 => mRd64 (pair + 8#64) (fun q1 =>
          cCall1 Γc "lk_tc_quick_is_def_eq" [i64, i64, i64] i32 (tc, q0, q1, ()) (fun rq m1 =>
            if rq ≠ 2#32 then exitPair (lboolToTc rq) m1 else afterQuick m1)))
        else afterQuick)) m0

@[expose] def lkTcIsDefEqCoreSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    scopedRecDepthEnter Γc tc (fun m' => Q (2#32, ()) m') (
      cCall0 Γc "lk_tc_sync_env" [i64] (tc, ()) (
      mTcRt tc (fun rt =>
      cCall1 Γc "lk_tc_is_def_eq_core_pre" [i64, i64, i64] i32 (tc, t, s, ()) (fun r1 m1 =>
        if r1 ≠ 2#32 then scopedRecDepthExit tc (fun m' => Q (lboolToTc r1, ()) m') m1
        else cWhnfCore Γc tc t 0#32 1#32 (fun tn0 m2 =>
          if tn0 = 0#64 then scopedRecDepthExit tc (fun m' => Q (2#32, ()) m') m2
          else cWhnfCore Γc tc s 0#32 1#32 (fun sn0 m3 =>
            if sn0 = 0#64 then cDec Γc rt tn0 (scopedRecDepthExit tc (fun m' => Q (2#32, ()) m')) m3
            else cCall1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 16#64, ()) (fun raw m4 =>
              if raw = 0#64 then
                cDec Γc rt tn0 (cDec Γc rt sn0 (lkTcDefEqCorePairBody Γc tc rt t s 0#64 Q)) m4
              else mWrPair64 raw tn0 sn0
                (lkTcDefEqCorePairBody Γc tc rt t s raw Q) m4) m3) m2) m1)))) m

@[expose] def lkTcIsDefEqSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (tc, t, s, ()) m Q _ =>
    cDefEqCore Γc tc t s (fun r m1 =>
      if r = 1#32 then
        mTcStRtPool tc (fun st rt pool =>
        cCall1 Γc "lk_expr_pset_insert" [i64, i64, i64, i64, i64] i32
          (rt, pool, st + 160#64, t, s, ()) (fun ins m2 =>
          if ins = 2#32 then cOom Γc tc (fun m' => Q (2#32, ()) m') m2
          else Q (1#32, ()) m2)) m1
      else Q (r, ()) m1) m

theorem lk_tc_expr_pair_free_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcExprPairFreeSpec Γc xs m Q X →
      Func.wp Γ lk_tc_expr_pair_free.body xs m Q X := by
  dsimp [lk_tc_expr_pair_free]; rintro ⟨rt, pair, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_expr_pair_free_body; dsimp only [lkTcExprPairFreeSpec] at h
  by_cases hp : pair ≠ 0#64
  · rw [ite_eq_left hp] at h; rcases h with ⟨p0, R0, hm0, h⟩; sym => fsteps; ftactic =>
      clear hm0; cdec hsub h; rcases h with ⟨p1, R1, hm1, h⟩; sym => fsteps; ftactic =>
        clear hm1; cdec hsub h; cstep0 hsub h; sym => fsteps
  · ciR h hp; sym => fsteps

theorem lk_tc_is_def_eq_binding_finish_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqBindingFinishSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_binding_finish.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_binding_finish]; rintro ⟨tc, t, s, sData, sN, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_binding_finish_body
  dsimp only [lkTcIsDefEqBindingFinishSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h ti; by_cases hti : ti = 0#64; · ciO hsub h hti
    rw [ite_eq_right hti] at h; sym => fsteps; ftactic =>
      cstep1 hsub h si; by_cases hsi : si = 0#64
      · rw [ite_eq_left hsi] at h; subst hsi; sym => fsteps; ftactic =>
          cstep0 hsub h; cdec hsub h; sym => fsteps
      · rw [ite_eq_right hsi] at h; sym => fsteps; ftactic =>
          cstep1 hsub h r; cdec hsub h; cdec hsub h; sym => fsteps

theorem lk_tc_is_def_eq_args_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqArgsSpec Γc xs m Q X → Func.wp Γ lk_tc_is_def_eq_args.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_args]; rintro ⟨tc, t0, s0, ⟨⟩⟩ m Q X ⟨n0, hn0⟩
  unfold Func.wp lk_tc_is_def_eq_args_body
  refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun s => (s.2.1, s.2.2, ())) (fun s => s.1)
    (fun s ml => lkTcDefEqArgsLoop Γc tc Q s.1 s.2.1 s.2.2 ml)
    (fun L hL => hL (n0, t0, s0) m hn0) ?_
  rintro L ⟨n, t, s⟩ ml hInv ih; dsimp only [Blocks.get]
  cases n with | zero => exact hInv.elim | succ n =>
  dsimp only [lkTcDefEqArgsLoop] at hInv
  refine wp_join_group (fun () m1 => cTag Γc t (fun tt m2 =>
    if tt ≠ 5#32 then cTag Γc s (fun ts m3 => Q (if ts ≠ 5#32 then 1#32 else 0#32, ()) m3) m2
    else Q (0#32, ()) m2) m1) ?_ ?_
  · rintro _ ⟨⟩ m1 hx; dsimp only [Blocks.get]
    refine wp_join_group (fun (r, ()) m' => Q (r, ()) m')
      (fun _ ⟨r, ⟨⟩⟩ m' hq => by dsimp only [Blocks.get] at hq ⊢; sym => fsteps) ?_
    intro Jret hJret; cstep1 hsub hx tt; by_cases htt : tt ≠ 5#32
    · rw [ite_eq_left htt] at hx; sym => fsteps; ftactic =>
        cstep1 hsub hx ts; by_cases hts : ts ≠ 5#32; · rw [ite_eq_left hts] at hx; sym => fsteps
        ciR hx hts; sym => fsteps
    · ciR hx htt; sym => fsteps
  · intro J hJ; cstep1 hsub hInv tt; by_cases htt : tt = 5#32
    · rw [ite_eq_left htt] at hInv; subst htt; sym => fsteps; ftactic =>
        cstep1 hsub hInv ts; by_cases hts : ts = 5#32
        · rw [ite_eq_left hts] at hInv; subst hts; sym => fsteps; ftactic =>
            cstep1 hsub hInv ta; cstep1 hsub hInv sa; cstep1 hsub hInv eq
            by_cases heq : eq ≠ 1#32; · rw [ite_eq_left heq] at hInv; sym => fsteps
            ciR hInv heq; sym => fsteps; ftactic =>
              cstep1 hsub hInv tf; cstep1 hsub hInv sf
              exact ih (n, tf, sf) _ (Nat.lt_succ_self n) hInv
        · rw [ite_eq_right hts] at hInv; sym => fsteps; ftactic => exact hInv
    · rw [ite_eq_right htt] at hInv; sym => fsteps; ftactic => exact hInv

theorem lk_tc_is_def_eq_proof_irrel_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqProofIrrelSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_proof_irrel.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_proof_irrel]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_proof_irrel_body; dsimp only [lkTcIsDefEqProofIrrelSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h tt; by_cases htt : tt = 0#64; · ciL h htt
    rw [ite_eq_right htt] at h; sym => fsteps; ftactic =>
      cstep1 hsub h p; by_cases hp2 : p = 2#32; · ciD hsub h hp2
      rw [ite_eq_right hp2] at h; by_cases hp0 : p = 0#32; · ciD hsub h hp0
      rw [ite_eq_right hp0] at h; sym => fsteps; ftactic =>
        cstep1 hsub h st0; by_cases hst : st0 = 0#64; · ciD hsub h hst
        rw [ite_eq_right hst] at h; sym => fsteps; ftactic =>
          cstep1 hsub h eq; dsimp only [tcToLbool] at h; by_cases heq2 : eq = 2#32
          · rw [ite_eq_left heq2] at h; subst heq2; cdec2 hsub h
          · rw [ite_eq_right heq2] at h; cdec2 hsub h

theorem lk_tc_is_def_eq_offset_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqOffsetSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_offset.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_offset]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_offset_body; dsimp only [lkTcIsDefEqOffsetSpec] at h
  refine wp_join_group (fun () m0 => lkTcOffsetBody Γc tc t s Q m0) ?_ ?_
  · rintro _ ⟨⟩ m0 hb; dsimp only [Blocks.get, lkTcOffsetBody] at hb ⊢
    rcases hb with ⟨st, R1, hm1, rt, R2, hm2, hb⟩; sym => fsteps; ftactic =>
      clear hm1 hm2; cstep1 hsub hb pt; rcases hb with ⟨e1, Re1, hme1, hb⟩
      by_cases he1 : e1 ≠ 0#32
      · rw [ite_eq_left he1] at hb; sym => fsteps_nogrp; ftactic =>
          clear hme1
          refine wp_join_group (fun () m' => Q (3#32, ()) m') (fun _ _ _ hq => by sym => fsteps) ?_
          intro J hJ; by_cases hpt : pt ≠ 0#64
          · rw [ite_eq_left hpt] at hb; sym => fsteps; ftactic => cdec hsub hb; exact hJ () _ hb
          · ciR hb hpt; sym => fsteps; ftactic => exact hb
      ciR hb he1; sym => fsteps_nogrp; ftactic =>
        clear hme1
        refine wp_join_group (fun (opt, ()) m1 => opt = (if pt ≠ 0#64 then pt else 1#64) ∧
          cCall1 Γc "lk_tc_is_nat_succ" t2 i64 (tc, s, ()) (fun ps =>
          mRd32 (tc + 72#64) (fun e2 m2 =>
            if e2 ≠ 0#32 then (if ps ≠ 0#64 then cDec Γc rt ps else id)
              (cDec Γc rt opt (fun m' => Q (3#32, ()) m')) m2
            else let ops := if ps ≠ 0#64 then ps else 1#64
              if pt ≠ 0#64 ∧ ps ≠ 0#64 then cDefEqCore Γc tc pt ps (fun r =>
                cDec Γc rt ops (cDec Γc rt opt (fun m' => Q (tcToLbool r, ()) m'))) m2
              else cDec Γc rt ops (cDec Γc rt opt (fun m' => Q (2#32, ()) m')) m2)) m1) ?_ ?_
        · rintro _ ⟨opt, ⟨⟩⟩ m1 ⟨_, h1⟩; dsimp only [Blocks.get] at h1 ⊢
          cstep1 hsub h1 ps; rcases h1 with ⟨e2, Re2, hme2, h1⟩; by_cases he2 : e2 ≠ 0#32
          · rw [ite_eq_left he2] at h1; sym => fsteps_nogrp; ftactic =>
              clear hme2
              refine wp_join_group (fun () m' => cDec Γc rt opt (fun m'' => Q (3#32, ()) m'') m')
                (fun _ _ _ hd => by dsimp only [Blocks.get]; cdec hsub hd; sym => fsteps) ?_
              intro J hJ; by_cases hps : ps ≠ 0#64
              · rw [ite_eq_left hps] at h1; sym => fsteps; ftactic => cdec hsub h1; exact hJ () _ h1
              · ciR h1 hps; sym => fsteps; ftactic => exact h1
          ciR h1 he2; sym => fsteps_nogrp; ftactic =>
            clear hme2
            refine wp_join_group (fun (ops, ()) m2 => ops = (if ps ≠ 0#64 then ps else 1#64) ∧
              (if pt ≠ 0#64 ∧ ps ≠ 0#64 then cDefEqCore Γc tc pt ps (fun r =>
                cDec Γc rt ops (cDec Γc rt opt (fun m' => Q (tcToLbool r, ()) m'))) m2
              else cDec Γc rt ops (cDec Γc rt opt (fun m' => Q (2#32, ()) m')) m2)) ?_ ?_
            · rintro _ ⟨ops, ⟨⟩⟩ m2 ⟨_, h2⟩; dsimp only [Blocks.get] at h2 ⊢
              refine wp_join_group (fun () m' =>
                cDec Γc rt ops (cDec Γc rt opt (fun m'' => Q (2#32, ()) m'')) m')
                (fun _ _ _ hd => by
                  dsimp only [Blocks.get]; cdec hsub hd; cdec hsub hd; sym => fsteps) ?_
              intro J2 hJ2; by_cases hpt : pt ≠ 0#64
              · by_cases hps : ps ≠ 0#64
                · rw [ite_eq_left ⟨hpt, hps⟩] at h2; sym => fsteps; ftactic =>
                    cstep1 hsub h2 r; dsimp only [tcToLbool] at h2; by_cases hr2 : r = 2#32
                    · rw [ite_eq_left hr2] at h2; subst hr2; cdec2 hsub h2
                    · rw [ite_eq_right hr2] at h2; cdec2 hsub h2
                · rw [ite_eq_right (fun hx => hps hx.2)] at h2; cnot hps
                  sym => fsteps; ftactic => exact h2
              · rw [ite_eq_right (fun hx => hpt hx.1)] at h2; cnot hpt
                sym => fsteps; ftactic => exact h2
            · intro Jops hJops; by_cases hps : ps ≠ 0#64
              · rw [ite_eq_left hps] at h1; sym => fsteps; ftactic =>
                  exact ⟨(ite_eq_left hps).symm, h1⟩
              · ciR h1 hps; sym => fsteps; ftactic => exact ⟨rfl, h1⟩
        · intro Jopt hJopt; by_cases hpt : pt ≠ 0#64
          · rw [ite_eq_left hpt] at hb; sym => fsteps; ftactic => exact ⟨(ite_eq_left hpt).symm, hb⟩
          · ciR hb hpt; sym => fsteps; ftactic => exact ⟨rfl, hb⟩
  · intro J hJ; cstep1 hsub h zt; by_cases hzt : zt ≠ 0#32
    · rw [ite_eq_left hzt] at h; sym => fsteps; ftactic =>
        cstep1 hsub h zs; by_cases hzs : zs ≠ 0#32; · rw [ite_eq_left hzs] at h; sym => fsteps
        ciR h hzs; sym => fsteps; ftactic => exact h
    · ciR h hzt; sym => fsteps; ftactic => exact h

theorem lk_tc_is_def_eq_unit_like_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqUnitLikeSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_unit_like.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_unit_like]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_unit_like_body; dsimp only [lkTcIsDefEqUnitLikeSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h tt0; by_cases htt : tt0 = 0#64; · ciL h htt
    rw [ite_eq_right htt] at h; sym => fsteps; ftactic =>
      cstep1 hsub h tTy; by_cases hty : tTy = 0#64; · ciD hsub h hty
      rw [ite_eq_right hty] at h; sym => fsteps; ftactic =>
        cstep1 hsub h ul; by_cases hul : ul ≠ 1#32; · rw [ite_eq_left hul] at h; cdec2 hsub h
        ciR h hul; sym => fsteps; ftactic =>
          cstep1 hsub h sTy; by_cases hst : sTy = 0#64
          · rw [ite_eq_left hst] at h; subst hst; cdec2 hsub h
          rw [ite_eq_right hst] at h; sym => fsteps; ftactic =>
            cstep1 hsub h r; cdec hsub h; cdec hsub h; cdec hsub h; sym => fsteps

theorem lk_tc_try_unfold_proj_app_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcTryUnfoldProjAppSpec Γc xs m Q X →
      Func.wp Γ lk_tc_try_unfold_proj_app.body xs m Q X := by
  dsimp [lk_tc_try_unfold_proj_app]; rintro ⟨tc, e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_try_unfold_proj_app_body; dsimp only [lkTcTryUnfoldProjAppSpec] at h
  cstep1 hsub h f; cstep1 hsub h ft; by_cases hft : ft ≠ 11#32
  · rw [ite_eq_left hft] at h; sym => fsteps
  ciR h hft; sym => fsteps; ftactic =>
    cstep1 hsub h en; by_cases hen : en = 0#64; · ciL h hen
    rw [ite_eq_right hen] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, pool, R3, hm3, h⟩
    sym => fsteps_nogrp; ftactic =>
      clear hm1 hm2
      refine wp_join_group (fun (same, ()) m3 =>
        if same = 2#32 then cDec Γc rt en (cOom Γc tc (fun m' => Q (0#64, ()) m')) m3
        else if same = 0#32 then Q (en, ()) m3
        else cDec Γc rt en (fun m' => Q (0#64, ()) m') m3) ?_ ?_
      · rintro _ ⟨same, ⟨⟩⟩ m3 hs; dsimp only [Blocks.get] at hs ⊢; clear hm3
        by_cases hs2 : same = 2#32
        · rw [ite_eq_left hs2] at hs; subst hs2; sym => fsteps; ftactic =>
            cdec hsub hs; cstep0 hsub hs; sym => fsteps
        rw [ite_eq_right hs2] at hs; by_cases hs0 : same = 0#32; · ciL hs hs0
        rw [ite_eq_right hs0] at hs; cdec1 hsub hs
      · intro J hJ; dsimp only at h; by_cases heq : en = e
        · rw [ite_eq_left heq] at h; subst heq; sym => fsteps; ftactic => clear hm3; exact h
        · rw [ite_eq_right heq] at h; sym => fsteps; ftactic =>
            clear hm3; cstep1 hsub h same; exact hJ (same, ()) _ h

theorem lk_tc_try_string_lit_expansion_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcTryStrLitExpSpec Γc xs m Q X →
      Func.wp Γ lk_tc_try_string_lit_expansion_core.body xs m Q X := by
  dsimp [lk_tc_try_string_lit_expansion_core]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_try_string_lit_expansion_core_body; dsimp only [lkTcTryStrLitExpSpec] at h
  cstep1 hsub h tt; by_cases htt : tt ≠ 9#32; · rw [ite_eq_left htt] at h; sym => fsteps
  ciR h htt; sym => fsteps; ftactic =>
    cstep1 hsub h l; cstep1 hsub h lt; by_cases hlt : lt ≠ 1#32
    · rw [ite_eq_left hlt] at h; sym => fsteps
    ciR h hlt; sym => fsteps; ftactic =>
      cstep1 hsub h iso; by_cases hiso : iso = 0#32; · ciL h hiso
      rw [ite_eq_right hiso] at h; rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩
      sym => fsteps; ftactic =>
        clear hm1 hm2; cstep1 hsub h sc; by_cases hsc : sc = 0#64; · ciO hsub h hsc
        rw [ite_eq_right hsc] at h; sym => fsteps; ftactic =>
          cstep1 hsub h wsc; by_cases hw : wsc = 0#64; · ciD hsub h hw
          rw [ite_eq_right hw] at h; sym => fsteps; ftactic =>
            cstep1 hsub h r; dsimp only [tcToLbool] at h; by_cases hr2 : r = 2#32
            · rw [ite_eq_left hr2] at h; subst hr2; cdec2 hsub h
            · rw [ite_eq_right hr2] at h; cdec2 hsub h

theorem lk_tc_is_def_eq_core_pre_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqCorePreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_core_pre.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_core_pre]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_core_pre_body; dsimp only [lkTcIsDefEqCorePreSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, h⟩; sym => fsteps; ftactic =>
    clear hm1 hm2; cstep1 hsub h r; by_cases hr : r ≠ 2#32
    · rw [ite_eq_left hr] at h; sym => fsteps
    ciR h hr; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun () m1 => cCall1 Γc "lk_tc_is_def_eq_proof_irrel" t3 i32
        (tc, t, s, ()) (fun r m' => Q (r, ()) m') m1)
        (fun _ _ _ hp => by dsimp only [Blocks.get]; cstep1 hsub hp r; sym => fsteps) ?_
      intro Jpi hJpi
      refine wp_join_group (fun () m2 => cCall1 Γc "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m3 =>
        if bs ≠ 0#32 then cWhnf Γc tc t (fun wt m4 => if wt = 0#64 then Q (3#32, ()) m4
          else cCall1 Γc "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bt => cDec Γc rt wt (fun m5 =>
            if bt ≠ 0#32 then Q (1#32, ()) m5 else cCall1 Γc "lk_tc_is_def_eq_proof_irrel" t3 i32
              (tc, t, s, ()) (fun r m' => Q (r, ()) m') m5)) m4) m3
        else cCall1 Γc "lk_tc_is_def_eq_proof_irrel" t3 i32 (tc, t, s, ())
          (fun r m' => Q (r, ()) m') m3) m2) ?_ ?_
      · rintro _ ⟨⟩ m2 hcb; dsimp only [Blocks.get]; cstep1 hsub hcb bs; by_cases hbs : bs ≠ 0#32
        · rw [ite_eq_left hbs] at hcb; sym => fsteps; ftactic =>
            cstep1 hsub hcb wt; by_cases hwt : wt = 0#64; · ciL hcb hwt
            rw [ite_eq_right hwt] at hcb; sym => fsteps; ftactic =>
              cstep1 hsub hcb bt; cdec hsub hcb; by_cases hbt : bt ≠ 0#32
              · rw [ite_eq_left hbt] at hcb; sym => fsteps
              · ciR hcb hbt; sym => fsteps; ftactic => exact hcb
        · ciR hcb hbs; sym => fsteps; ftactic => exact hcb
      · intro Jcb hJcb; cstep1 hsub h hf; by_cases hhf : hf = 0#32
        · rw [ite_eq_left hhf] at h; subst hhf; sym => fsteps; ftactic => exact h
        rw [ite_eq_right hhf] at h; rcases h with ⟨er, Re, hme, h⟩; by_cases her : er ≠ 0#32
        · rw [ite_eq_left her] at h; sym => fsteps; ftactic => clear hme; exact h
        · ciR h her; sym => fsteps; ftactic => clear hme; exact h

theorem lk_tc_is_def_eq_core_fallbacks_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqCoreFallbacksSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_core_fallbacks.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_core_fallbacks]; rintro ⟨tc, tN, sN, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_core_fallbacks_body
  dsimp only [lkTcIsDefEqCoreFallbacksSpec] at h
  cstep1 hsub h a; by_cases ha : a ≠ 0#32; · rw [ite_eq_left ha] at h; sym => fsteps
  ciR h ha; sym => fsteps; ftactic =>
  cstep1 hsub h e1; by_cases he1 : e1 ≠ 0#32; · rw [ite_eq_left he1] at h; sym => fsteps
  ciR h he1; sym => fsteps; ftactic =>
  cstep1 hsub h e2; by_cases he2 : e2 ≠ 0#32; · rw [ite_eq_left he2] at h; sym => fsteps
  ciR h he2; sym => fsteps; ftactic =>
  cstep1 hsub h es1; by_cases hes1 : es1 ≠ 0#32; · rw [ite_eq_left hes1] at h; sym => fsteps
  ciR h hes1; sym => fsteps; ftactic =>
  cstep1 hsub h es2; by_cases hes2 : es2 ≠ 0#32; · rw [ite_eq_left hes2] at h; sym => fsteps
  ciR h hes2; sym => fsteps; ftactic =>
  cstep1 hsub h sl1; by_cases hsl1 : sl1 ≠ 2#32
  · rw [ite_eq_left hsl1] at h; dsimp only [lboolToTc] at h; by_cases h3 : sl1 = 3#32
    · ciL h h3
    · rw [ite_eq_right h3] at h; sym => fsteps
  ciR h hsl1; sym => fsteps; ftactic =>
  cstep1 hsub h sl2; by_cases hsl2 : sl2 ≠ 2#32
  · rw [ite_eq_left hsl2] at h; dsimp only [lboolToTc] at h; by_cases h3 : sl2 = 3#32
    · ciL h h3
    · rw [ite_eq_right h3] at h; sym => fsteps
  ciR h hsl2; cret1 hsub h

theorem lk_tc_is_def_eq_core_post_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqCorePostSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_core_post.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_core_post]; rintro ⟨tc, tN, sN, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_core_post_body; dsimp only [lkTcIsDefEqCorePostSpec] at h
  rcases h with ⟨st, R1, hm1, rt, R2, hm2, pool, R3, hm3, h⟩
  sym => fsteps; ftactic =>
    clear hm1 hm2 hm3; cstep1 hsub h tk; cstep1 hsub h sk
    refine wp_join_group (fun () m0 => lkTcDefEqPostWhnf Γc tc rt tN sN Q m0) ?_ ?_
    · rintro _ ⟨⟩ m0 hw; dsimp only [Blocks.get, lkTcDefEqPostWhnf] at hw ⊢
      cstep1 hsub hw tNN; by_cases ht0 : tNN = 0#64; · ciL hw ht0
      rw [ite_eq_right ht0] at hw; sym => fsteps; ftactic =>
        cstep1 hsub hw sNN; by_cases hs0 : sNN = 0#64; · ciD hsub hw hs0
        rw [ite_eq_right hs0] at hw; sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun () m' => cDefEqCore Γc tc tNN sNN (fun r =>
            cDec Γc rt sNN (cDec Γc rt tNN (fun m'' => Q (r, ()) m''))) m')
            (fun _ _ _ hr => by
              dsimp only [Blocks.get]; cstep1 hsub hr r
              cdec hsub hr; cdec hsub hr; sym => fsteps) ?_
          intro Jrec hJrec; by_cases hchg : tNN ≠ tN ∨ sNN ≠ sN
          · rw [ite_eq_left hchg] at hw; rcases hchg with h1 | h2
            · sym => fsteps; ftactic => exact hw
            · by_cases h1 : tNN ≠ tN; · sym => fsteps; ftactic => exact hw
              cnot h1; sym => fsteps; ftactic => exact hw
          · rw [ite_eq_right hchg] at hw
            have h1e : tNN = tN := Decidable.of_not_not fun hx => hchg (Or.inl hx)
            have h2e : sNN = sN := Decidable.of_not_not fun hx => hchg (Or.inr hx)
            subst h1e h2e; sym => fsteps; ftactic =>
              cstep1 hsub hw r; cdec hsub hw; cdec hsub hw; sym => fsteps
    · intro Jw hJw; by_cases hc4 : tk = 4#32 ∧ sk = 4#32
      · rw [ite_eq_left hc4] at h; rcases hc4 with ⟨rfl, rfl⟩; sym => fsteps; ftactic =>
          cstep1 hsub h tn; cstep1 hsub h sn; cstep1 hsub h neq; by_cases hneq : neq ≠ 0#32
          · rw [ite_eq_left hneq] at h; sym => fsteps; ftactic =>
              cstep1 hsub h tl; cstep1 hsub h sl; cstep1 hsub h leq; by_cases hleq : leq ≠ 0#32
              · rw [ite_eq_left hleq] at h; sym => fsteps
              · ciR h hleq; sym => fsteps; ftactic => exact h
          · ciR h hneq; sym => fsteps; ftactic => exact h
      rw [ite_eq_right hc4] at h; by_cases hc1 : tk = 1#32 ∧ sk = 1#32
      · rw [ite_eq_left hc1] at h; rcases hc1 with ⟨rfl, rfl⟩; sym => fsteps; ftactic =>
          cstep1 hsub h tn; cstep1 hsub h sn; cstep1 hsub h neq; by_cases hneq : neq ≠ 0#32
          · rw [ite_eq_left hneq] at h; sym => fsteps
          · ciR h hneq; sym => fsteps; ftactic => exact h
      rw [ite_eq_right hc1] at h; by_cases hc11 : tk = 11#32 ∧ sk = 11#32
      · rw [ite_eq_left hc11] at h; rcases hc11 with ⟨rfl, rfl⟩; sym => fsteps; ftactic =>
          cstep1 hsub h tn; cstep1 hsub h sn; cstep1 hsub h neq; by_cases hneq : neq ≠ 0#32
          · rw [ite_eq_left hneq] at h; sym => fsteps; ftactic =>
              cstep1 hsub h ti; cstep1 hsub h si; cstep1 hsub h ieq; by_cases hieq : ieq ≠ 0#64
              · rw [ite_eq_left hieq] at h; sym => fsteps; ftactic =>
                  cstep1 hsub h tc0; cstep1 hsub h sc0; cstep1 hsub h snm; cstep1 hsub h sidx
                  cstep1 hsub h pr; by_cases hpr : pr ≠ 0#32
                  · rw [ite_eq_left hpr] at h; sym => fsteps
                  · ciR h hpr; sym => fsteps; ftactic => exact h
              · ciR h hieq; sym => fsteps; ftactic => exact h
          · ciR h hneq; sym => fsteps; ftactic => exact h
      rw [ite_eq_right hc11] at h; by_cases htk4 : tk = 4#32
      · subst htk4; have _ : sk ≠ 4#32 := fun hs => hc4 ⟨rfl, hs⟩; sym => fsteps; ftactic => exact h
      by_cases htk1 : tk = 1#32
      · subst htk1; have _ : sk ≠ 1#32 := fun hs => hc1 ⟨rfl, hs⟩; sym => fsteps; ftactic => exact h
      by_cases htk11 : tk = 11#32
      · subst htk11; have _ : sk ≠ 11#32 := fun hs => hc11 ⟨rfl, hs⟩
        sym => fsteps; ftactic => exact h
      · sym => fsteps; ftactic => exact h

theorem lk_tc_is_def_eq_core_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqCoreSpec Γc xs m Q X →
      Func.wp Γ lk_tc_is_def_eq_core.body xs m Q X := by
  dsimp [lk_tc_is_def_eq_core]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_core_body; dsimp only [lkTcIsDefEqCoreSpec] at h
  refine wp_join_group (fun p m1 =>
    tc = p.1 ∧ (if p.2.1 = 0#32 then Q (2#32, ()) m1 else
      cCall0 Γc "lk_tc_sync_env" [i64] (tc, ()) (
      mTcRt tc (fun rt =>
      cCall1 Γc "lk_tc_is_def_eq_core_pre" [i64, i64, i64] i32 (tc, t, s, ()) (fun r1 m2 =>
        if r1 ≠ 2#32 then scopedRecDepthExit tc (fun m' => Q (lboolToTc r1, ()) m') m2
        else cWhnfCore Γc tc t 0#32 1#32 (fun tn0 m3 =>
          if tn0 = 0#64 then scopedRecDepthExit tc (fun m' => Q (2#32, ()) m') m3
          else cWhnfCore Γc tc s 0#32 1#32 (fun sn0 m4 =>
            if sn0 = 0#64 then cDec Γc rt tn0 (scopedRecDepthExit tc (fun m' => Q (2#32, ()) m')) m4
            else cCall1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 16#64, ()) (fun raw m5 =>
              if raw = 0#64 then
                cDec Γc rt tn0 (cDec Γc rt sn0 (lkTcDefEqCorePairBody Γc tc rt t s 0#64 Q)) m5
              else mWrPair64 raw tn0 sn0
                (lkTcDefEqCorePairBody Γc tc rt t s raw Q) m5) m4) m3) m2))) m1)) ?_ ?_
  · rintro _ ⟨_, ok, pad, ⟨⟩⟩ m1 ⟨rfl, hg⟩; dsimp only [Blocks.get] at hg ⊢
    by_cases hok : ok = 0#32; · ciL hg hok
    rw [ite_eq_right hok] at hg; sym => fsteps; ftactic =>
      cstep0 hsub hg; rcases hg with ⟨st, R1, hm1, rt, R2, hm2, hg⟩; sym => fsteps; ftactic =>
        clear hm1 hm2; cstep1 hsub hg r1; by_cases hr1 : r1 ≠ 2#32
        · rw [ite_eq_left hr1] at hg; dsimp only [lboolToTc] at hg; by_cases h3 : r1 = 3#32
          · rw [ite_eq_left h3] at hg; subst h3; crexit hg
          · rw [ite_eq_right h3] at hg; crexit hg
        rw [ite_eq_right hr1] at hg; cnot hr1; sym => fsteps; ftactic =>
          cstep1 hsub hg tn0; by_cases htn : tn0 = 0#64
          · rw [ite_eq_left htn] at hg; subst htn; crexit hg
          rw [ite_eq_right htn] at hg; sym => fsteps; ftactic =>
            cstep1 hsub hg sn0; by_cases hsn : sn0 = 0#64
            · rw [ite_eq_left hsn] at hg; subst hsn; sym => fsteps; ftactic =>
                cdec hsub hg; crexit hg
            rw [ite_eq_right hsn] at hg; sym => fsteps_nogrp; ftactic =>
              refine wp_join_group (fun (rt', pair, ()) m5 =>
                rt = rt' ∧ lkTcDefEqCorePairBody Γc tc rt t s pair Q m5) ?_ ?_
              · rintro _ ⟨_, pair, ⟨⟩⟩ m5 ⟨rfl, hp⟩
                dsimp only [Blocks.get, lkTcDefEqCorePairBody] at hp ⊢
                by_cases hp0 : pair = 0#64
                · rw [ite_eq_left hp0] at hp; subst hp0; sym => fsteps; ftactic =>
                    cstep0 hsub hp; cstep0 hsub hp; crexit hp
                rw [ite_eq_right hp0] at hp; sym => fsteps_nogrp; ftactic =>
                  let Plazy (m6 : Mem 64) : Prop :=
                    cCall1 Γc "lk_tc_lazy_delta_reduction" t2 i32 (tc, pair, ()) (fun r2 m7 =>
                      if r2 ≠ 2#32 then cCall0 Γc "lk_tc_expr_pair_free" t2 (rt, pair, ())
                        (scopedRecDepthExit tc (fun m'' => Q (lboolToTc r2, ()) m'')) m7
                      else mRd64 pair (fun p0 => mRd64 (pair + 8#64) (fun p1 =>
                        cCall1 Γc "lk_tc_is_def_eq_core_post" t3 i32 (tc, p0, p1, ())
                          (fun r3 => cCall0 Γc "lk_tc_expr_pair_free" t2 (rt, pair, ())
                            (scopedRecDepthExit tc (fun m'' => Q (r3, ()) m''))))) m7) m6
                  refine wp_join_group (fun (_ : Tup Val [i32]) m6 => Plazy m6) ?_ ?_
                  · rintro _ ⟨_, ⟨⟩⟩ m6 hl; dsimp only [Blocks.get, Plazy] at hl ⊢
                    cstep1 hsub hl r2; by_cases hr2 : r2 ≠ 2#32
                    · rw [ite_eq_left hr2] at hl; dsimp only [lboolToTc] at hl
                      by_cases h3 : r2 = 3#32
                      · rw [ite_eq_left h3] at hl; subst h3; sym => fsteps; ftactic =>
                          cstep0 hsub hl; crexit hl
                      · rw [ite_eq_right h3] at hl; sym => fsteps; ftactic =>
                          cstep0 hsub hl; crexit hl
                    ciR hl hr2; rcases hl with ⟨p0, R0, hm0, p1, R1, hm1, hl⟩
                    sym => fsteps; ftactic =>
                      clear hm0 hm1; cstep1 hsub hl r3; cstep0 hsub hl; crexit hl
                  · intro Jl hJl
                    refine wp_join_group (fun () m6 =>
                      mRd64 pair (fun q0 => mRd64 (pair + 8#64) (fun q1 =>
                      cCall1 Γc "lk_tc_quick_is_def_eq" t3 i32 (tc, q0, q1, ()) (fun rq m7 =>
                        if rq ≠ 2#32 then cCall0 Γc "lk_tc_expr_pair_free" t2 (rt, pair, ())
                          (scopedRecDepthExit tc (fun m'' => Q (lboolToTc rq, ()) m'')) m7
                        else Plazy m7))) m6) ?_ ?_
                    · rintro _ ⟨⟩ m6 hq; dsimp only [Blocks.get]
                      rcases hq with ⟨q0, R0, hm0, q1, R1, hm1, hq⟩; sym => fsteps; ftactic =>
                        clear hm0 hm1; cstep1 hsub hq rq; by_cases hrq : rq ≠ 2#32
                        · rw [ite_eq_left hrq] at hq; dsimp only [lboolToTc] at hq
                          by_cases h3 : rq = 3#32
                          · rw [ite_eq_left h3] at hq; subst h3; sym => fsteps; ftactic =>
                              cstep0 hsub hq; crexit hq
                          · rw [ite_eq_right h3] at hq; sym => fsteps; ftactic =>
                              cstep0 hsub hq; crexit hq
                        · ciR hq hrq; sym => fsteps
                    · intro Jq hJq; rcases hp with ⟨a0, R0, hm0, hp⟩; by_cases ha0 : a0 ≠ t
                      · rw [ite_eq_left ha0] at hp; sym => fsteps; ftactic => clear hm0; exact hp
                      ciR hp ha0; rcases hp with ⟨a1, R1, hm1, hp⟩; by_cases ha1 : a1 ≠ s
                      · rw [ite_eq_left ha1] at hp; sym => fsteps; ftactic =>
                          clear hm0 hm1; exact hp
                      · ciR hp ha1; sym => fsteps; ftactic => clear hm0 hm1; exact hp
              · intro Jp hJp; cstep1 hsub hg raw; by_cases hraw : raw = 0#64
                · rw [ite_eq_left hraw] at hg; subst hraw; sym => fsteps; ftactic =>
                    cdec hsub hg; cdec hsub hg; exact hJp (rt, 0#64, ()) _ ⟨rfl, hg⟩
                · rw [ite_eq_right hraw] at hg; rcases hg with ⟨o0, o1, R0, hm0, hg⟩
                  sym => fsteps; ftactic => exact ⟨rfl, hg _ (by framecalc)⟩
  · intro Jg hJg; rcases h with ⟨err, Re, hme, h⟩
    by_cases herr : err ≠ 0#32
    · rw [ite_eq_left herr] at h; sym => fsteps; ftactic => exact ⟨rfl, h⟩
    · rw [ite_eq_right herr] at h; have hez : err = 0#32 := Decidable.of_not_not herr; subst hez
      rcases h with ⟨rd, maxRd, fuel, Rr, hmr, h⟩
      cases hult : rd.ult maxRd
      · simp only [hult, ↓reduceIte] at h; sym => fsteps; ftactic =>
          clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
      · simp only [hult, Bool.true_eq_false, ↓reduceIte] at h
        by_cases hfl0 : fuel = 0#64
        · rw [ite_eq_left hfl0] at h; subst hfl0; sym => fsteps; ftactic =>
            clear hme hmr; cstep0 hsub h; exact hJg (tc, 0#32, 0#32, ()) _ ⟨rfl, h⟩
        · rw [ite_eq_right hfl0] at h; sym => fsteps; ftactic =>
            clear hme; exact ⟨rfl, h _ (by framecalc)⟩

theorem lk_tc_is_def_eq_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkTcIsDefEqSpec Γc xs m Q X → Func.wp Γ lk_tc_is_def_eq.body xs m Q X := by
  dsimp [lk_tc_is_def_eq]; rintro ⟨tc, t, s, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_tc_is_def_eq_body; dsimp only [lkTcIsDefEqSpec] at h
  cstep1 hsub h r; by_cases hr : r = 1#32
  · rw [ite_eq_left hr] at h; subst hr
    rcases h with ⟨st, R1, hm1, rt, R2, hm2, pool, R3, hm3, h⟩
    sym => fsteps; ftactic =>
      clear hm1 hm2 hm3; cstep1 hsub h ins; by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2] at h; subst hi2; sym => fsteps; ftactic => cstep0 hsub h; sym => fsteps
      · rw [ite_eq_right hi2] at h; sym => fsteps
  · rw [ite_eq_right hr] at h; sym => fsteps

end

private theorem lkTcCoreWpPart1_std3_bundle : True := by
  let _ := @lk_tc_ensure_sort_core_wp; let _ := @lk_tc_ensure_pi_core_wp
  let _ := @lk_tc_ensure_sort_wp; let _ := @lk_tc_ensure_pi_wp
  let _ := @lk_tc_ensure_type_wp; let _ := @lk_tc_is_prop_wp
  let _ := @lk_tc_whnf_fvar_wp; let _ := @lk_tc_reduce_proj_wp
  let _ := @lk_tc_whnf_core_beta_wp; let _ := @lk_tc_whnf_wp
  let _ := @lk_tc_infer_fvar_wp; let _ := @lk_tc_infer_lit_wp
  let _ := @lk_tc_infer_constant_wp; let _ := @lk_tc_infer_let_check_one_wp
  let _ := @lk_tc_infer_type_dispatch_wp; let _ := @lk_tc_infer_type_core_wp
  let _ := @lk_tc_infer_wp; let _ := @lk_tc_check_wp
  let _ := @lk_tc_reduce_recursor_wp; let _ := @lk_tc_quot_reduce_rec_wp
  let _ := @lk_tc_mk_nullary_cnstr_wp; let _ := @lk_tc_expr_pair_free_wp
  let _ := @lk_tc_is_def_eq_binding_finish_wp; let _ := @lk_tc_is_def_eq_args_wp
  let _ := @lk_tc_is_def_eq_proof_irrel_wp; let _ := @lk_tc_is_def_eq_offset_wp
  let _ := @lk_tc_is_def_eq_unit_like_wp; let _ := @lk_tc_try_unfold_proj_app_wp
  let _ := @lk_tc_try_string_lit_expansion_core_wp; let _ := @lk_tc_is_def_eq_core_pre_wp
  let _ := @lk_tc_is_def_eq_core_fallbacks_wp; let _ := @lk_tc_is_def_eq_core_post_wp
  let _ := @lk_tc_is_def_eq_core_wp; let _ := @lk_tc_is_def_eq_wp
  trivial

#assert_std3 lkTcCoreWpPart1_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
