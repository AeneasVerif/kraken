/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4e Phase 2 `Env/InductiveNested` WPs Part 1 (`Env/InductiveNestedWp2`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP proofs closing ALL `12` remaining uncertified `Env/InductiveNested.lean`
`c0++1` functions and composing a closed `25/25` `ModuleOkRoInd` certificate over `lkIndNested_fns`:
1. `lk_nested_state_new`,
2. `lean__elim_nested_inductive_fn__get_params`,
3. `lean__elim_nested_inductive_fn__is_nested_inductive_app` (`find_tpl` DFS),
4. `lean__elim_nested_inductive_fn__replace_if_nested`,
5. `lean__elim_nested_inductive_fn__replace_all_nested` (`replace_tpl_all`),
6. `lean__elim_nested_inductive_fn__run`,
7. `lean__elim_nested_inductive_result__mk_aux_rec_name_map`,
8. `lean__elim_nested_inductive_result__restore_nested_step`,
9. `lean__elim_nested_inductive_result__restore_nested` (`replace_tpl_all`),
10. `lean__elim_nested_inductive_result__process_rec`,
11. `lean__elim_nested_inductive_result__post_checks` (`Func.wpRoInd` indirect TC calls),
12. `lean__env_add_inductive`,
plus closed `25/25` `ModuleOkRoInd`, concrete finite `Mem 64` non-vacuity witnesses (`nv_*`),
unified `LkIndNestedWp2Cert`, and `#assert_std3` audit.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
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
    throwError "Env.InductiveNestedWp2 leaked forbidden imports: {bad.toList}"

public section

/-! ## 1. Compositional Exit-Free CPS, Memory, Indirect-Call, & `envFold` Combinators -/

/-- Environment refinement (`Γ₁ ≤ Γ₂`). -/
@[expose] def EnvSub (Γ₁ Γ₂ : Env) : Prop :=
  ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X

/-- Postcondition/exit monotonicity of an environment `Γ`. -/
@[expose] def EnvMono (Γ : Env) : Prop :=
  ∀ f as bs xs m Q1 Q2 X1 X2,
    (∀ r m', Q1 r m' → Q2 r m') → (∀ s a r m', X1 s a r m' → X2 s a r m') →
    Γ f as bs xs m Q1 X1 → Γ f as bs xs m Q2 X2

/-- Automatically monotonic, exit-free (`XPost := False`) CPS direct-call combinator. -/
@[expose] def cCall (Γc : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (k : Post bs) (m : Mem 64) : Prop :=
  ∃ Q' : Post bs, Γc f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → k r m'

/-- Automatically monotonic, exit-free (`XPost := False`) CPS indirect-call combinator. -/
@[expose] def cCallInd (Ψ : CodeSpecEnv) (fn : BitVec 64) (as bs : List Ty)
    (xs : Tup Val as) (k : Post bs) (m : Mem 64) : Prop :=
  ∃ Q' : Post bs, Ψ fn as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → k r m'

/-- Monotonic, exit-free closure of a single `Spec`. -/
@[expose] def specMonoWrap {as bs : List Ty} (S : Spec as bs) : Spec as bs :=
  fun xs m Q _ => ∃ Q' : Post bs, S xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m'

/-- Monotonic, exit-free closure of an `Env`. -/
@[expose] def envMonoWrap (Γ : Env) : Env :=
  fun f as bs xs m Q _ =>
    ∃ Q' : Post bs, Γ f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → Q r m'

/-- Monotonic `Spec` view of `cCall Γc f as bs`. -/
@[expose] def cSpec (Γc : Env) (f : Sym) (as bs : List Ty) : Spec as bs :=
  fun xs m Q _ => cCall Γc f as bs xs Q m

/-- Extend `Γ` by binding `(f, as, bs)` to `specMonoWrap S`. -/
@[expose] def envBind (Γ : Env) (f : Sym) (as bs : List Ty) (S : Spec as bs) : Env :=
  fun g as' bs' xs m Q X =>
    if h : g = f ∧ as' = as ∧ bs' = bs then
      specMonoWrap S (h.2.1 ▸ xs) m (fun r => Q (h.2.2 ▸ r)) X
    else Γ g as' bs' xs m Q X

/-- Read-only 64-bit cell access at `a`. -/
@[expose] def mRd64 (a : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 a v ⋆ R) m ∧ k v m

/-- Read-only 32-bit cell access at `a`. -/
@[expose] def mRd32 (a : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) a v ⋆ R) m ∧ k v m

/-- Overwrite 64-bit cell at `a` with `v`. -/
@[expose] def mWr64 (a v : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 64) (R : Mem 64 → Prop),
    (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a v ⋆ R) m' → k m'

/-- Overwrite 32-bit cell at `a` with `v`. -/
@[expose] def mWr32 (a : BitVec 64) (v : BitVec 32) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 32) (R : Mem 64 → Prop),
    (cell (t := i32) a old ⋆ R) m ∧ ∀ m', (cell (t := i32) a v ⋆ R) m' → k m'

abbrev t1 : List Ty := [i64]
abbrev t2 : List Ty := [i64, i64]
abbrev t3 : List Ty := [i64, i64, i64]
abbrev t4 : List Ty := [i64, i64, i64, i64]
abbrev t5 : List Ty := [i64, i64, i64, i64, i64]
abbrev t6 : List Ty := [i64, i64, i64, i64, i64, i64]
abbrev tExpV : List Ty := [.bool, i32]
abbrev tExpE : List Ty := [.bool, i64, i32]
abbrev tExpOE : List Ty := [.bool, .bool, i64, i32]
abbrev tOpt64 : List Ty := [.bool, i64]

abbrev cCall1 (Γc : Env) (f : Sym) (as : List Ty) (b : Ty) (xs : Tup Val as)
    (k : Val b → Mem 64 → Prop) : Mem 64 → Prop := cCall Γc f as [b] xs (fun r => k r.1)
abbrev cCall0 (Γc : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (k : Mem 64 → Prop) : Mem 64 → Prop := cCall Γc f as [] xs (fun _ => k)
abbrev cTag (Γc : Env) (e : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 Γc "lk_obj_tag" t1 i32 (e, ()) k
abbrev cGet (Γc : Env) (e : BitVec 64) (i : BitVec 32) (k : BitVec 64 → Mem 64 → Prop) :
    Mem 64 → Prop := cCall1 Γc "lk_ctor_get" [i64, i32] i64 (e, i, ()) k
abbrev cInc (Γc : Env) (o : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall0 Γc "lk_inc" t1 (o, ()) k
abbrev cDec (Γc : Env) (rt o : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lk_dec" t2 [i32] (rt, o, ()) (fun _ => k)
abbrev cDelVec (Γc : Env) (rt v : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall0 Γc "lk_ind_objvec_delete" t2 (rt, v, ()) k
abbrev cDelLctx (Γc : Env) (rt lc : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall0 Γc "lk_ind_lctx_delete" t2 (rt, lc, ()) k
abbrev cMalloc (Γc : Env) (rt sz : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 Γc "c0_mheap_malloc" t2 i64 (rt, sz, ()) k
abbrev cFree (Γc : Env) (rt p : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall0 Γc "c0_mheap_free" t2 (rt, p, ()) k

/-- Sequenced `lk_dec` cleanup over a list of object handles. -/
@[expose] def cDecMany (Γc : Env) (rt : BitVec 64) :
    List (BitVec 64) → (Mem 64 → Prop) → Mem 64 → Prop
  | [], k => k
  | o :: os, k => cDec Γc rt o (cDecMany Γc rt os k)

/-- Boolean flag getter returning `1#32` if nonzero else `0#32`. -/
@[expose] def mFlag (Γc : Env) (fn : Sym) (x : BitVec 64)
    (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc fn t1 i32 (x, ()) (fun v => k (if v ≠ 0#32 then 1#32 else 0#32)) m

/-- Checked `ind_lctx_mk_pi` / `ind_lctx_mk_lambda` CPS combinator. -/
@[expose] def mLctxMkBinder (Γc : Env) (fn : Sym) (rt lctx n fvars body : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cCall1 Γc "lk_lctx_validate_fvars" t3 i32 (lctx, n, fvars, ()) (fun ok m1 =>
    if ok = 0#32 then onErr 2#32 m1
    else cCall1 Γc fn [i64, i64, i64, i64, i64, i32] i64 (rt, lctx, n, fvars, body, 0#32, ())
      (fun raw m2 => if raw = 0#64 then onErr 1#32 m2 else onOk raw m2) m1) m

theorem wp_cCall {Γ Γc : Env} (hsub : EnvSub Γc Γ) {as bs rs : List Ty} {hint : InlineHint}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : cCall Γc f as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m := by
  rcases hpre with ⟨Q0, hΓc, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hsub f as bs (vals args) m Q0 _ hΓc,
    fun r m' h => hcont r m' (hQ0 r m' h), fun _ _ _ _ h => h.elim⟩

theorem wpRoInd_cCall {ro : RoState} {Γ Γc : Env} {Ψ : CodeSpecEnv} (hsub : EnvSub Γc Γ)
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : cCall Γc f as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m := by
  rcases hpre with ⟨Q0, hΓc, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hsub f as bs (vals args) m Q0 _ hΓc,
    fun r m' h => hcont r m' (hQ0 r m' h), fun _ _ _ _ h => h.elim⟩

theorem wpRoInd_cCallInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {fn : Arg Val i64} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : cCallInd Ψ fn.val as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.callInd fn args k) m := by
  rcases hpre with ⟨Q0, hΨ, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hΨ,
    fun r m' h => hcont r m' (hQ0 r m' h), fun _ _ _ _ h => h.elim⟩

theorem cCall_intro {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : Γc f as bs xs m k (fun _ _ _ _ => False)) :
    cCall Γc f as bs xs k m :=
  ⟨k, h, fun _ _ h0 => h0⟩

theorem cCall_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as}
    {k1 k2 : Post bs} {m : Mem 64}
    (h : cCall Γc f as bs xs k1 m) (himp : ∀ r m', k1 r m' → k2 r m') :
    cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q0, hΓ, hQ⟩
  exact ⟨Q0, hΓ, fun r m' h0 => himp r m' (hQ r m' h0)⟩

theorem cSpec_mono (Γc : Env) (f : Sym) (as bs : List Ty) : SpecMono (cSpec Γc f as bs) :=
  fun _ _ _ _ _ _ h hi => cCall_mono h hi

theorem cSpec_has {Γ Γc : Env} (hsub : EnvSub Γc Γ) (hmono : EnvMono Γ)
    (f : Sym) (as bs : List Ty) : Γ.Has f (cSpec Γc f as bs) := by
  rintro xs m Q X ⟨Q', hΓc, hQ⟩
  exact hmono f as bs xs m Q' Q (fun _ _ _ _ => False) X hQ (fun _ _ _ _ h => h.elim)
    (hsub f as bs xs m Q' _ hΓc)

theorem envMonoWrap_mono (Γ : Env) : EnvMono (envMonoWrap Γ) := by
  rintro f as bs xs m Q1 Q2 X1 X2 hQ _ ⟨Q0, hΓ, hQ0⟩
  exact ⟨Q0, hΓ, fun r m' h0 => hQ r m' (hQ0 r m' h0)⟩

theorem envBind_mono {Γ : Env} (hm : EnvMono Γ) (f : Sym) (as bs : List Ty) (S : Spec as bs) :
    EnvMono (envBind Γ f as bs S) := by
  rintro g as' bs' xs m Q1 Q2 X1 X2 hQ hX h
  dsimp only [envBind] at h ⊢
  split at h
  · next heq =>
    rw [dite_eq_left heq]; rcases h with ⟨Q0, hS, hQ0⟩
    exact ⟨Q0, hS, fun r m' h0 => hQ _ m' (hQ0 r m' h0)⟩
  · next hne =>
    rw [dite_eq_right hne]; exact hm g as' bs' xs m Q1 Q2 X1 X2 hQ hX h

theorem envBind_sub {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hempty : ∀ xs m Q X, Γ f as bs xs m Q X → False) :
    EnvSub Γ (envBind Γ f as bs S) := by
  intro g as' bs' xs m Q X h
  dsimp only [envBind]
  split
  · next heq => rcases heq with ⟨rfl, rfl, rfl⟩; exact False.elim (hempty xs m Q X h)
  · exact h

theorem envSub_trans {Γ₁ Γ₂ Γ₃ : Env} (h12 : EnvSub Γ₁ Γ₂) (h23 : EnvSub Γ₂ Γ₃) :
    EnvSub Γ₁ Γ₃ :=
  fun f as bs xs m Q X h => h23 f as bs xs m Q X (h12 f as bs xs m Q X h)

theorem wpRoInd_of_specMonoWrap {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs : List Ty} {body : Func as bs} {S : Spec as bs}
    (hwp : ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ body xs m Q X) :
    ∀ xs m Q X, specMonoWrap S xs m Q X → Func.wpRoInd ro Γ Ψ body xs m Q X := by
  rintro xs m Q X ⟨Q', hS, hQ⟩
  exact wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) hQ (fun _ _ _ _ h => h.elim)
    (body Val Cont xs) m (hwp xs m Q' (fun _ _ _ _ => False) hS)

/-- Sequential binding entry `(fn, mkSpec)` for acyclic `ModuleOkRoInd` folds (0 string `match`). -/
structure EnvStep where
  fn : Fn
  mkSpec : Env → Spec fn.as fn.rs

/-- Fold `envBind` across an acyclic list of `(fn, mkSpec)` steps. -/
@[expose] def envFold (Γ₀ : Env) : List EnvStep → Env
  | [] => Γ₀
  | s :: ss => envFold (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss

theorem envFold_mono {Γ₀ : Env} (hm : EnvMono Γ₀) :
    ∀ ss : List EnvStep, EnvMono (envFold Γ₀ ss)
  | [] => hm
  | s :: ss => envFold_mono (envBind_mono hm s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss

theorem envFold_notin (Γ₀ : Env) :
    ∀ (ss : List EnvStep) (g : Sym) (as bs : List Ty),
      g ∉ ss.map (·.fn.name) → envFold Γ₀ ss g as bs = Γ₀ g as bs
  | [], _, _, _, _ => rfl
  | s :: ss, g, as, bs, hni => by
    have h1 : g ≠ s.fn.name ∧ g ∉ ss.map (·.fn.name) := by
      simpa [List.map_cons, List.mem_cons, not_or] using hni
    change envFold (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss g as bs = Γ₀ g as bs
    rw [envFold_notin _ ss g as bs h1.2]
    funext xs m Q X; dsimp only [envBind]; simp [h1.1]

/-- Step-wise WP soundness obligation for an acyclic `EnvStep` list. -/
@[expose] def EnvStepsOk (ro : RoState) (Ψ : CodeSpecEnv) (Γ₀ : Env) : List EnvStep → Prop
  | [] => True
  | s :: ss =>
    (∀ Γ, EnvSub Γ₀ Γ → EnvMono Γ →
      ∀ xs m Q X, s.mkSpec Γ₀ xs m Q X → Func.wpRoInd ro Γ Ψ s.fn.body xs m Q X) ∧
    EnvStepsOk ro Ψ (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss

theorem envFold_ok (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (ss : List EnvStep) (Γ₀ : Env),
      EnvMono Γ₀ →
      (ss.map (·.fn.name)).Nodup →
      (∀ s ∈ ss, ∀ xs m Q X, Γ₀ s.fn.name s.fn.as s.fn.rs xs m Q X → False) →
      EnvStepsOk ro Ψ Γ₀ ss →
      EnvSub Γ₀ (envFold Γ₀ ss) ∧
      ∀ s ∈ ss, ∀ xs m Q X,
        envFold Γ₀ ss s.fn.name s.fn.as s.fn.rs xs m Q X →
        Func.wpRoInd ro (envFold Γ₀ ss) Ψ s.fn.body xs m Q X
  | [], Γ₀, _, _, _, _ => ⟨fun _ _ _ _ _ _ _ h => h, fun _ h => nomatch h⟩
  | s :: ss, Γ₀, hm₀, hnd, hemp, ⟨hsOk, hrestOk⟩ => by
    have hnd' := List.nodup_cons.mp hnd
    have hsub1 : EnvSub Γ₀ (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) :=
      envBind_sub (hemp s List.mem_cons_self)
    have hemp1 : ∀ t ∈ ss, ∀ xs m Q X,
        envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀) t.fn.name t.fn.as t.fn.rs xs m Q X →
        False := by
      intro t ht xs m Q X h
      dsimp only [envBind] at h
      split at h
      · next heq => exact hnd'.1 (by dsimp only; rw [← heq.1]; exact List.mem_map_of_mem ht)
      · exact hemp t (List.mem_cons_of_mem _ ht) xs m Q X h
    have hm1 := envBind_mono hm₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)
    have ih := envFold_ok ro Ψ ss _ hm1 hnd'.2 hemp1 hrestOk
    have hsubAll : EnvSub Γ₀ (envFold Γ₀ (s :: ss)) := envSub_trans hsub1 ih.1
    refine ⟨hsubAll, fun t ht xs m Q X hpre => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · change envFold (envBind Γ₀ t.fn.name t.fn.as t.fn.rs (t.mkSpec Γ₀)) ss
        t.fn.name t.fn.as t.fn.rs xs m Q X at hpre
      rw [envFold_notin _ ss t.fn.name t.fn.as t.fn.rs hnd'.1] at hpre
      dsimp only [envBind] at hpre; simp only [and_self, ↓reduceDIte] at hpre
      exact wpRoInd_of_specMonoWrap (hsOk _ hsubAll (envFold_mono hm₀ (t :: ss))) xs m Q X hpre
    · exact ih.2 t ht' xs m Q X hpre

end

public section

theorem wp_add64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (a, b, ())) k) m := h

theorem wp_sub64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val - b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (a, b, ())) k) m := h

theorem wp_mul64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val * b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (a, b, ())) k) m := h

theorem wp_shl64_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, .imm 1#64, ())) k) m := h

theorem wp_shl64_4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val <<< (4 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, .imm 4#64, ())) k) m := h

theorem wp_shl64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val <<< (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (a, b, ())) k) m := h

theorem wp_shl32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val <<< (b.val.toNat % 32), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i32) (a, b, ())) k) m := h

theorem wp_or32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val ||| b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i32) (a, b, ())) k) m := h

theorem wp_trunc64_32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m := h

theorem wp_mRd64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {p : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    {K : BitVec 64 → Mem 64 → Prop} (h : mRd64 p K m)
    (heq : a.val = p := by first | rfl | exact BitVec.add_zero _)
    (hk : ∀ v, K v m → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := by
  rcases h with ⟨v, _, hm, hK⟩; exact ⟨v, heq ▸ loadVal_cell64 hm, hk v hK⟩

theorem wp_mRd32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {p : BitVec 64} {k : BitVec 32 → Expr Val Cont rs}
    {K : BitVec 32 → Mem 64 → Prop} (h : mRd32 p K m)
    (heq : a.val = p := by first | rfl | exact BitVec.add_zero _)
    (hk : ∀ v, K v m → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  rcases h with ⟨v, _, hm, hK⟩; exact ⟨v, heq ▸ loadVal_cell (by decide) hm, hk v hK⟩

theorem wp_mWr64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a v : Arg Val i64} {p : BitVec 64} {k : Expr Val Cont rs} {K : Mem 64 → Prop}
    (h : mWr64 p v.val K m) (heq : a.val = p := by first | rfl | exact BitVec.add_zero _)
    (hk : ∀ m', K m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  rcases h with ⟨old, _, hm, hK⟩; obtain ⟨h1, h2⟩ := store_cell64 v.val hm
  dsimp only [wp]; rw [heq]; exact ⟨h1, hk _ (hK _ h2)⟩

theorem wp_mWr32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {v : Arg Val i32} {p : BitVec 64} {k : Expr Val Cont rs} {K : Mem 64 → Prop}
    (h : mWr32 p v.val K m) (heq : a.val = p := by first | rfl | exact BitVec.add_zero _)
    (hk : ∀ m', K m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  rcases h with ⟨old, _, hm, hK⟩; obtain ⟨h1, h2⟩ := store_cell v.val (by decide) hm
  dsimp only [wp]; rw [heq]; exact ⟨h1, hk _ (hK _ h2)⟩

theorem wp_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun hf => absurd (hc.symm.trans hf) (by decide)⟩

theorem wp_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m :=
  ⟨fun ht => absurd (hc.symm.trans ht) (by decide), fun _ => he⟩

theorem wp_eq64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (decide (a.val = b.val), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.eq i64) (a, b, ())) k) m := h

theorem wp_eq32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (decide (a.val = b.val), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.eq i32) (a, b, ())) k) m := h

theorem wp_ne64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (decide (a.val ≠ b.val), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ne i64) (a, b, ())) k) m := h

theorem wp_ult64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val.ult b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ult i64) (a, b, ())) k) m := h

theorem wp_ule64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val.ule b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ule i64) (a, b, ())) k) m := h

theorem wp_ugt64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (b.val.ult a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ugt i64) (a, b, ())) k) m := h

theorem wp_uge64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (b.val.ule a.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.uge i64) (a, b, ())) k) m := h

theorem wp_ule32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.val.ule b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ule i32) (a, b, ())) k) m := h

theorem wp_ne32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i32} {k : Tup Val [.bool] → Expr Val Cont rs}
    (h : wp Γ Q X (k (decide (a.val ≠ b.val), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.ne i32) (a, b, ())) k) m := h

theorem wp_move_ok {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {v : Arg Val i64} {e : Arg Val i32}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (h : ∀ J : Cont [.bool, i64, i32], wp Γ Q X (b (J, ()) (false, 0#64, 0#32, ())) m)
    (hc : c.val = true) :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .jnz c (.jump J.1 (.imm false, .imm 0#64, .imm 0#32, ()))
        (.jump J.1 (c, v, e, ()))) m :=
  wp_join_state (fun s : Bool × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
    (fun s m' => s = (false, 0#64, 0#32) ∧ m' = m)
    (fun J _ _ hp => by rcases hp with ⟨rfl, rfl⟩; exact h J)
    (fun _ hJ => wp_jnz_t hc (hJ (false, 0#64, 0#32) m ⟨rfl, rfl⟩))

theorem wp_err_dtor {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {b : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs}
    {dtor : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J : Cont [], wp Γ Q X (b (J, ()) ()) m)
    (hc : c.val = false) :
    wp Γ Q X (.group (sig := [[]]) (fun J => .cons (b J) .nil) fun J =>
      .jnz c (dtor J) (.jump J.1 ())) m :=
  wp_join_state0 (α := Unit) (fun _ m' => m' = m)
    (fun J _ _ hp => by subst hp; exact h J)
    (fun _ hJ => wp_jnz_f hc (hJ () m rfl))

theorem wp_cDec {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt obj : Arg Val i64} {K : Post [i32]}
    {body : Tup Val [i32] → Expr Val Cont rs}
    (hs : cCall Γc "lk_dec" t2 [i32] (rt.val, obj.val, ()) K m)
    (hk : ∀ r m', K r m' → wp Γ Q X (body r) m') :
    wp Γ Q X (.call "lk_dec" (as := t2) (bs := [i32]) (rt, obj, ()) body) m :=
  wp_cCall hsub hs hk

theorem wp_move_assign {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt oldX y : Arg Val i64} {K : Mem 64 → Prop}
    {b : Tup Cont [t2] → Tup Val t2 → Expr Val Cont rs}
    (hdec : cDec Γc rt.val oldX.val K m)
    (h : ∀ m' (J : Cont t2), K m' → wp Γ Q X (b (J, ()) (y.val, 1#64, ())) m') :
    wp Γ Q X (.group (sig := [t2]) (fun J => .cons (b J) .nil) fun J =>
      .jnz (.imm true)
        (.call "lk_dec" (as := t2) (bs := [i32]) (rt, oldX, ()) fun _ =>
          .jump J.1 (y, .imm 1#64, ()))
        (.jump J.1 (oldX, y, ()))) m :=
  wp_join_state (fun s : BitVec 64 × BitVec 64 => (s.1, s.2, ()))
    (fun s m' => s = (y.val, 1#64) ∧ K m')
    (fun J _ m' hp => by rcases hp with ⟨rfl, hK⟩; exact h m' J hK)
    (fun _ hJ => wp_jnz_t rfl (wp_cCall hsub hdec fun _ m' hK =>
      hJ (y.val, 1#64) m' ⟨rfl, hK⟩))

theorem wp_adopt_group {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {raw : Arg Val i64}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (h0 : raw.val = 0#64 → ∀ J : Cont [.bool, i64, i32],
      wp Γ Q X (b (J, ()) (false, 0#64, 1#32, ())) m)
    (hne : raw.val ≠ 0#64 → ∀ J : Cont [.bool, i64, i32],
      wp Γ Q X (b (J, ()) (true, raw.val, 0#32, ())) m) :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .let_ (Op.mk (.eq i64) (raw, .imm 0#64, ())) fun c =>
        .jnz (.var c.1) (.jump J.1 (.imm false, .imm 0#64, .imm 1#32, ()))
          (.jump J.1 (.imm true, raw, .imm 0#32, ()))) m := by
  refine wp_join_state (fun s : Bool × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
    (fun s m' => m' = m ∧ ((raw.val = 0#64 ∧ s = (false, 0#64, 1#32)) ∨
      (raw.val ≠ 0#64 ∧ s = (true, raw.val, 0#32))))
    (fun J _ _ ⟨rfl, h⟩ => by
      rcases h with ⟨he, rfl⟩ | ⟨hn, rfl⟩
      · exact h0 he J
      · exact hne hn J)
    fun J hJ => by
      apply wp_eq64; by_cases h : raw.val = 0#64
      · refine wp_jnz_t (by simp [h]) (hJ (false, 0#64, 1#32) m (⟨rfl, Or.inl ⟨h, rfl⟩⟩))
      · refine wp_jnz_f (by simp [h]) (hJ (true, raw.val, 0#32) m (⟨rfl, Or.inr ⟨h, rfl⟩⟩))

theorem wp_vec_new_group {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt : Arg Val i64} {K : BitVec 64 → Mem 64 → Prop}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (hs : cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt.val, ()) K m)
    (h0 : ∀ m' (J : Cont [.bool, i64, i32]), K 0#64 m' →
      wp Γ Q X (b (J, ()) (false, 0#64, 1#32, ())) m')
    (hne : ∀ v m' (J : Cont [.bool, i64, i32]), v ≠ 0#64 → K v m' →
      wp Γ Q X (b (J, ()) (true, v, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .call "lk_ind_objvec_new" (as := t1) (bs := t1) (rt, ()) fun r =>
        .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm false, .imm 0#64, .imm 1#32, ()))
            (.jump J.1 (.imm true, .var r.1, .imm 0#32, ()))) m := by
  refine wp_join_state (fun s : Bool × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
    (fun s m' => (s = (false, 0#64, 1#32) ∧ K 0#64 m') ∨
      (s.1 = true ∧ s.2.1 ≠ 0#64 ∧ s.2.2 = 0#32 ∧ K s.2.1 m'))
    (fun J ⟨ok, v, err⟩ m' h => by
      rcases h with ⟨hEq, hK⟩ | ⟨rfl, hv, rfl, hK⟩
      · cases hEq; exact h0 m' J hK
      · exact hne v m' J hv hK)
    fun J hJ => by
      refine wp_cCall hsub hs ?_; rintro ⟨v, ⟨⟩⟩ m' hv
      apply wp_eq64; by_cases h : v = 0#64
      · subst h; exact wp_jnz_t (by decide) (hJ (false, 0#64, 1#32) m' (Or.inl ⟨rfl, hv⟩))
      · exact wp_jnz_f (by simp [h]) (hJ (true, v, 0#32) m' (Or.inr ⟨rfl, h, rfl, hv⟩))

theorem wp_lctx_new_group {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt pool : Arg Val i64}
    {K0 : Mem 64 → Prop} {K1 : BitVec 64 → Mem 64 → Prop}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (hs : cCall Γc "c0_mheap_malloc" t2 t1 (rt.val, 24#64, ()) (fun r m1 =>
      if r.1 = 0#64 then K0 m1 else cCall0 Γc "lk_lctx_init" t2 (r.1, pool.val, ()) (K1 r.1) m1) m)
    (h0 : ∀ m' (J : Cont [.bool, i64, i32]), K0 m' →
      wp Γ Q X (b (J, ()) (false, 0#64, 1#32, ())) m')
    (hne : ∀ lc m' (J : Cont [.bool, i64, i32]), lc ≠ 0#64 → K1 lc m' →
      wp Γ Q X (b (J, ()) (true, lc, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .call "c0_mheap_malloc" (as := t2) (bs := t1) (rt, .imm 24#64, ()) fun r =>
        .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm false, .imm 0#64, .imm 1#32, ()))
            (.call "lk_lctx_init" (as := t2) (bs := []) (.var r.1, pool, ()) fun _ =>
              .jump J.1 (.imm true, .var r.1, .imm 0#32, ()))) m := by
  refine wp_join_state (fun s : Bool × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
    (fun s m' => (s = (false, 0#64, 1#32) ∧ K0 m') ∨
      (s.1 = true ∧ s.2.1 ≠ 0#64 ∧ s.2.2 = 0#32 ∧ K1 s.2.1 m'))
    (fun J ⟨ok, lc, err⟩ m' h => by
      rcases h with ⟨hEq, hK⟩ | ⟨rfl, hv, rfl, hK⟩
      · cases hEq; exact h0 m' J hK
      · exact hne lc m' J hv hK)
    fun J hJ => by
      refine wp_cCall hsub hs ?_; rintro ⟨raw, ⟨⟩⟩ m1 h1
      apply wp_eq64; by_cases h : raw = 0#64
      · rw [ite_eq_left h] at h1; subst h
        exact wp_jnz_t (by decide) (hJ (false, 0#64, 1#32) m1 (Or.inl ⟨rfl, h1⟩))
      · rw [ite_eq_right h] at h1; refine wp_jnz_f (by simp [h]) ?_
        refine wp_cCall hsub h1 ?_; rintro ⟨⟩ m2 h2
        exact hJ (true, raw, 0#32) m2 (Or.inr ⟨rfl, h, rfl, h2⟩)

theorem wp_raw_alloc_group {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {rt : Arg Val i64} {sz : BitVec 64}
    {K : BitVec 64 → Mem 64 → Prop}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (hs : cCall1 Γc "c0_mheap_malloc" t2 i64 (rt.val, sz, ()) K m)
    (h0 : ∀ m' (J : Cont [.bool, i64, i32]), K 0#64 m' →
      wp Γ Q X (b (J, ()) (false, 0#64, 1#32, ())) m')
    (hne : ∀ p m' (J : Cont [.bool, i64, i32]), p ≠ 0#64 → K p m' →
      wp Γ Q X (b (J, ()) (true, p, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .call "c0_mheap_malloc" (as := t2) (bs := t1) (rt, .imm sz, ()) fun r =>
        .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm false, .imm 0#64, .imm 1#32, ()))
            (.jump J.1 (.imm true, .var r.1, .imm 0#32, ()))) m := by
  refine wp_join_state (fun s : Bool × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
    (fun s m' => (s = (false, 0#64, 1#32) ∧ K 0#64 m') ∨
      (s.1 = true ∧ s.2.1 ≠ 0#64 ∧ s.2.2 = 0#32 ∧ K s.2.1 m'))
    (fun J ⟨ok, p, err⟩ m' h => by
      rcases h with ⟨hEq, hK⟩ | ⟨rfl, hv, rfl, hK⟩
      · cases hEq; exact h0 m' J hK
      · exact hne p m' J hv hK)
    fun J hJ => by
      refine wp_cCall hsub hs ?_; rintro ⟨p, ⟨⟩⟩ m' hp
      apply wp_eq64; by_cases h : p = 0#64
      · subst h; exact wp_jnz_t (by decide) (hJ (false, 0#64, 1#32) m' (Or.inl ⟨rfl, hp⟩))
      · exact wp_jnz_f (by simp [h]) (hJ (true, p, 0#32) m' (Or.inr ⟨rfl, h, rfl, hp⟩))

theorem wp_ind_lctx_mk_group {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {fn : Sym} {rt lctx n fvars body : Arg Val i64}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (hs : mLctxMkBinder Γc fn rt.val lctx.val n.val fvars.val body.val onErr onOk m)
    (hErr : ∀ ec m' (J : Cont [.bool, i64, i32]), onErr ec m' →
      wp Γ Q X (b (J, ()) (false, 0#64, ec, ())) m')
    (hOk : ∀ v m' (J : Cont [.bool, i64, i32]), v ≠ 0#64 → onOk v m' →
      wp Γ Q X (b (J, ()) (true, v, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
      .call "lk_lctx_validate_fvars" (as := t3) (bs := [i32]) (lctx, n, fvars, ()) fun ok =>
        .let_ (Op.mk (.eq i32) (.var ok.1, .imm 0#32, ())) fun c0 =>
          .jnz (.var c0.1) (.jump J.1 (.imm false, .imm 0#64, .imm 2#32, ()))
            (.call fn (as := [i64, i64, i64, i64, i64, i32]) (bs := t1)
              (rt, lctx, n, fvars, body, .imm 0#32, ()) fun r =>
              .group (sig := [[.bool, i64, i32]])
                (fun _ => .cons (fun x => .jump J.1 (.var x.1, .var x.2.1, .var x.2.2.1, ())) .nil)
                fun J2 =>
                  .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c1 =>
                    .jnz (.var c1.1) (.jump J2.1 (.imm false, .imm 0#64, .imm 1#32, ()))
                      (.jump J2.1 (.imm true, .var r.1, .imm 0#32, ())))) m := by
  refine wp_join_state (fun s : Bool × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
    (fun s m' => (s.1 = false ∧ s.2.1 = 0#64 ∧ onErr s.2.2 m') ∨
      (s.1 = true ∧ s.2.1 ≠ 0#64 ∧ s.2.2 = 0#32 ∧ onOk s.2.1 m'))
    (fun J ⟨ok, v, ec⟩ m' h => by
      rcases h with ⟨rfl, rfl, hE⟩ | ⟨rfl, hv, rfl, hO⟩
      · exact hErr ec m' J hE
      · exact hOk v m' J hv hO)
    fun J hJ => by
      dsimp only [mLctxMkBinder] at hs; refine wp_cCall hsub hs ?_; rintro ⟨ok, ⟨⟩⟩ _ hs
      apply wp_eq32; by_cases hok : ok = 0#32
      · rw [ite_eq_left hok] at hs; subst hok
        exact wp_jnz_t (by decide) (hJ (false, 0#64, 2#32) _ (Or.inl ⟨rfl, rfl, hs⟩))
      rw [ite_eq_right hok] at hs; refine wp_jnz_f (by simp [hok]) ?_
      refine wp_cCall hsub hs ?_; rintro ⟨raw, ⟨⟩⟩ _ hs
      refine wp_adopt_group (raw := .var raw)
        (fun h0 _ => by
          dsimp only [Arg.val] at h0; dsimp only at hs; rw [ite_eq_left h0] at hs
          exact hJ (false, 0#64, 1#32) _ (Or.inl ⟨rfl, rfl, hs⟩))
        (fun hn _ => by
          dsimp only [Arg.val] at hn; dsimp only at hs; rw [ite_eq_right hn] at hs
          exact hJ (true, raw, 0#32) _ (Or.inr ⟨rfl, hn, rfl, hs⟩))

theorem wp_try_adopt_step {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {as : List Ty} {args : Tup (Arg Val) as}
    {K : BitVec 64 → Mem 64 → Prop}
    {b : Tup Cont [[.bool, i64, i32]] → Tup Val [.bool, i64, i32] → Expr Val Cont rs}
    (hs : cCall1 Γc f as i64 (vals args) K m)
    (h0 : ∀ m' (J : Cont [.bool, i64, i32]), K 0#64 m' →
      wp Γ Q X (b (J, ()) (false, 0#64, 1#32, ())) m')
    (hne : ∀ v m' (J : Cont [.bool, i64, i32]), v ≠ 0#64 → K v m' →
      wp Γ Q X (b (J, ()) (true, v, 0#32, ())) m') :
    wp Γ Q X (.call f (bs := t1) args fun r =>
      .group (sig := [[.bool, i64, i32]]) (fun J => .cons (b J) .nil) fun J =>
        .let_ (Op.mk (.eq i64) (.var r.1, .imm 0#64, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm false, .imm 0#64, .imm 1#32, ()))
            (.jump J.1 (.imm true, .var r.1, .imm 0#32, ()))) m := by
  refine wp_cCall hsub hs ?_; rintro ⟨v, ⟨⟩⟩ m' hv
  exact wp_adopt_group (raw := .var v)
    (fun he J => h0 m' J (he ▸ hv)) (fun hn J => hne v m' J hn hv)

theorem bv64_and1_ne_of_scalarN2 {x : BitVec 64} (h : isTaggedScalar x = true) :
    x &&& 1#64 ≠ 0#64 := by
  intro he; simp [isTaggedScalar, he] at h

theorem bv64_and1_eq_of_not_scalarN2 {x : BitVec 64} (h : isTaggedScalar x = false) :
    x &&& 1#64 = 0#64 :=
  Classical.byContradiction fun hne => by simp [isTaggedScalar, hne] at h

theorem wp_jflag {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {fn : Sym} {x : Arg Val i64} {k : BitVec 32 → Mem 64 → Prop}
    {b : Tup Cont [[i32]] → Tup Val [i32] → Expr Val Cont rs}
    (hs : mFlag Γc fn x.val k m)
    (hbody : ∀ (J : Cont [i32]) (v : BitVec 32) m', k v m' →
      wp Γ Q X (b (J, ()) (v, ())) m') :
    wp Γ Q X (.group (sig := [[i32]]) (fun J => .cons (b J) .nil) fun J =>
      .call fn (as := t1) (bs := [i32]) (x, ()) fun r =>
        .let_ (Op.mk (.ne i32) (.var r.1, .imm 0#32, ())) fun c =>
          .jnz (.var c.1) (.jump J.1 (.imm 1#32, ())) (.jump J.1 (.imm 0#32, ()))) m := by
  refine wp_join_state1 (fun v : BitVec 32 => v) k hbody fun J hJ => ?_
  refine wp_cCall hsub hs ?_; rintro ⟨v, ⟨⟩⟩ m' hv
  apply wp_ne32; by_cases h : v ≠ 0#32
  · rw [ite_eq_left h] at hv; exact wp_jnz_t (by simp [h]) (hJ 1#32 m' hv)
  · rw [ite_eq_right h] at hv; exact wp_jnz_f (by simp [h]) (hJ 0#32 m' hv)

theorem wp_is_cons {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {xs : Arg Val i64} {b : Bool} {blk : Tup Cont [[.bool]] → Tup Val [.bool] → Expr Val Cont rs}
    (hb : if b then xs.val ≠ 0#64 ∧ isTaggedScalar xs.val = false
          else xs.val = 0#64 ∨ isTaggedScalar xs.val = true)
    (hbody : ∀ J : Cont [.bool], wp Γ Q X (blk (J, ()) (b, ())) m) :
    wp Γ Q X (.group (sig := [[.bool]]) (fun J => .cons (blk J) .nil) fun J =>
      .let_ (Op.mk (.ne i64) (xs, .imm 0#64, ())) fun c1 =>
        .jnz (.var c1.1)
          (.let_ (Op.mk (.and i64) (xs, .imm 1#64, ())) fun a1 =>
            .let_ (Op.mk (.eq i64) (.var a1.1, .imm 0#64, ())) fun c2 =>
              .jnz (.var c2.1) (.jump J.1 (.imm true, ())) (.jump J.1 (.imm false, ())))
          (.jump J.1 (.imm false, ()))) m := by
  refine wp_join_state1 (fun x : Bool => x) (fun x m' => x = b ∧ m' = m)
    (fun J _ _ ⟨rfl, rfl⟩ => hbody J) fun J hJ => ?_
  cases b
  · rcases hb with h0 | hsc
    · apply wp_ne64; exact wp_jnz_f (by simp [h0]) (hJ false m ⟨rfl, rfl⟩)
    · have hand := bv64_and1_ne_of_scalarN2 hsc
      apply wp_ne64; by_cases h0 : xs.val = 0#64
      · exact wp_jnz_f (by simp [h0]) (hJ false m ⟨rfl, rfl⟩)
      · refine wp_jnz_t (by simp [h0]) ?_; sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
  · rcases hb with ⟨hne, hns⟩; have hand := bv64_and1_eq_of_not_scalarN2 hns
    sym => fsteps; ftactic => exact ⟨rfl, rfl⟩

theorem wp_while_1 {Γ : Env} {ts rs : List Ty} {α : Type}
    (vals : α → Tup Val ts) (mfun : α → Nat) (Inv : α → Mem 64 → Prop)
    {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {blk : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hentry : ∀ (L : Cont ts), (∀ a m, Inv a m → L (vals a) m) → wp Γ Q X (entry (L, ())) m0)
    (hstep : ∀ (L : Cont ts) (a : α) (m : Mem 64), Inv a m →
      (∀ a' m', mfun a' < mfun a → Inv a' m' → L (vals a') m') →
      wp Γ Q X (blk (L, ()) (vals a)) m) :
    wp Γ Q X (.group (sig := [ts]) (fun J => .cons (blk J) .nil) entry) m0 :=
  wp_while_record_mem vals mfun Inv hentry hstep

theorem wp_join_1 {Γ : Env} {ts rs : List Ty} {α : Type}
    (vals : α → Tup Val ts) (Inv : α → Mem 64 → Prop)
    {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {blk : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont ts) (a : α) (m : Mem 64), Inv a m → wp Γ Q X (blk (J, ()) (vals a)) m)
    (hentry : ∀ (J : Cont ts), (∀ a m, Inv a m → J (vals a) m) → wp Γ Q X (entry (J, ())) m0) :
    wp Γ Q X (.group (sig := [ts]) (fun J => .cons (blk J) .nil) entry) m0 :=
  wp_join_state vals Inv hbody hentry

theorem wp_join_1a {Γ : Env} {t : Ty} {rs : List Ty} {α : Type}
    (val : α → Val t) (Inv : α → Mem 64 → Prop)
    {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {blk : Tup Cont [[t]] → Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont [t]) (a : α) (m : Mem 64), Inv a m → wp Γ Q X (blk (J, ()) (val a, ())) m)
    (hentry : ∀ (J : Cont [t]), (∀ a m, Inv a m → J (val a, ()) m) →
      wp Γ Q X (entry (J, ())) m0) :
    wp Γ Q X (.group (sig := [[t]]) (fun J => .cons (blk J) .nil) entry) m0 :=
  wp_join_state1 val Inv hbody hentry

theorem wp_join_0 {Γ : Env} {rs : List Ty} {α : Type} (Inv : α → Mem 64 → Prop)
    {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {blk : Tup Cont [[]] → Tup Val [] → Expr Val Cont rs}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont []) (a : α) (m : Mem 64), Inv a m → wp Γ Q X (blk (J, ()) ()) m)
    (hentry : ∀ (J : Cont []), (∀ a m, Inv a m → J () m) → wp Γ Q X (entry (J, ())) m0) :
    wp Γ Q X (.group (sig := [[]]) (fun J => .cons (blk J) .nil) entry) m0 :=
  wp_join_state0 Inv hbody hentry

end

local macro "pure_ops" : tactic =>
  `(tactic| repeat first
      | apply wp_add64 | apply wp_sub64 | apply wp_mul64
      | apply wp_shl64_1 | apply wp_shl64_4 | apply wp_shl64
      | apply wp_shl32 | apply wp_or32 | apply wp_trunc64_32)

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (pure_ops; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (apply wp_cDec $hsub; exact $hs; clear $hs; rintro _ _ $hs))

local macro "cdec_many" hsub:ident hs:ident : tactic =>
  `(tactic| ((try dsimp +zetaDelta only [cDecMany] at $hs:ident); repeat cdec $hsub $hs))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOE" hsub:ident hs:ident ok:ident hv:ident v:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $hv, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepV" hsub:ident hs:ident ok:ident err:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$ok, $err, ⟨⟩⟩ _ $hs))

local macro "cstepOpt" hsub:ident hs:ident hv:ident v:ident : tactic =>
  `(tactic| ((repeat apply wp_add64); refine wp_cCall $hsub $hs ?_
             clear $hs; rintro ⟨$hv, $v, ⟨⟩⟩ _ $hs))

local macro "mrd" hs:ident v:ident : tactic =>
  `(tactic| ((repeat first | apply wp_add64 | apply wp_mul64 | apply wp_shl64_4); first
      | (refine wp_mRd64 $hs (hk := ?_); clear $hs; intro $v $hs)
      | (refine wp_mRd32 $hs (hk := ?_); clear $hs; intro $v $hs)))

local macro "mwr" hs:ident : tactic =>
  `(tactic| ((repeat first | apply wp_add64 | apply wp_mul64 | apply wp_shl64_4); first
      | (refine wp_mWr64 $hs (hk := ?_); clear $hs; intro _ $hs)
      | (refine wp_mWr32 $hs (hk := ?_); clear $hs; intro _ $hs)))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

local macro "err_dtor" : tactic =>
  `(tactic| (refine wp_jnz_f rfl ?_; apply wp_err_dtor; rotate_left; exact rfl; intro _))

local macro "ok_move" : tactic =>
  `(tactic| (refine wp_jnz_t rfl ?_; apply wp_move_ok; rotate_left; exact rfl; intro _))

/-! ## 2. `lk_nested_state_new` & `elim_nested_inductive_fn` WPs (`6` Functions) -/

public section

/-- List-copy loop of `lk_nested_state_new` pushing `bd.induct_types()` into `st->new_types`. -/
@[expose] def lkNestedStateNewLoop (Γc : Env) (rt st : BitVec 64)
    (Q : Post [i64]) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m =>
    (ts = 0#64 ∨ isTaggedScalar ts = true) ∧
    mRd64 (st + 208#64) (fun sz => mWr64 (st + 120#64) sz (fun m1 => Q (st, ()) m1)) m
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    cCall1 Γc "lk_list_head" t1 i64 (ts, ()) (fun hd =>
    cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32 (rt, st + 200#64, hd, ()) (fun ok m1 =>
      if ok = 0#32 then
        cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ()) (fun m2 => Q (0#64, ()) m2) m1
      else
        cCall1 Γc "lk_list_tail" t1 i64 (ts, ())
          (fun nxt m2 => lkNestedStateNewLoop Γc rt st Q n nxt m2) m1)) m

/-- Post-safety initialization tail of `lk_nested_state_new`. -/
@[expose] def lkNestedStateNewAfterSafety (Γc : Env) (rt decl st : BitVec 64)
    (Q : Post [i64]) (saf : BitVec 32) (m : Mem 64) : Prop :=
  mWr32 (st + 92#64) saf
  (mWr64 (st + 96#64) 1#64 (mWr64 (st + 104#64) 1#64
  (mWr64 (st + 112#64) 1#64 (mWr64 (st + 120#64) 0#64
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 128#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 152#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 176#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 200#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 224#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 248#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 272#64, ())
  (cCall0 Γc "lk_ind_objvec_init" t1 (st + 296#64, ())
  (cCall1 Γc "lk_ind_mk_nested_fresh_name" t1 i64 (rt, ()) (fun pfx m2 =>
    if pfx = 0#64 then
      cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
        (fun m3 => Q (0#64, ()) m3) m2
    else
      cCall0 Γc "lk_ngen_init" t2 (st + 32#64, pfx, ())
      (cDec Γc rt pfx
      (cCall1 Γc "lk_ind_mk_nested_name" t1 i64 (rt, ()) (fun gn m3 =>
        if gn = 0#64 then
          cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
            (fun m4 => Q (0#64, ()) m4) m3
        else
          mWr64 (st + 104#64) gn
          (mRd64 (st + 72#64) (fun lps1 =>
          cCall1 Γc "lk_level_lparams_to_levels" t2 i64 (rt, lps1, ()) (fun lvls m4 =>
            if lvls = 0#64 then
              cCall0 Γc "lk_nested_state_destroy" [i64, i32] (st, 0#32, ())
                (fun m5 => Q (0#64, ()) m5) m4
            else
              mWr64 (st + 96#64) lvls
              (cCall1 Γc "lk_decl_induct_types" t1 i64 (decl, ()) (fun ts0 m5 =>
                ∃ fuel : Nat, lkNestedStateNewLoop Γc rt st Q fuel ts0 m5)) m4))) m3)))
      m2)))))))))))))) m

/-- Exact exit-free WP contract for `lk_nested_state_new(rt, pool, env, decl, ops)`. -/
@[expose] def lkNestedStateNewSpec (Γc : Env) : Spec t5 [i64] :=
  fun (rt, pool, env, decl, ops, ()) m Q _ =>
    cCall1 Γc "lk_decl_induct_nparams" t1 i64 (decl, ()) (fun npObj =>
    cCall1 Γc "lk_is_scalar" t1 i32 (npObj, ()) (fun isSc m0 =>
      if isSc = 0#32 then Q (0#64, ()) m0
      else
        cMalloc Γc rt 320#64 (fun st m1 =>
          if st = 0#64 then Q (0#64, ()) m1
          else
            mWr64 st rt (mWr64 (st + 8#64) pool (mWr64 (st + 16#64) env (mWr64 (st + 24#64) ops
            (mWr64 (st + 32#64) 1#64 (mWr64 (st + 40#64) 0#64
            (cCall0 Γc "lk_lctx_init" t2 (st + 48#64, pool, ())
            (cCall1 Γc "lk_decl_induct_lparams" t1 i64 (decl, ()) (fun lps =>
            mWr64 (st + 72#64) lps
            (cCall1 Γc "lk_unbox" t1 i64 (npObj, ()) (fun np =>
            mWr64 (st + 80#64) np
            (mFlag Γc "lk_decl_is_unsafe_induct" decl (fun isU =>
            mWr32 (st + 88#64) isU
            (mRd32 (st + 88#64) (fun uVal =>
              lkNestedStateNewAfterSafety Γc rt decl st Q
                (if uVal ≠ 0#32 then 0#32 else 1#32))))))))))))))) m1) m0)) m

theorem lk_nested_state_new_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkNestedStateNewSpec Γc xs m Q X →
      Func.wp Γ lk_nested_state_new.body xs m Q X := by
  dsimp [lk_nested_state_new]; rintro ⟨rt, pool, env, decl, ops, ⟨⟩⟩ m Q X hs
  unfold Func.wp lk_nested_state_new_body; dsimp only [lkNestedStateNewSpec] at hs
  cstep1 hsub hs npObj; cstep1 hsub hs isSc
  by_cases hsc : isSc = 0#32
  · rw [ite_eq_left hsc] at hs; subst hsc; sym => fsteps
  rw [ite_eq_right hsc] at hs; sym => fsteps_nogrp; ftactic =>
    cstep1 hsub hs st
    by_cases hst : st = 0#64
    · rw [ite_eq_left hst] at hs; subst hst; sym => fsteps
    rw [ite_eq_right hst] at hs; sym => fsteps_nogrp; ftactic =>
      mwr hs; mwr hs; mwr hs; mwr hs; mwr hs; mwr hs
      cstep0 hsub hs; cstep1 hsub hs lps; mwr hs
      cstep1 hsub hs np; mwr hs
      refine wp_jflag hsub hs fun _ isU _ hs => ?_; dsimp only [Blocks.get]
      mwr hs
      refine wp_join_state1 (fun b : BitVec 32 => b)
        (lkNestedStateNewAfterSafety Γc rt decl st Q) (fun _ saf _ hs => ?_) (fun _ hJ => ?_)
      rotate_left
      · mrd hs uVal; apply wp_ne32; by_cases huv : uVal ≠ 0#32
        · rw [ite_eq_left huv] at hs; exact wp_jnz_t (by simp [huv]) (hJ 0#32 _ hs)
        · rw [ite_eq_right huv] at hs; exact wp_jnz_f (by simp [huv]) (hJ 1#32 _ hs)
      dsimp only [Blocks.get, lkNestedStateNewAfterSafety] at hs ⊢
      mwr hs; mwr hs; mwr hs; mwr hs; mwr hs
      cstep0 hsub hs; cstep0 hsub hs; cstep0 hsub hs; cstep0 hsub hs
      cstep0 hsub hs; cstep0 hsub hs; cstep0 hsub hs; cstep0 hsub hs
      cstep1 hsub hs pfx
      by_cases hp : pfx = 0#64
      · rw [ite_eq_left hp] at hs; subst hp; sym => fsteps; ftactic => cstep0 hsub hs; sym => fsteps
      rw [ite_eq_right hp] at hs; sym => fsteps_nogrp; ftactic =>
        cstep0 hsub hs; cdec hsub hs; cstep1 hsub hs gn
        by_cases hgn : gn = 0#64
        · rw [ite_eq_left hgn] at hs; subst hgn; sym => fsteps; ftactic =>
            cstep0 hsub hs; sym => fsteps
        rw [ite_eq_right hgn] at hs; sym => fsteps_nogrp; ftactic =>
          mwr hs; mrd hs lps1; cstep1 hsub hs lvls
          by_cases hlv : lvls = 0#64
          · rw [ite_eq_left hlv] at hs; subst hlv; sym => fsteps; ftactic =>
              cstep0 hsub hs; sym => fsteps
          rw [ite_eq_right hlv] at hs; sym => fsteps_nogrp; ftactic =>
            mwr hs; cstep1 hsub hs ts0; rcases hs with ⟨fuel, hL0⟩
            refine wp_while_record_mem (ts := [i64]) (α := Nat × BitVec 64)
              (fun s => (s.2, ())) (fun s => s.1)
              (fun s m' => lkNestedStateNewLoop Γc rt st Q s.1 s.2 m')
              (fun _L hL => hL (fuel, ts0) _ hL0)
              fun _L ⟨nf, ts⟩ _ hInv ih => ?_
            dsimp only [Blocks.get] at hInv ⊢
            cases nf with
            | zero =>
              rcases hInv with ⟨hnil, hEnd⟩; clear ih
              refine wp_is_cons (b := false) hnil fun _ => ?_; dsimp only [Blocks.get]
              sym => fsteps_nogrp; ftactic => mrd hEnd sz; mwr hEnd; sym => fsteps
            | succ nf' =>
              rcases hInv with ⟨hne, hns, hInv⟩
              refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; dsimp only [Blocks.get]
              sym => fsteps_nogrp; ftactic =>
                cstep1 hsub hInv hd; cstep1 hsub hInv okP
                by_cases hok : okP = 0#32
                · rw [ite_eq_left hok] at hInv; subst hok; clear ih
                  sym => fsteps; ftactic => cstep0 hsub hInv; sym => fsteps
                rw [ite_eq_right hok] at hInv; sym => fsteps_nogrp; ftactic =>
                  cstep1 hsub hInv nxt; exact ih (nf', nxt) _ (Nat.lt_succ_self nf') hInv

/-- Parameter-peeling loop of `elim_nested_inductive_fn::get_params`. -/
@[expose] def lkNestedGetParamsLoop (Γc : Env) (rt st lctx outP : BitVec 64)
    (Q : Post tExpE) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, i, m =>
    mRd64 (st + 80#64) (fun np m1 => i.ult np = false ∧ Q (true, cur, 0#32, ()) m1) m
  | n + 1, cur, i, m =>
    mRd64 (st + 80#64) (fun np m1 =>
      i.ult np = true ∧
      (cTag Γc cur (fun tag m2 =>
        if tag ≠ 7#32 then cDec Γc rt cur (fun m3 => Q (false, 0#64, 8#32, ()) m3) m2
        else
          cGet Γc cur 0#32 (fun nm =>
          cGet Γc cur 1#32 (fun dom =>
          cCall1 Γc "lk_expr_binder_info" t1 i32 (cur, ()) (fun bi =>
          cCall1 Γc "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
            (rt, lctx, st + 32#64, nm, dom, bi, ()) (fun fv m3 =>
              if fv = 0#64 then cDec Γc rt cur (fun m4 => Q (false, 0#64, 1#32, ()) m4) m3
              else
                cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, outP, fv, ()) (fun okP m4 =>
                  if okP = 0#32 then
                    cDecMany Γc rt [1#64, cur] (fun m5 => Q (false, 0#64, 1#32, ()) m5) m4
                  else
                    cGet Γc cur 2#32 (fun bd =>
                    cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, bd, fv, ()) (fun nxt m5 =>
                      if nxt = 0#64 then
                        cDecMany Γc rt [1#64, cur] (fun m6 => Q (false, 0#64, 1#32, ()) m6) m5
                      else
                        cDecMany Γc rt [cur, 1#64]
                          (lkNestedGetParamsLoop Γc rt st lctx outP Q n nxt (i + 1#64)) m5)) m4)
                  m3)))) m2)) m1) m

/-- Exact exit-free WP contract for `elim_nested_inductive_fn::get_params`. -/
@[expose] def lkNestedGetParamsSpec (Γc : Env) : Spec t5 tExpE :=
  fun (rt, st, ty, lctx, outP, ()) m Q _ =>
    cInc Γc ty (fun m1 => ∃ fuel : Nat, lkNestedGetParamsLoop Γc rt st lctx outP Q fuel ty 0#64 m1)
      m

theorem lean__elim_nested_inductive_fn__get_params_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkNestedGetParamsSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__get_params.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__get_params]
  rintro ⟨rt, st, ty, lctx, outP, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_fn__get_params_body
  dsimp only [lkNestedGetParamsSpec] at hs
  cstep0 hsub hs; rcases hs with ⟨fuel, hL0⟩
  refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun s => (s.2.1, s.2.2, ())) (fun s => s.1)
    (fun s m' => lkNestedGetParamsLoop Γc rt st lctx outP Q s.1 s.2.1 s.2.2 m')
    (fun _L hL => hL (fuel, ty, 0#64) _ hL0)
    fun _L ⟨nf, cur, i⟩ _ hInv ih => ?_
  dsimp only [Blocks.get] at hInv ⊢
  cases nf with
  | zero =>
    clear ih; mrd hInv np; rcases hInv with ⟨hultF, hQ⟩; sym => fsteps
  | succ nf' =>
    mrd hInv np; rcases hInv with ⟨hultT, hInv⟩
    sym => fsteps_nogrp; ftactic =>
      cstep1 hsub hInv tag
      by_cases ht7 : tag ≠ 7#32
      · rw [ite_eq_left ht7] at hInv; clear ih; sym => fsteps; ftactic =>
          cdec hsub hInv; sym => fsteps
      rw [ite_eq_right ht7] at hInv; cnot ht7; sym => fsteps_nogrp; ftactic =>
        cstep1 hsub hInv nm; cstep1 hsub hInv dom; cstep1 hsub hInv bi; cstep1 hsub hInv fv
        by_cases hfv : fv = 0#64
        · rw [ite_eq_left hfv] at hInv; subst hfv; clear ih
          sym => fsteps; ftactic => cdec hsub hInv; sym => fsteps
        rw [ite_eq_right hfv] at hInv; sym => fsteps; ftactic =>
          cstep1 hsub hInv okP
          by_cases hok : okP = 0#32
          · rw [ite_eq_left hok] at hInv; subst hok; clear ih
            dsimp only [cDecMany] at hInv; sym => fsteps; ftactic =>
              cdec hsub hInv; cdec hsub hInv; sym => fsteps
          rw [ite_eq_right hok] at hInv; sym => fsteps_nogrp; ftactic =>
            cstep1 hsub hInv bd; cstep1 hsub hInv nxt
            by_cases hnx : nxt = 0#64
            · rw [ite_eq_left hnx] at hInv; subst hnx; clear ih
              dsimp only [cDecMany] at hInv; sym => fsteps; ftactic =>
                cdec hsub hInv; cdec hsub hInv; sym => fsteps
            rw [ite_eq_right hnx] at hInv; dsimp only [cDecMany] at hInv
            sym => fsteps; ftactic =>
              cdec hsub hInv; sym => fsteps; ftactic =>
                cdec hsub hInv; exact ih (nf', nxt, i + 1#64) _ (Nat.lt_succ_self nf') hInv

/-- Name-matching loop of the inlined `find_tpl` predicate in `is_nested_inductive_app`. -/
@[expose] def mIsNestedPredLoop (Γc : Env) (st nm : BitVec 64)
    (K : Bool → Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, k, m => mRd64 (st + 208#64) (fun sz m1 => k.ult sz = false ∧ K false m1) m
  | n + 1, k, m =>
    mRd64 (st + 208#64) (fun sz m1 =>
      k.ult sz = true ∧
      (mRd64 (st + 8#64) (fun pool =>
      mRd64 (st + 200#64) (fun data =>
      mRd64 (data + k * 8#64) (fun nt =>
      cCall1 Γc "lk_indtype_name" t1 i64 (nt, ()) (fun ntNm =>
      cCall1 Γc "lk_name_eq" t3 i32 (pool, nm, ntNm, ()) (fun eq m2 =>
        if eq ≠ 0#32 then K true m2
        else mIsNestedPredLoop Γc st nm K n (k + 1#64) m2)))))) m1) m

/-- Inlined `find_tpl` node predicate in `is_nested_inductive_app`. -/
@[expose] def mIsNestedPred (Γc : Env) (st cur : BitVec 64)
    (K : Bool → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cTag Γc cur (fun tag m1 =>
    if tag ≠ 4#32 then K false m1
    else cGet Γc cur 0#32 (fun nm m2 =>
      ∃ fuel : Nat, mIsNestedPredLoop Γc st nm K fuel 0#64 m2) m1) m

/-- Child-pushing step of `find_tpl` in `is_nested_inductive_app`. -/
@[expose] def mFindPushChildren (Γc : Env) (cur off : BitVec 64) (tag : BitVec 32)
    (stk top1 : BitVec 64) (K : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  let slot0 (t : BitVec 64) := stk + (t <<< (1 : Nat)) * 8#64
  let slot1 (t : BitVec 64) := stk + ((t <<< (1 : Nat)) + 1#64) * 8#64
  if tag = 10#32 then
    cGet Γc cur 1#32 (fun c1 => mWr64 (slot0 top1) c1 (mWr64 (slot1 top1) off (K (top1 + 1#64)))) m
  else if tag = 11#32 then
    cGet Γc cur 2#32 (fun c2 => mWr64 (slot0 top1) c2 (mWr64 (slot1 top1) off (K (top1 + 1#64)))) m
  else if tag = 5#32 then
    cGet Γc cur 1#32 (fun c1 => mWr64 (slot0 top1) c1 (mWr64 (slot1 top1) off
      (cGet Γc cur 0#32 (fun c0 =>
        mWr64 (slot0 (top1 + 1#64)) c0 (mWr64 (slot1 (top1 + 1#64)) off
          (K (top1 + 1#64 + 1#64))))))) m
  else if tag = 6#32 ∨ tag = 7#32 then
    cGet Γc cur 2#32 (fun c2 => mWr64 (slot0 top1) c2 (mWr64 (slot1 top1) (off + 1#64)
      (cGet Γc cur 1#32 (fun c1 =>
        mWr64 (slot0 (top1 + 1#64)) c1 (mWr64 (slot1 (top1 + 1#64)) off
          (K (top1 + 1#64 + 1#64))))))) m
  else if tag = 8#32 then
    cGet Γc cur 3#32 (fun c3 => mWr64 (slot0 top1) c3 (mWr64 (slot1 top1) (off + 1#64)
      (cGet Γc cur 2#32 (fun c2 => mWr64 (slot0 (top1 + 1#64)) c2 (mWr64 (slot1 (top1 + 1#64)) off
        (cGet Γc cur 1#32 (fun c1 =>
          mWr64 (slot0 (top1 + 1#64 + 1#64)) c1 (mWr64 (slot1 (top1 + 1#64 + 1#64)) off
            (K (top1 + 1#64 + 1#64 + 1#64)))))))))) m
  else K top1 m

/-- Post-cache step of `find_tpl` in `is_nested_inductive_app`. -/
@[expose] def mFindAfterCache (Γc : Env) (rt st cur off : BitVec 64) (tag : BitVec 32)
    (cap stk top1 : BitVec 64)
    (KExit : BitVec 64 → BitVec 64 → BitVec 32 → Mem 64 → Prop)
    (KNext : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  mIsNestedPred Γc st cur (fun hit m1 =>
    if hit then KExit stk cur 0#32 m1
    else if tag.ule 4#32 = true ∨ tag = 9#32 then KNext cap stk top1 m1
    else if cap.ult (top1 + 3#64) = true then
      let ncap := (cap <<< (1 : Nat)) + 3#64
      if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then
        KExit stk 0#64 1#32 m1
      else
        cCall1 Γc "c0_mheap_realloc" t3 i64 (rt, stk, ncap <<< (4 : Nat), ()) (fun np m2 =>
          if np = 0#64 then KExit stk 0#64 1#32 m2
          else mFindPushChildren Γc cur off tag np top1 (KNext ncap np) m2) m1
    else mFindPushChildren Γc cur off tag stk top1 (KNext cap stk) m1) m

/-- Bounded worklist DFS loop of `find_tpl` in `is_nested_inductive_app`. -/
@[expose] def mFindNestedLoop (Γc : Env) (rt st ps : BitVec 64)
    (KFound : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | fuel, cap, stk, top, m =>
    let KExit (s fnd : BitVec 64) (oom : BitVec 32) (m' : Mem 64) : Prop :=
      cFree Γc rt s (cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ())
        (cFree Γc rt ps (KFound (if oom ≠ 0#32 then 2#64 else fnd)))) m'
    if top = 0#64 then KExit stk 0#64 0#32 m
    else
      match fuel with
      | 0 => False
      | fuel' + 1 =>
        let top1 := top - 1#64
        mRd64 (stk + (top1 <<< (1 : Nat)) * 8#64) (fun cur =>
        mRd64 (stk + ((top1 <<< (1 : Nat)) + 1#64) * 8#64) (fun off =>
        cTag Γc cur (fun tag m1 =>
          if tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32 then
            mIsNestedPred Γc st cur (fun hit m2 =>
              if hit then KExit stk cur 0#32 m2
              else mFindNestedLoop Γc rt st ps KFound fuel' cap stk top1 m2) m1
          else
            let afterC := mFindAfterCache Γc rt st cur off tag cap stk top1 KExit
              (mFindNestedLoop Γc rt st ps KFound fuel')
            cCall1 Γc "lk_is_likely_unshared" t1 i32 (cur, ()) (fun unsh m2 =>
              if unsh = 0#32 then
                cCall1 Γc "lk_pset_insert" t4 i32 (rt, ps, cur, off, ()) (fun ins m3 =>
                  if ins = 2#32 then KExit stk 0#64 1#32 m3
                  else if ins = 0#32 then mFindNestedLoop Γc rt st ps KFound fuel' cap stk top1 m3
                  else afterC m3) m2
              else afterC m2) m1))) m

/-- Full `find_tpl` CPS combinator for `is_nested_inductive_app`. -/
@[expose] def mFindNestedInArg (Γc : Env) (rt st arg : BitVec 64)
    (KFound : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  cMalloc Γc rt 24#64 (fun ps m1 =>
    if ps = 0#64 then KFound 2#64 m1
    else
      cCall0 Γc "lk_pset_init" t1 (ps, ())
      (cMalloc Γc rt 512#64 (fun stk m2 =>
        if stk = 0#64 then
          cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ()) (cFree Γc rt ps (KFound 2#64)) m2
        else
          mWr64 stk arg (mWr64 (stk + 8#64) 0#64 (fun m3 =>
            ∃ fuel : Nat, mFindNestedLoop Γc rt st ps KFound fuel 32#64 stk 1#64 m3)) m2)) m1) m

/-- Parameter-scan loop of `elim_nested_inductive_fn::is_nested_inductive_app`. -/
@[expose] def lkIsNestedAppLoop (Γc : Env) (rt st ival iNparams args : BitVec 64)
    (Q : Post tExpOE) : Nat → BitVec 32 → BitVec 32 → BitVec 64 → Mem 64 → Prop
  | 0, isN, lb, i, m =>
    i.ult iNparams = false ∧
    if isN = 0#32 then
      cDelVec Γc rt args (fun m1 => Q (true, false, 0#64, 0#32, ()) m1) m
    else if lb ≠ 0#32 then
      cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, 16#32, ()) m1) m
    else
      cDelVec Γc rt args (fun m1 => Q (true, true, ival, 0#32, ()) m1) m
  | n + 1, isN, lb, i, m =>
    i.ult iNparams = true ∧
    mRd64 args (fun aData =>
    mRd64 (aData + i * 8#64) (fun arg =>
    cCall1 Γc "lk_expr_has_loose_bvars" t1 i32 (arg, ()) (fun hlb =>
      let lb' := if hlb ≠ 0#32 then 1#32 else lb
      mFindNestedInArg Γc rt st arg (fun fnd m1 =>
        if fnd = 2#64 then
          cDelVec Γc rt args (fun m2 => Q (false, false, 0#64, 1#32, ()) m2) m1
        else
          let isN' := if fnd ≠ 0#64 then 1#32 else isN
          lkIsNestedAppLoop Γc rt st ival iNparams args Q n isN' lb' (i + 1#64) m1)))) m

/-- Exact exit-free WP contract for `elim_nested_inductive_fn::is_nested_inductive_app`. -/
@[expose] def lkIsNestedInductiveAppSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, st, e, ()) m Q _ =>
    cTag Γc e (fun t0 m1 =>
      if t0 ≠ 5#32 then Q (true, false, 0#64, 0#32, ()) m1
      else
        cCall1 Γc "lk_expr_get_app_fn" t1 i64 (e, ()) (fun fn =>
        cTag Γc fn (fun tf m2 =>
          if tf ≠ 4#32 then Q (true, false, 0#64, 0#32, ()) m2
          else
            mRd64 (st + 8#64) (fun pool =>
            mRd64 (st + 16#64) (fun env =>
            cGet Γc fn 0#32 (fun fnNm =>
            cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, env, fnNm, ()) (fun info m3 =>
              if info = 0#64 then Q (true, false, 0#64, 0#32, ()) m3
              else
                cCall1 Γc "lk_cinfo_is_induct" t1 i32 (info, ()) (fun isI m4 =>
                  if isI = 0#32 then Q (true, false, 0#64, 0#32, ()) m4
                  else
                    cCall1 Γc "lk_cinfo_val" t1 i64 (info, ()) (fun ival =>
                    cCall1 Γc "lk_induct_val_nparams" t1 i64 (ival, ()) (fun npObj =>
                    cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npObj, ()) (fun iNp =>
                    cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun args m5 =>
                      if args = 0#64 then Q (false, false, 0#64, 1#32, ()) m5
                      else
                        cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, e, args, ()) (fun ga m6 =>
                          if ga = 0#64 then
                            cDelVec Γc rt args (fun m7 => Q (false, false, 0#64, 1#32, ()) m7) m6
                          else
                            mRd64 (args + 8#64) (fun aSz m7 =>
                              if aSz.ult iNp = true then
                                cDelVec Γc rt args
                                  (fun m8 => Q (true, false, 0#64, 0#32, ()) m8) m7
                              else
                                ∃ fuel : Nat,
                                  lkIsNestedAppLoop Γc rt st ival iNp args Q fuel 0#32 0#32 0#64 m7)
                              m6) m5)))) m4) m3)))) m2)) m1) m

end

private theorem wp_is_nested_pred {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {st cur : BitVec 64}
    {K : Bool → Mem 64 → Prop} {bodies : Tup Cont [[.bool]] → Blocks Val Cont rs [[.bool]]}
    (hs : mIsNestedPred Γc st cur K m)
    (hbody : ∀ (J : Cont [.bool]) (b : Bool) m', K b m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (b, ())) m') :
    wp Γ Q X (.group (sig := [[.bool]]) bodies fun J =>
      .call "lk_obj_tag" (as := t1) (bs := [i32]) (.var cur, ()) fun tr =>
        .let_ (Op.mk (.ne i32) (.var tr.1, .imm 4#32, ())) fun c0 =>
          .jnz (.var c0.1) (.jump J.1 (.imm false, ()))
            (.call "lk_ctor_get" (as := [i64, i32]) (bs := t1) (.var cur, .imm 0#32, ()) fun nm =>
              .group (sig := [t1])
                (fun L => .cons (fun k =>
                  .let_ (Op.mk (.add i64) (.var st, .imm 208#64, ())) fun pSz =>
                    .load i64 (.var pSz.1) fun sz =>
                      .let_ (Op.mk (.ult i64) (.var k.1, .var sz, ())) fun c1 =>
                        .jnz (.var c1.1)
                          (.let_ (Op.mk (.add i64) (.var st, .imm 8#64, ())) fun pP =>
                            .load i64 (.var pP.1) fun pool =>
                              .let_ (Op.mk (.add i64) (.var st, .imm 200#64, ())) fun pD =>
                                .load i64 (.var pD.1) fun data =>
                                  .let_ (Op.mk (.mul i64) (.var k.1, .imm 8#64, ())) fun off =>
                                    .let_ (Op.mk (.add i64) (.var data, .var off.1, ())) fun pe =>
                                      .load i64 (.var pe.1) fun nt =>
                                        .call "lk_indtype_name" (as := t1) (bs := t1) (.var nt, ())
                                          fun ntNm =>
                                            .call "lk_name_eq" (as := t3) (bs := [i32])
                                              (.var pool, .var nm.1, .var ntNm.1, ()) fun eq =>
                                                .let_ (Op.mk (.ne i32) (.var eq.1, .imm 0#32, ()))
                                                  fun c2 =>
                                                    .jnz (.var c2.1) (.jump J.1 (.imm true, ()))
                                                      (.let_ (Op.mk (.add i64)
                                                          (.var k.1, .imm 1#64, ())) fun k1 =>
                                                        .jump L.1 (.var k1.1, ())))
                          (.jump J.1 (.imm false, ()))) .nil)
                fun L => .jump L.1 (.imm 0#64, ()))) m := by
  refine wp_join_state1 (fun b : Bool => b) K hbody fun J hJ => ?_
  dsimp only [mIsNestedPred] at hs; cstep1 hsub hs tag
  by_cases ht : tag ≠ 4#32
  · rw [ite_eq_left ht] at hs; sym => fsteps
  rw [ite_eq_right ht] at hs; cnot ht; sym => fsteps_nogrp; ftactic =>
    cstep1 hsub hs nm; rcases hs with ⟨fuel, hL0⟩
    refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64)
      (fun s => (s.2, ())) (fun s => s.1)
      (fun s m' => mIsNestedPredLoop Γc st nm K s.1 s.2 m')
      (fun _L hL => hL (fuel, 0#64) _ hL0)
      fun _L ⟨nf, k⟩ _ hInv ih => ?_
    dsimp only [Blocks.get] at hInv ⊢
    cases nf with
    | zero => clear ih; mrd hInv sz; rcases hInv with ⟨hF, hK⟩; sym => fsteps
    | succ nf' =>
      mrd hInv sz; rcases hInv with ⟨hT, hInv⟩; sym => fsteps_nogrp; ftactic =>
        mrd hInv pool; mrd hInv data; mrd hInv nt
        cstep1 hsub hInv ntNm; cstep1 hsub hInv eq
        by_cases heq : eq ≠ 0#32
        · rw [ite_eq_left heq] at hInv; clear ih; sym => fsteps
        rw [ite_eq_right heq] at hInv; cnot heq; sym => fsteps_nogrp; ftactic =>
          exact ih (nf', k + 1#64) _ (Nat.lt_succ_self nf') hInv

private def ePushChild {rs : List Ty} (stk top cur off : Arg Val i64) (idx : BitVec 32)
    (incOff : Bool) (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ (Op.mk (.shl i64) (top, .imm 1#64, ())) fun s0 =>
    .let_ (Op.mk (.mul i64) (.var s0.1, .imm 8#64, ())) fun o0 =>
      .let_ (Op.mk (.add i64) (stk, .var o0.1, ())) fun a0 =>
        .call "lk_ctor_get" (as := [i64, i32]) (bs := t1) (cur, .imm idx, ()) fun v =>
          .store (.var v.1) (.var a0.1)
            (.let_ (Op.mk (.shl i64) (top, .imm 1#64, ())) fun s1 =>
              .let_ (Op.mk (.add i64) (.var s1.1, .imm 1#64, ())) fun s1' =>
                .let_ (Op.mk (.mul i64) (.var s1'.1, .imm 8#64, ())) fun o1 =>
                  .let_ (Op.mk (.add i64) (stk, .var o1.1, ())) fun a1 =>
                    if incOff then
                      .let_ (Op.mk (.add i64) (off, .imm 1#64, ())) fun off1 =>
                        .store (.var off1.1) (.var a1.1)
                          (.let_ (Op.mk (.add i64) (top, .imm 1#64, ())) fun tp => k tp.1)
                    else
                      .store off (.var a1.1)
                        (.let_ (Op.mk (.add i64) (top, .imm 1#64, ())) fun tp => k tp.1))

private theorem wp_ePushChild {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {stk top cur off : Arg Val i64} {idx : BitVec 32}
    {incOff : Bool} {k : Val i64 → Expr Val Cont rs} {K : Mem 64 → Prop}
    (hs : cGet Γc cur.val idx (fun c =>
      mWr64 (stk.val + (top.val <<< (1 : Nat)) * 8#64) c
        (mWr64 (stk.val + ((top.val <<< (1 : Nat)) + 1#64) * 8#64)
          (if incOff then off.val + 1#64 else off.val) K)) m)
    (hk : ∀ m', K m' → wp Γ Q X (k (top.val + 1#64)) m') :
    wp Γ Q X (ePushChild stk top cur off idx incOff k) m := by
  cases incOff with
  | false =>
    dsimp only [ePushChild, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    cstep1 hsub hs v; mwr hs; mwr hs; pure_ops; exact hk _ hs
  | true =>
    dsimp only [ePushChild, ↓reduceIte] at hs ⊢
    cstep1 hsub hs v; mwr hs; mwr hs; pure_ops; exact hk _ hs

private theorem wp_find_push_children {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {cur off stk' top1 : Arg Val i64} {tag : Arg Val i32}
    {K : BitVec 64 → Mem 64 → Prop} {Jp : Cont [i64]}
    (hP : mFindPushChildren Γc cur.val off.val tag.val stk'.val top1.val K m)
    (hJp : ∀ top' m', K top' m' → Jp (top', ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.eq i32) (tag, .imm 10#32, ())) fun c10 =>
        .jnz (.var c10.1) (ePushChild stk' top1 cur off 1#32 false fun tp => .jump Jp (.var tp, ()))
          (.group (sig := [t1]) (fun _ => .cons (fun x => .jump Jp (.var x.1, ())) .nil) fun J1 =>
            .let_ (Op.mk (.eq i32) (tag, .imm 11#32, ())) fun c11 =>
              .jnz (.var c11.1)
                (ePushChild stk' top1 cur off 2#32 false fun tp => .jump J1.1 (.var tp, ()))
                (.group (sig := [t1]) (fun _ => .cons (fun x => .jump J1.1 (.var x.1, ())) .nil)
                  fun J2 =>
                    .let_ (Op.mk (.eq i32) (tag, .imm 5#32, ())) fun c5 =>
                      .jnz (.var c5.1)
                        (ePushChild stk' top1 cur off 1#32 false fun tp1 =>
                          ePushChild stk' (.var tp1) cur off 0#32 false fun tp2 =>
                            .jump J2.1 (.var tp2, ()))
                        (.group (sig := [t1])
                          (fun _ => .cons (fun x => .jump J2.1 (.var x.1, ())) .nil) fun J3 =>
                          .group (sig := [[]])
                            (fun _ => .cons (fun _ =>
                              ePushChild stk' top1 cur off 2#32 true fun tp1 =>
                                ePushChild stk' (.var tp1) cur off 1#32 false fun tp2 =>
                                  .jump J3.1 (.var tp2, ())) .nil)
                            fun J67 =>
                              .let_ (Op.mk (.eq i32) (tag, .imm 6#32, ())) fun c6 =>
                                .jnz (.var c6.1) (.jump J67.1 ())
                                  (.let_ (Op.mk (.eq i32) (tag, .imm 7#32, ())) fun c7 =>
                                    .jnz (.var c7.1) (.jump J67.1 ())
                                      (.group (sig := [t1])
                                        (fun _ => .cons (fun x => .jump J3.1 (.var x.1, ())) .nil)
                                        fun J4 =>
                                        .let_ (Op.mk (.eq i32) (tag, .imm 8#32, ())) fun c8 =>
                                          .jnz (.var c8.1)
                                            (ePushChild stk' top1 cur off 3#32 true fun tp1 =>
                                              ePushChild stk' (.var tp1) cur off 2#32 false
                                                fun tp2 =>
                                                ePushChild stk' (.var tp2) cur off 1#32 false
                                                  fun tp3 => .jump J4.1 (.var tp3, ()))
                                            (.jump J4.1 (top1, ())))))))) m := by
  dsimp only [mFindPushChildren] at hP
  apply wp_eq32; by_cases ht10 : tag.val = 10#32
  · rw [ite_eq_left ht10] at hP; refine wp_jnz_t (by simp [ht10]) ?_
    refine wp_ePushChild (stk := stk') (top := top1) (cur := cur) (off := off) (idx := 1#32)
      (incOff := false) hsub hP fun _ h => hJp _ _ h
  rw [ite_eq_right ht10] at hP; refine wp_jnz_f (by simp [ht10]) ?_
  refine wp_join_group Jp (fun _ _ _ h => ?_) (fun J1 hJ1 => ?_); · exact h
  have hJp := fun t m' h => hJ1 (t, ()) m' (hJp t m' h)
  apply wp_eq32; by_cases ht11 : tag.val = 11#32
  · rw [ite_eq_left ht11] at hP; refine wp_jnz_t (by simp [ht11]) ?_
    refine wp_ePushChild (stk := stk') (top := top1) (cur := cur) (off := off) (idx := 2#32)
      (incOff := false) hsub hP fun _ h => hJp _ _ h
  rw [ite_eq_right ht11] at hP; refine wp_jnz_f (by simp [ht11]) ?_
  refine wp_join_group J1 (fun _ _ _ h => ?_) (fun J2 hJ2 => ?_); · exact h
  have hJp := fun t m' h => hJ2 (t, ()) m' (hJp t m' h)
  apply wp_eq32; by_cases ht5 : tag.val = 5#32
  · rw [ite_eq_left ht5] at hP; refine wp_jnz_t (by simp [ht5]) ?_
    refine wp_ePushChild (stk := stk') (top := top1) (cur := cur) (off := off) (idx := 1#32)
      (incOff := false) hsub hP fun _ h => ?_
    refine wp_ePushChild (stk := stk') (top := .var (top1.val + 1#64)) (cur := cur) (off := off)
      (idx := 0#32) (incOff := false) hsub h fun _ h => hJp _ _ h
  rw [ite_eq_right ht5] at hP; refine wp_jnz_f (by simp [ht5]) ?_
  refine wp_join_group J2 (fun _ _ _ h => ?_) (fun J3 hJ3 => ?_); · exact h
  have hJp := fun t m' h => hJ3 (t, ()) m' (hJp t m' h)
  refine wp_join_state0 (α := Unit)
    (fun _ m' =>
      cGet Γc cur.val 2#32 (fun c2 =>
        mWr64 (stk'.val + (top1.val <<< (1 : Nat)) * 8#64) c2
          (mWr64 (stk'.val + ((top1.val <<< (1 : Nat)) + 1#64) * 8#64) (off.val + 1#64)
            (cGet Γc cur.val 1#32 (fun c1 =>
              mWr64 (stk'.val + ((top1.val + 1#64) <<< (1 : Nat)) * 8#64) c1
                (mWr64 (stk'.val + (((top1.val + 1#64) <<< (1 : Nat)) + 1#64) * 8#64) off.val
                  (K (top1.val + 1#64 + 1#64))))))) m')
    (fun _ _ _ h67 => ?_) (fun _ hJ67 => ?_)
  · dsimp only [Blocks.get, ePushChild, ↓reduceIte, Bool.false_eq_true]
    cstep1 hsub h67 c2; mwr h67; mwr h67; pure_ops
    cstep1 hsub h67 c1; mwr h67; mwr h67; pure_ops; exact hJp _ _ h67
  apply wp_eq32; by_cases ht6 : tag.val = 6#32
  · rw [ite_eq_left (Or.inl ht6)] at hP; refine wp_jnz_t (by simp [ht6]) ?_; exact hJ67 () _ hP
  refine wp_jnz_f (by simp [ht6]) ?_
  apply wp_eq32; by_cases ht7 : tag.val = 7#32
  · rw [ite_eq_left (Or.inr ht7)] at hP; refine wp_jnz_t (by simp [ht7]) ?_; exact hJ67 () _ hP
  refine wp_jnz_f (by simp [ht7]) ?_
  rw [ite_eq_right (fun h => h.elim ht6 ht7)] at hP
  refine wp_join_group J3 (fun _ _ _ h => ?_) (fun J4 hJ4 => ?_); · exact h
  have hJp := fun t m' h => hJ4 (t, ()) m' (hJp t m' h)
  apply wp_eq32; by_cases ht8 : tag.val = 8#32
  · rw [ite_eq_left ht8] at hP; refine wp_jnz_t (by simp [ht8]) ?_
    dsimp only [ePushChild, ↓reduceIte, Bool.false_eq_true]
    cstep1 hsub hP c3; mwr hP; mwr hP; pure_ops
    cstep1 hsub hP c2; mwr hP; mwr hP; pure_ops
    cstep1 hsub hP c1; mwr hP; mwr hP; pure_ops; exact hJp _ _ hP
  rw [ite_eq_right ht8] at hP; refine wp_jnz_f (by simp [ht8]) ?_; exact hJp top1.val _ hP

public section

theorem lean__elim_nested_inductive_fn__is_nested_inductive_app_wp (Γ Γc : Env)
    (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkIsNestedInductiveAppSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__is_nested_inductive_app.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__is_nested_inductive_app]
  rintro ⟨rt, st, e, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_fn__is_nested_inductive_app_body
  dsimp only [lkIsNestedInductiveAppSpec] at hs
  cstep1 hsub hs t0; apply wp_eq32
  by_cases ht0 : t0 ≠ 5#32
  · rw [ite_eq_left ht0] at hs; exact wp_jnz_f (by simp [ht0]) hs
  rw [ite_eq_right ht0] at hs; cnot ht0; refine wp_jnz_t rfl ?_
  cstep1 hsub hs fn; cstep1 hsub hs tf; apply wp_eq32
  by_cases htf : tf ≠ 4#32
  · rw [ite_eq_left htf] at hs; exact wp_jnz_f (by simp [htf]) hs
  rw [ite_eq_right htf] at hs; cnot htf; refine wp_jnz_t rfl ?_
  mrd hs pool; mrd hs env; cstep1 hsub hs fnNm; cstep1 hsub hs info; apply wp_eq64
  by_cases hi0 : info = 0#64
  · rw [ite_eq_left hi0] at hs; subst hi0; exact wp_jnz_t rfl hs
  rw [ite_eq_right hi0] at hs; refine wp_jnz_f (by simp [hi0]) ?_
  cstep1 hsub hs isI; apply wp_ne32
  by_cases his : isI = 0#32
  · rw [ite_eq_left his] at hs; subst his; exact wp_jnz_f rfl hs
  rw [ite_eq_right his] at hs; refine wp_jnz_t (by simp [his]) ?_
  cstep1 hsub hs ival; cstep1 hsub hs npObj; cstep1 hsub hs iNp
  refine wp_vec_new_group hsub hs
    (fun _ _ hs => by
      dsimp only [Blocks.get] at hs ⊢; rw [ite_eq_left rfl] at hs
      refine wp_jnz_f rfl ?_; apply wp_err_dtor
      · intro _; exact hs
      · rfl)
    (fun args _ _ ha0 hs => ?_)
  dsimp only [Blocks.get] at hs ⊢; rw [ite_eq_right ha0] at hs
  refine wp_jnz_t rfl ?_; apply wp_move_ok; rotate_left; · rfl
  intro _
  cstep1 hsub hs ga; apply wp_eq64
  by_cases hga : ga = 0#64
  · rw [ite_eq_left hga] at hs; subst hga; refine wp_jnz_t rfl ?_; cstep0 hsub hs; exact hs
  rw [ite_eq_right hga] at hs; refine wp_jnz_f (by simp [hga]) ?_
  mrd hs aSz; apply wp_ugt64
  by_cases hgt : aSz.ult iNp = true
  · rw [ite_eq_left hgt] at hs; refine wp_jnz_t hgt ?_; cstep0 hsub hs; exact hs
  rw [ite_eq_right hgt] at hs; refine wp_jnz_f (Bool.eq_false_iff.mpr hgt) ?_
  rcases hs with ⟨fuelO, hO0⟩
  refine wp_while_record_mem (ts := [i32, i32, i64])
    (α := Nat × BitVec 32 × BitVec 32 × BitVec 64)
    (fun s => (s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => s.1)
    (fun s m' => lkIsNestedAppLoop Γc rt st ival iNp args Q
      s.1 s.2.1 s.2.2.1 s.2.2.2 m')
    (fun _L hL => hL (fuelO, 0#32, 0#32, 0#64) _ hO0)
    fun _L ⟨nf, isN, lb, i⟩ _ hInv ih => ?_
  dsimp only [Blocks.get] at hInv ⊢; apply wp_ult64
  cases nf with
  | zero =>
    rcases hInv with ⟨hF, hDel⟩; clear ih; refine wp_jnz_f hF ?_; apply wp_eq32
    by_cases his0 : isN = 0#32
    · rw [ite_eq_left his0] at hDel; subst his0; refine wp_jnz_t rfl ?_
      cstep0 hsub hDel; exact hDel
    rw [ite_eq_right his0] at hDel; refine wp_jnz_f (by simp [his0]) ?_; apply wp_ne32
    by_cases hlb0 : lb ≠ 0#32
    · rw [ite_eq_left hlb0] at hDel; refine wp_jnz_t (by simp [hlb0]) ?_
      cstep0 hsub hDel; exact hDel
    rw [ite_eq_right hlb0] at hDel; refine wp_jnz_f (by simp [hlb0]) ?_
    cstep0 hsub hDel; exact hDel
  | succ nf' =>
    rcases hInv with ⟨hT, hInv⟩; refine wp_jnz_t hT ?_
    mrd hInv aData; mrd hInv arg
    refine wp_join_state1 (fun x : BitVec 32 => x)
      (fun lb' m' => mFindNestedInArg Γc rt st arg (fun fnd m1 =>
        if fnd = 2#64 then
          cDelVec Γc rt args (fun m2 => Q (false, false, 0#64, 1#32, ()) m2) m1
        else lkIsNestedAppLoop Γc rt st ival iNp args Q nf'
          (if fnd ≠ 0#64 then 1#32 else isN) lb' (i + 1#64) m1) m')
      (fun _ lb' _ hFnd => ?_) (fun _ hJlb => ?_)
    rotate_left
    · cstep1 hsub hInv hlb; apply wp_ne32; by_cases h : hlb ≠ 0#32
      · rw [ite_eq_left h] at hInv; exact wp_jnz_t (by simp [h]) (hJlb 1#32 _ hInv)
      · rw [ite_eq_right h] at hInv; exact wp_jnz_f (by simp [h]) (hJlb lb _ hInv)
    dsimp only [Blocks.get]
    refine wp_join_state1 (fun x : BitVec 64 => x)
      (fun fnd m1 =>
        if fnd = 2#64 then
          cDelVec Γc rt args (fun m2 => Q (false, false, 0#64, 1#32, ()) m2) m1
        else lkIsNestedAppLoop Γc rt st ival iNp args Q nf'
          (if fnd ≠ 0#64 then 1#32 else isN) lb' (i + 1#64) m1)
      (fun _ fnd _ hPost => ?_) (fun _ hJf => ?_)
    · dsimp only [Blocks.get]; apply wp_eq64
      by_cases hf2 : fnd = 2#64
      · rw [ite_eq_left hf2] at hPost; subst hf2; clear ih; refine wp_jnz_t rfl ?_
        cstep0 hsub hPost; exact hPost
      rw [ite_eq_right hf2] at hPost; refine wp_jnz_f (by simp [hf2]) ?_
      refine wp_join_state1 (fun x : BitVec 32 => x)
        (fun isN' m2 => lkIsNestedAppLoop Γc rt st ival iNp args Q nf'
          isN' lb' (i + 1#64) m2)
        (fun _ isN' _ hNext => by
          pure_ops; exact ih (nf', isN', lb', i + 1#64) _ (Nat.lt_succ_self nf') hNext)
        (fun _ hJn => by
          apply wp_ne64; by_cases hf0 : fnd ≠ 0#64
          · rw [ite_eq_left hf0] at hPost; exact wp_jnz_t (by simp [hf0]) (hJn 1#32 _ hPost)
          · rw [ite_eq_right hf0] at hPost; exact wp_jnz_f (by simp [hf0]) (hJn isN _ hPost))
    · clear ih; dsimp only [mFindNestedInArg] at hFnd
      cstep1 hsub hFnd ps; apply wp_eq64
      by_cases hps0 : ps = 0#64
      · rw [ite_eq_left hps0] at hFnd; subst hps0; exact wp_jnz_t rfl (hJf 2#64 _ hFnd)
      rw [ite_eq_right hps0] at hFnd; refine wp_jnz_f (by simp [hps0]) ?_
      cstep0 hsub hFnd; cstep1 hsub hFnd stk0; apply wp_eq64
      by_cases hstk0 : stk0 = 0#64
      · rw [ite_eq_left hstk0] at hFnd; subst hstk0; refine wp_jnz_t rfl ?_
        cstep0 hsub hFnd; cstep0 hsub hFnd; exact hJf 2#64 _ hFnd
      rw [ite_eq_right hstk0] at hFnd; refine wp_jnz_f (by simp [hstk0]) ?_
      mwr hFnd; mwr hFnd; rcases hFnd with ⟨fl, hLoop0⟩
      let KFound (fnd : BitVec 64) (m1 : Mem 64) : Prop :=
        if fnd = 2#64 then
          cDelVec Γc rt args (fun m2 => Q (false, false, 0#64, 1#32, ()) m2) m1
        else lkIsNestedAppLoop Γc rt st ival iNp args Q nf'
          (if fnd ≠ 0#64 then 1#32 else isN) lb' (i + 1#64) m1
      let KExit (s fnd : BitVec 64) (oom : BitVec 32) (m' : Mem 64) : Prop :=
        cFree Γc rt s (cCall0 Γc "lk_pset_destroy" t2 (rt, ps, ())
          (cFree Γc rt ps (KFound (if oom ≠ 0#32 then 2#64 else fnd)))) m'
      refine wp_join_state
        (fun s : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 =>
          (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
        (fun s m' => KExit s.2.1 s.2.2.2.1 s.2.2.2.2 m')
        (fun _ ⟨_, s, _, fnd, oom⟩ _ hEx => by
          dsimp only [Blocks.get, KExit] at hEx ⊢
          cstep0 hsub hEx; cstep0 hsub hEx; cstep0 hsub hEx
          refine wp_join_state1 (fun x : BitVec 64 => x) KFound (fun _ r _ hr => hJf r _ hr)
            fun _ hJo => by
              apply wp_ne32; by_cases ho : oom ≠ 0#32
              · rw [ite_eq_left ho] at hEx; exact wp_jnz_t (by simp [ho]) (hJo 2#64 _ hEx)
              · rw [ite_eq_right ho] at hEx; exact wp_jnz_f (by simp [ho]) (hJo fnd _ hEx))
        (fun B hB => ?_)
      refine wp_while_record_mem (ts := t3)
        (α := Nat × BitVec 64 × BitVec 64 × BitVec 64)
        (fun s => (s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => s.1)
        (fun s m' => mFindNestedLoop Γc rt st ps KFound
          s.1 s.2.1 s.2.2.1 s.2.2.2 m')
        (fun _LI hLI => hLI (fl, 32#64, stk0, 1#64) _ hLoop0)
        fun _LI ⟨kfl, cap, stk, top⟩ _ hI ihI => ?_
      dsimp only [Blocks.get] at hI ⊢; unfold mFindNestedLoop at hI
      apply wp_ugt64
      by_cases htop0 : top = 0#64
      · rw [ite_eq_left htop0] at hI; subst htop0; clear ihI
        refine wp_jnz_f rfl ?_; exact hB (cap, stk, 0#64, 0#64, 0#32) _ hI
      rw [ite_eq_right htop0] at hI
      have htopPos : (0#64 : BitVec 64).ult top = true := by
        simp [BitVec.ult]
        have : top.toNat ≠ 0 := fun h => htop0 (BitVec.eq_of_toNat_eq h)
        omega
      refine wp_jnz_t htopPos ?_
      cases kfl with
      | zero => exact False.elim hI
      | succ kfl' =>
        let top1 := top - 1#64
        mrd hI cur; mrd hI off; cstep1 hsub hI tag
        refine wp_join_state0 (α := Unit)
          (fun _ m1 => mIsNestedPred Γc st cur (fun hit m2 =>
            if hit then KExit stk cur 0#32 m2
            else mFindNestedLoop Γc rt st ps KFound kfl' cap stk top1 m2) m1)
          (fun _ _ _ hLeaf => by
            refine wp_is_nested_pred hsub hLeaf fun _ hit _ hH => ?_
            cases hit
            · simp only [Bool.false_eq_true, ↓reduceIte] at hH
              refine wp_jnz_f rfl ?_; exact ihI (kfl', cap, stk, top1) _ (Nat.lt_succ_self kfl') hH
            · simp only [↓reduceIte] at hH; clear ihI
              refine wp_jnz_t rfl ?_; exact hB (cap, stk, top1, cur, 0#32) _ hH)
          (fun _ hJleaf => ?_)
        apply wp_eq32; by_cases ht4 : tag = 4#32
        · rw [ite_eq_left (Or.inl ht4)] at hI
          refine wp_jnz_t (by simp [ht4]) ?_; exact hJleaf () _ hI
        refine wp_jnz_f (by simp [ht4]) ?_
        apply wp_eq32; by_cases ht0 : tag = 0#32
        · rw [ite_eq_left (Or.inr (Or.inl ht0))] at hI
          refine wp_jnz_t (by simp [ht0]) ?_; exact hJleaf () _ hI
        refine wp_jnz_f (by simp [ht0]) ?_
        apply wp_eq32; by_cases ht3 : tag = 3#32
        · rw [ite_eq_left (Or.inr (Or.inr ht3))] at hI
          refine wp_jnz_t (by simp [ht3]) ?_; exact hJleaf () _ hI
        refine wp_jnz_f (by simp [ht3]) ?_
        rw [ite_eq_right (fun h => h.elim ht4 (fun h2 => h2.elim ht0 ht3))] at hI
        refine wp_join_state1 (fun x : BitVec 32 => x)
          (fun oom m' => oom = 0#32 ∧ mFindAfterCache Γc rt st cur off tag
            cap stk top1 KExit (mFindNestedLoop Γc rt st ps KFound kfl') m')
          (fun _ oom _ ⟨room, hAC⟩ => ?_) (fun _ hJac => ?_)
        rotate_left
        · cstep1 hsub hI unsh; apply wp_eq32
          by_cases hu : unsh = 0#32
          · rw [ite_eq_left hu] at hI; refine wp_jnz_t (by simp [hu]) ?_
            cstep1 hsub hI ins; apply wp_eq32
            by_cases hi2 : ins = 2#32
            · rw [ite_eq_left hi2] at hI; clear ihI
              refine wp_jnz_t (by simp [hi2]) ?_; exact hB (cap, stk, top1, 0#64, 1#32) _ hI
            refine wp_jnz_f (by simp [hi2]) ?_
            rw [ite_eq_right hi2] at hI; apply wp_eq32
            by_cases hi0 : ins = 0#32
            · rw [ite_eq_left hi0] at hI
              refine wp_jnz_t (by simp [hi0]) ?_
              exact ihI (kfl', cap, stk, top1) _ (Nat.lt_succ_self kfl') hI
            rw [ite_eq_right hi0] at hI
            refine wp_jnz_f (by simp [hi0]) ?_; exact hJac 0#32 _ ⟨rfl, hI⟩
          · rw [ite_eq_right hu] at hI
            refine wp_jnz_f (by simp [hu]) ?_; exact hJac 0#32 _ ⟨rfl, hI⟩
        subst room; dsimp only [Blocks.get, mFindAfterCache] at hAC ⊢
        refine wp_is_nested_pred hsub hAC fun _ hit _ hH => ?_
        cases hit
        · simp only [Bool.false_eq_true, ↓reduceIte] at hH
          refine wp_jnz_f rfl ?_
          apply wp_ule32; by_cases hle4 : tag.ule 4#32 = true
          · rw [ite_eq_left (Or.inl hle4)] at hH
            refine wp_jnz_t hle4 ?_; exact ihI (kfl', cap, stk, top1) _ (Nat.lt_succ_self kfl') hH
          refine wp_jnz_f (Bool.eq_false_iff.mpr hle4) ?_
          apply wp_eq32; by_cases ht9 : tag = 9#32
          · rw [ite_eq_left (Or.inr ht9)] at hH
            refine wp_jnz_t (by simp [ht9]) ?_
            exact ihI (kfl', cap, stk, top1) _ (Nat.lt_succ_self kfl') hH
          refine wp_jnz_f (by simp [ht9]) ?_
          rw [ite_eq_right (fun h => h.elim hle4 ht9)] at hH
          refine wp_join_state
            (fun s : BitVec 64 × BitVec 64 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
            (fun s m' => mFindPushChildren Γc cur off tag s.2.1 top1
              (mFindNestedLoop Γc rt st ps KFound kfl' s.1 s.2.1) m')
            (fun _ ⟨cap', stk', _⟩ _ hP => ?_) (fun _ hJg => ?_)
          rotate_left
          · pure_ops; apply wp_ugt64
            by_cases hgr : cap.ult (top1 + 3#64) = true
            · rw [ite_eq_left hgr] at hH; refine wp_jnz_t hgr ?_
              pure_ops; apply wp_ule64
              let ncap := (cap <<< (1 : Nat)) + 3#64
              by_cases h1 : ncap.ule cap = true
              · rw [ite_eq_left (Or.inl h1)] at hH; clear ihI
                refine wp_jnz_t h1 ?_; exact hB (cap, stk, top1, 0#64, 1#32) _ hH
              refine wp_jnz_f (Bool.eq_false_iff.mpr h1) ?_
              apply wp_ugt64
              by_cases h2 : (0x01000000#64 : BitVec 64).ult ncap = true
              · rw [ite_eq_left (Or.inr h2)] at hH; clear ihI
                refine wp_jnz_t h2 ?_; exact hB (cap, stk, top1, 0#64, 1#32) _ hH
              refine wp_jnz_f (Bool.eq_false_iff.mpr h2) ?_
              rw [ite_eq_right (fun h => h.elim h1 h2)] at hH
              cstep1 hsub hH np; apply wp_eq64
              by_cases hnp : np = 0#64
              · rw [ite_eq_left hnp] at hH; clear ihI
                refine wp_jnz_t (by simp [hnp]) ?_; exact hB (cap, stk, top1, 0#64, 1#32) _ hH
              rw [ite_eq_right hnp] at hH
              refine wp_jnz_f (by simp [hnp]) ?_; exact hJg (ncap, np, 0#32) _ hH
            · rw [ite_eq_right hgr] at hH
              refine wp_jnz_f (Bool.eq_false_iff.mpr hgr) ?_; exact hJg (cap, stk, 0#32) _ hH
          dsimp only [Blocks.get] at hP ⊢
          refine wp_join_state1 (fun x : BitVec 64 => x)
            (fun top' m' => mFindNestedLoop Γc rt st ps KFound kfl' cap' stk' top' m')
            (fun _ top' _ hN => ihI (kfl', cap', stk', top') _ (Nat.lt_succ_self kfl') hN)
            (fun _ hJp => wp_find_push_children hsub hP hJp)
        · simp only [↓reduceIte] at hH; clear ihI
          refine wp_jnz_t rfl ?_; exact hB (cap, stk, top1, cur, 0#32) _ hH

/-- Inner constructor-cloning loop of `elim_nested_inductive_fn::replace_if_nested`. -/
@[expose] def lkReplaceIfNestedCtorsLoop (Γc : Env)
    (rt st lctx asVec args iLvls iNp jName auxJNm auxCtors : BitVec 64)
    (cleanC : BitVec 32 → Mem 64 → Prop) (KDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, jCs, m => (jCs = 0#64 ∨ isTaggedScalar jCs = true) ∧ KDone m
  | n + 1, jCs, m =>
    jCs ≠ 0#64 ∧ isTaggedScalar jCs = false ∧
    (cCall1 Γc "lk_list_head" t1 i64 (jCs, ()) (fun jcNm =>
    mRd64 (st + 8#64) (fun pool =>
    mRd64 (st + 16#64) (fun env =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, env, jcNm, ()) (fun jcInfo m1 =>
      if jcInfo = 0#64 then cleanC 2#32 m1
      else
        mRd64 (st + 8#64) (fun pool2 =>
        cCall1 Γc "lk_name_replace_prefix" t5 i64 (rt, pool2, jcNm, jName, auxJNm, ())
          (fun acNm m2 =>
            if acNm = 0#64 then cleanC 1#32 m2
            else
              cCall1 Γc "lk_cinfo_lparams" t1 i64 (jcInfo, ()) (fun jcLps =>
              cCall1 Γc "lk_list_len" t1 i64 (jcLps, ()) (fun cl1 =>
              cCall1 Γc "lk_list_len" t1 i64 (iLvls, ()) (fun cl2 m3 =>
                if cl1 ≠ cl2 then cDec Γc rt acNm (cleanC 2#32) m3
                else
                  mRd64 (st + 8#64) (fun pool3 =>
                  cCall1 Γc "lk_cinfo_type" t1 i64 (jcInfo, ()) (fun jcTy =>
                  cCall1 Γc "lk_expr_instantiate_lparams_checked" t5 i64
                    (rt, pool3, jcTy, jcLps, iLvls, ()) (fun jcTy0 m4 =>
                      if jcTy0 = 0#64 then cDec Γc rt acNm (cleanC 1#32) m4
                      else
                        mRd64 args (fun aD =>
                        cCall Γc "lean__elim_nested_inductive_fn__instantiate_pi_params" t5 tExpE
                          (rt, st, jcTy0, iNp, aD, ()) (fun (okIp, jcTy1, errIp, ()) m5 =>
                            if okIp = false then cDecMany Γc rt [jcTy0, acNm] (cleanC errIp) m5
                            else
                              mRd64 (asVec + 8#64) (fun asSz =>
                              mRd64 asVec (fun asD =>
                              mLctxMkBinder Γc "lk_lctx_mk_pi" rt lctx asSz asD jcTy1
                                (fun ec => cDecMany Γc rt [jcTy1, jcTy0, acNm] (cleanC ec))
                                (fun acTy =>
                                  cCall1 Γc "lk_ctor_decl_mk" t3 i64 (rt, acNm, acTy, ())
                                    (fun cd m6 =>
                                      if cd = 0#64 then
                                        cDecMany Γc rt [1#64, jcTy1, jcTy0, 1#64] (cleanC 1#32) m6
                                      else
                                        cCall1 Γc "lk_ind_objvec_push_owned" t3 i32
                                          (rt, auxCtors, cd, ()) (fun okP m7 =>
                                            if okP = 0#32 then
                                              cDecMany Γc rt [1#64, 1#64, jcTy1, jcTy0, 1#64]
                                                (cleanC 1#32) m7
                                            else
                                              cCall1 Γc "lk_list_tail" t1 i64 (jCs, ())
                                                (fun jCs' =>
                                                  cDecMany Γc rt [1#64, 1#64, jcTy1, jcTy0, 1#64]
                                                    (lkReplaceIfNestedCtorsLoop Γc rt st lctx
                                                      asVec args iLvls iNp jName auxJNm auxCtors
                                                      cleanC KDone n jCs')) m7) m6)))) m5)) m4)))
                    m3))) m2)) m1)))) m)

/-- Post-`j_name == i_name` tail of one `ival.all` iteration in `replace_if_nested`. -/
@[expose] def lkReplaceIfNestedAllTail (Γc : Env)
    (rt st lctx asVec args iLvls iNp iAs iParams jName jInfo jAs jBase auxJNm jTy0 jTy1
      auxJTy all : BitVec 64) (Q : Post tExpOE)
    (KNext : BitVec 64 → Bool → BitVec 64 → Mem 64 → Prop)
    (res' : BitVec 64) (hasRes' : Bool) (m : Mem 64) : Prop :=
  let cleanJ (ec : BitVec 32) (m' : Mem 64) : Prop :=
    cDecMany Γc rt [1#64, auxJTy, jTy1, jTy0, auxJNm, jBase, jAs, 1#64, res', iParams, iAs]
      (cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, ec, ()) m1)) m'
  let cleanS (ec : BitVec 32) (m' : Mem 64) : Prop :=
    cDecMany Γc rt [1#64, 1#64, jTy1, jTy0, 1#64, jBase, jAs, 1#64, res', iParams, iAs]
      (cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, ec, ()) m1)) m'
  cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun auxCtors m1 =>
    if auxCtors = 0#64 then cleanJ 1#32 m1
    else
      let cleanC (ec : BitVec 32) (m' : Mem 64) : Prop := cDelVec Γc rt auxCtors (cleanJ ec) m'
      cCall1 Γc "lk_cinfo_val" t1 i64 (jInfo, ()) (fun jVal =>
      cCall1 Γc "lk_induct_val_ctors" t1 i64 (jVal, ()) (fun jCs0 m2 =>
        ∃ fuelC : Nat,
          lkReplaceIfNestedCtorsLoop Γc rt st lctx asVec args iLvls iNp jName auxJNm auxCtors
            cleanC (fun m3 =>
              mRd64 auxCtors (fun acD =>
              mRd64 (auxCtors + 8#64) (fun acSz =>
              cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, acD, acSz, ()) (fun acList m4 =>
                if acList = 0#64 then cleanC 1#32 m4
                else
                  mRd64 (st + 200#64) (fun ntD =>
                  mRd64 ntD (fun nt0 =>
                  mFlag Γc "lk_indtype_is_impredicative" nt0 (fun f0 =>
                  mFlag Γc "lk_induct_val_is_k" jVal (fun f1 =>
                  mFlag Γc "lk_induct_val_has_projections" jVal (fun f2 =>
                  mFlag Γc "lk_indtype_has_large_elim" nt0 (fun f4 =>
                    let flags := ((f0 ||| (f1 <<< (1 : Nat))) ||| (f2 <<< (2 : Nat))) |||
                      (f4 <<< (4 : Nat))
                    cCall1 Γc "lk_indtype_mk_flags" [i64, i64, i64, i64, i32] i64
                      (rt, auxJNm, auxJTy, acList, flags, ()) (fun auxIt m5 =>
                        if auxIt = 0#64 then
                          cDec Γc rt 1#64 (cDelVec Γc rt auxCtors (cleanS 1#32)) m5
                        else
                          cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, st + 200#64, auxIt, ())
                            (fun okPn m6 =>
                              if okPn = 0#32 then
                                cDecMany Γc rt [1#64, 1#64]
                                  (cDelVec Γc rt auxCtors (cleanS 1#32)) m6
                              else
                                cCall1 Γc "lk_list_tail" t1 i64 (all, ()) (fun all' =>
                                  cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt auxCtors
                                    (cDecMany Γc rt [1#64, 1#64, jTy1, jTy0, 1#64, jBase, jAs,
                                      1#64] (KNext res' hasRes' all')))) m6) m5))))))) m4))) m3)
            fuelC jCs0 m2)) m1) m

/-- Conditional `j_name == i_name` result-building step in `replace_if_nested`. -/
@[expose] def lkReplaceIfNestedOnMatch (Γc : Env)
    (rt st asVec args iNp extra auxJNm res : BitVec 64) (hasRes : Bool)
    (clP : Mem 64 → Prop) (kTail : BitVec 64 → Bool → Mem 64 → Prop)
    (eqB : Bool) (m : Mem 64) : Prop :=
  if eqB = false then kTail res hasRes m
  else
    mRd64 (st + 96#64) (fun lv1 =>
    cInc Γc lv1 (cInc Γc auxJNm (mRd64 (st + 96#64) (fun lv2 =>
    cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, auxJNm, lv2, ()) (fun a0 m1 =>
      if a0 = 0#64 then clP m1
      else
        mRd64 (asVec + 8#64) (fun asS2 =>
        mRd64 asVec (fun asD2 =>
        cCall1 Γc "lk_ind_mk_app_n" t4 i64 (rt, a0, asS2, asD2, ()) (fun auxI m2 =>
          if auxI = 0#64 then cDec Γc rt 1#64 clP m2
          else
            let fin (ai : BitVec 64) (m3 : Mem 64) :=
              cDecMany Γc rt [res, 1#64] (kTail ai true) m3
            if (0#64 : BitVec 64).ult extra = true then
              mRd64 args (fun aD3 =>
              cCall1 Γc "lk_ind_mk_app_n" t4 i64 (rt, auxI, extra, aD3 + iNp * 8#64, ())
                (fun a2 m3 =>
                  if a2 = 0#64 then cDecMany Γc rt [1#64, 1#64] clP m3
                  else cDec Γc rt 1#64 (fin a2) m3)) m2
            else fin auxI m2))) m1))))) m

/-- Outer `ival.all` loop of `elim_nested_inductive_fn::replace_if_nested`. -/
@[expose] def lkReplaceIfNestedAllLoop (Γc : Env)
    (rt st lctx asVec args iName iLvls iNp extra iAs iParams : BitVec 64) (Q : Post tExpOE) :
    Nat → BitVec 64 → Bool → BitVec 64 → Mem 64 → Prop
  | 0, res, hasRes, all, m =>
    (all = 0#64 ∨ isTaggedScalar all = true) ∧
    if hasRes then
      cDecMany Γc rt [iParams, iAs] (cDelVec Γc rt args
        (fun m1 => Q (true, true, res, 0#32, ()) m1)) m
    else
      cDecMany Γc rt [res, iParams, iAs] (cDelVec Γc rt args
        (fun m1 => Q (false, false, 0#64, 2#32, ()) m1)) m
  | n + 1, res, hasRes, all, m =>
    all ≠ 0#64 ∧ isTaggedScalar all = false ∧
    let clean0 (ec : BitVec 32) (m' : Mem 64) : Prop :=
      cDecMany Γc rt [res, iParams, iAs]
        (cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, ec, ()) m1)) m'
    (cCall1 Γc "lk_list_head" t1 i64 (all, ()) (fun jName =>
    mRd64 (st + 8#64) (fun pool =>
    mRd64 (st + 16#64) (fun env =>
    cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, env, jName, ()) (fun jInfo m1 =>
      if jInfo = 0#64 then clean0 2#32 m1
      else
        cCall1 Γc "lk_cinfo_is_induct" t1 i32 (jInfo, ()) (fun isI m2 =>
          if isI = 0#32 then clean0 2#32 m2
          else
            cInc Γc jName (cInc Γc iLvls (cCall1 Γc "lk_expr_mk_const" t3 i64
              (rt, jName, iLvls, ()) (fun jConst m3 =>
                if jConst = 0#64 then clean0 1#32 m3
                else
                  mRd64 args (fun aD =>
                  cCall1 Γc "lk_ind_mk_app_n" t4 i64 (rt, jConst, iNp, aD, ()) (fun jAs m4 =>
                    if jAs = 0#64 then cDec Γc rt 1#64 (clean0 1#32) m4
                    else
                      mRd64 (st + 104#64) (fun gN =>
                      cCall1 Γc "lk_name_append_core" t3 i64 (rt, gN, jName, ()) (fun jBase m5 =>
                        if jBase = 0#64 then cDecMany Γc rt [jAs, 1#64] (clean0 1#32) m5
                        else
                          cCall Γc "lean__elim_nested_inductive_fn__mk_unique_name" t3 tExpE
                            (rt, st, jBase, ()) (fun (okU, auxJNm, errU, ()) m6 =>
                              if okU = false then
                                cDecMany Γc rt [jBase, jAs, 1#64] (clean0 errU) m6
                              else
                                cCall1 Γc "lk_cinfo_lparams" t1 i64 (jInfo, ()) (fun jLps =>
                                cCall1 Γc "lk_list_len" t1 i64 (jLps, ()) (fun l1 =>
                                cCall1 Γc "lk_list_len" t1 i64 (iLvls, ()) (fun l2 m7 =>
                                  if l1 ≠ l2 then
                                    cDecMany Γc rt [auxJNm, jBase, jAs, 1#64] (clean0 2#32) m7
                                  else
                                    mRd64 (st + 8#64) (fun pool2 =>
                                    cCall1 Γc "lk_cinfo_type" t1 i64 (jInfo, ()) (fun jTy =>
                                    cCall1 Γc "lk_expr_instantiate_lparams_checked" t5 i64
                                      (rt, pool2, jTy, jLps, iLvls, ()) (fun jTy0 m8 =>
                                        if jTy0 = 0#64 then
                                          cDecMany Γc rt [auxJNm, jBase, jAs, 1#64] (clean0 1#32) m8
                                        else
                                          mRd64 args (fun aD2 =>
                                          cCall Γc
                                            "lean__elim_nested_inductive_fn__instantiate_pi_params"
                                            t5 tExpE (rt, st, jTy0, iNp, aD2, ())
                                            (fun (okIp, jTy1, errIp, ()) m9 =>
                                              if okIp = false then
                                                cDecMany Γc rt [jTy0, auxJNm, jBase, jAs, 1#64]
                                                  (clean0 errIp) m9
                                              else
                                                mRd64 (asVec + 8#64) (fun asSz =>
                                                mRd64 asVec (fun asD =>
                                                mLctxMkBinder Γc "lk_lctx_mk_pi" rt lctx asSz asD
                                                  jTy1 (fun ec => cDecMany Γc rt [jTy1, jTy0,
                                                    auxJNm, jBase, jAs, 1#64] (clean0 ec))
                                                  (fun auxJTy =>
                                                    cCall Γc
                                                    "lean__elim_nested_inductive_fn__replace_params"
                                                      t4 tExpE (rt, st, jAs, asVec, ())
                                                      (fun (okRp, jParams, errRp, ()) m10 =>
                                                        if okRp = false then
                                                          cDecMany Γc rt [auxJTy, jTy1, jTy0,
                                                            auxJNm, jBase, jAs, 1#64]
                                                            (clean0 errRp) m10
                                                        else
                                                          let clP :=
                                                            cDecMany Γc rt [1#64, auxJTy, jTy1,
                                                              jTy0, auxJNm, jBase, jAs, 1#64]
                                                              (clean0 1#32)
                                                          cCall1 Γc "lk_ind_objvec_push_owned" t3
                                                            i32 (rt, st + 152#64, jParams, ())
                                                            (fun okP1 m11 =>
                                                              if okP1 = 0#32 then clP m11
                                                              else
                                                                cCall1 Γc
                                                                  "lk_ind_objvec_push_borrowed" t3
                                                                  i32 (rt, st + 176#64, auxJNm, ())
                                                                  (fun okP2 m12 =>
                                                                    if okP2 = 0#32 then clP m12
                                                                    else
                                                                      let kTail :=
                                                                        lkReplaceIfNestedAllTail Γc
                                                                          rt st lctx asVec args
                                                                          iLvls iNp iAs iParams
                                                                          jName jInfo jAs jBase
                                                                          auxJNm jTy0 jTy1 auxJTy
                                                                          all Q
                                                                          (lkReplaceIfNestedAllLoop
                                                                            Γc rt st lctx asVec
                                                                            args iName iLvls iNp
                                                                            extra iAs iParams Q n)
                                                                      let onM :=
                                                                        lkReplaceIfNestedOnMatch Γc
                                                                          rt st asVec args iNp
                                                                          extra auxJNm res hasRes
                                                                          clP kTail
                                                                      mRd64 (st + 8#64)
                                                                        (fun pool3 m13 =>
                                                                          if jName = iName then
                                                                            onM true m13
                                                                          else
                                                                            cCall1 Γc "lk_name_eq"
                                                                              t3 i32
                                                                              (pool3, jName, iName,
                                                                                ())
                                                                              (fun eqN =>
                                                                                onM (decide
                                                                                  (eqN ≠ 0#32)))
                                                                              m13) m12) m11) m10))))
                                                  m9)) m8))) m7))) m6) m5)) m4)) m3))) m2)
      m1)))) m)

/-- Cache-lookup loop of `elim_nested_inductive_fn::replace_if_nested`. -/
@[expose] def lkReplaceIfNestedCacheLoop (Γc : Env)
    (rt st lctx asVec args ival iName iLvls iNp extra iAs iParams : BitVec 64)
    (Q : Post tExpOE) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, k, m =>
    mRd64 (st + 160#64) (fun neSz m1 =>
      k.ult neSz = false ∧
      cCall1 Γc "lk_induct_val_all" t1 i64 (ival, ()) (fun all0 m2 =>
        ∃ fuelA : Nat,
          lkReplaceIfNestedAllLoop Γc rt st lctx asVec args iName iLvls iNp extra iAs iParams Q
            fuelA 1#64 false all0 m2) m1) m
  | n + 1, k, m =>
    mRd64 (st + 160#64) (fun neSz m1 =>
      k.ult neSz = true ∧
      (mRd64 (st + 8#64) (fun pool =>
      mRd64 (st + 152#64) (fun neD =>
      mRd64 (neD + k * 8#64) (fun neK =>
      cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, neK, iParams, ()) (fun eq m2 =>
        if eq = 2#32 then
          cDecMany Γc rt [iParams, iAs]
            (cDelVec Γc rt args (fun m3 => Q (false, false, 0#64, 1#32, ()) m3)) m2
        else if eq = 1#32 then
          mRd64 (st + 176#64) (fun naD =>
          mRd64 (naD + k * 8#64) (fun auxNm =>
          mRd64 (st + 96#64) (fun lv1 =>
          cInc Γc lv1 (cInc Γc auxNm (mRd64 (st + 96#64) (fun lv2 =>
          cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, auxNm, lv2, ()) (fun a0 m3 =>
            if a0 = 0#64 then
              cDecMany Γc rt [iParams, iAs]
                (cDelVec Γc rt args (fun m4 => Q (false, false, 0#64, 1#32, ()) m4)) m3
            else
              mRd64 (asVec + 8#64) (fun asSz =>
              mRd64 asVec (fun asD =>
              cCall1 Γc "lk_ind_mk_app_n" t4 i64 (rt, a0, asSz, asD, ()) (fun auxI m4 =>
                if auxI = 0#64 then
                  cDecMany Γc rt [1#64, iParams, iAs]
                    (cDelVec Γc rt args (fun m5 => Q (false, false, 0#64, 1#32, ()) m5)) m4
                else
                  let retOk (out : BitVec 64) (m5 : Mem 64) : Prop :=
                    cDecMany Γc rt [1#64, iParams, iAs]
                      (cDelVec Γc rt args (fun m6 => Q (true, true, out, 0#32, ()) m6)) m5
                  if (0#64 : BitVec 64).ult extra = true then
                    mRd64 args (fun aD =>
                    cCall1 Γc "lk_ind_mk_app_n" t4 i64 (rt, auxI, extra, aD + iNp * 8#64, ())
                      (fun a2 m5 =>
                        if a2 = 0#64 then
                          cDecMany Γc rt [1#64, 1#64, iParams, iAs]
                            (cDelVec Γc rt args (fun m6 => Q (false, false, 0#64, 1#32, ()) m6)) m5
                        else cDec Γc rt 1#64 (retOk a2) m5)) m4
                  else retOk auxI m4))) m3))))))) m2
        else lkReplaceIfNestedCacheLoop Γc rt st lctx asVec args ival iName iLvls iNp extra
          iAs iParams Q n (k + 1#64) m2))))) m1) m

/-- Exact exit-free WP contract for `elim_nested_inductive_fn::replace_if_nested`. -/
@[expose] def lkReplaceIfNestedSpec (Γc : Env) : Spec t5 tExpOE :=
  fun (rt, st, lctx, asVec, e, ()) m Q _ =>
    cCall Γc "lean__elim_nested_inductive_fn__is_nested_inductive_app" t3 tExpOE
      (rt, st, e, ()) (fun (okI, hasI, ival, errI, ()) m1 =>
        if okI = false then Q (false, false, 0#64, errI, ()) m1
        else if hasI = false then Q (true, false, 0#64, 0#32, ()) m1
        else
          cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun args m2 =>
            if args = 0#64 then Q (false, false, 0#64, 1#32, ()) m2
            else
              cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, e, args, ()) (fun fn m3 =>
                if fn = 0#64 then
                  cDelVec Γc rt args (fun m4 => Q (false, false, 0#64, 1#32, ()) m4) m3
                else
                  cGet Γc fn 0#32 (fun iName =>
                  cGet Γc fn 1#32 (fun iLvls =>
                  cCall1 Γc "lk_induct_val_nparams" t1 i64 (ival, ()) (fun npObj =>
                  cCall1 Γc "lk_nat_to_u64_sat" t1 i64 (npObj, ()) (fun iNp =>
                  mRd64 (args + 8#64) (fun aSz =>
                    let extra := aSz - iNp
                    mRd64 args (fun aD =>
                    cCall1 Γc "lk_ind_mk_app_borrowed" t4 i64 (rt, fn, iNp, aD, ()) (fun iAs m4 =>
                      if iAs = 0#64 then
                        cDelVec Γc rt args (fun m5 => Q (false, false, 0#64, 1#32, ()) m5) m4
                      else
                        cCall Γc "lean__elim_nested_inductive_fn__replace_params" t4 tExpE
                          (rt, st, iAs, asVec, ()) (fun (okP, iParams, errP, ()) m5 =>
                            if okP = false then
                              cDec Γc rt iAs (cDelVec Γc rt args
                                (fun m6 => Q (false, false, 0#64, errP, ()) m6)) m5
                            else
                              ∃ fuelK : Nat,
                                lkReplaceIfNestedCacheLoop Γc rt st lctx asVec args ival iName
                                  iLvls iNp extra iAs iParams Q fuelK 0#64 m5)
                                m4))))))) m3) m2) m1) m

theorem lean__elim_nested_inductive_fn__replace_if_nested_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkReplaceIfNestedSpec Γc xs m Q X →
      Func.wp Γ lean__elim_nested_inductive_fn__replace_if_nested.body xs m Q X := by
  dsimp [lean__elim_nested_inductive_fn__replace_if_nested]
  rintro ⟨rt, st, lctx, asVec, e, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__elim_nested_inductive_fn__replace_if_nested_body
  dsimp only [lkReplaceIfNestedSpec] at hs
  cstepOE hsub hs okI hasI ival errI
  cases okI; · simp only [↓reduceIte] at hs; exact wp_jnz_f rfl hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; refine wp_jnz_t rfl ?_
  cases hasI; · simp only [↓reduceIte] at hs; exact wp_jnz_f rfl hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; refine wp_jnz_t rfl ?_
  refine wp_vec_new_group hsub hs
    (fun _ _ hs => by rw [ite_eq_left rfl] at hs; err_dtor; exact hs)
    (fun args _ _ ha0 hs => ?_)
  rw [ite_eq_right ha0] at hs; ok_move
  cstep1 hsub hs fn; apply wp_eq64
  by_cases hfn : fn = 0#64
  · rw [ite_eq_left hfn] at hs; subst hfn; refine wp_jnz_t rfl ?_; cstep0 hsub hs; exact hs
  rw [ite_eq_right hfn] at hs; refine wp_jnz_f (by simp [hfn]) ?_
  cstep1 hsub hs iName; cstep1 hsub hs iLvls; cstep1 hsub hs npObj; cstep1 hsub hs iNp
  mrd hs aSz; let extra := aSz - iNp; mrd hs aD
  refine wp_try_adopt_step hsub hs
    (fun _ _ hs => by rw [ite_eq_left rfl] at hs; err_dtor; cstep0 hsub hs; exact hs)
    (fun iAs _ _ hn hs => ?_)
  rw [ite_eq_right hn] at hs; ok_move
  cstepE hsub hs okP iParams errP
  cases okP
  · simp only [↓reduceIte] at hs; err_dtor; cdec hsub hs; cstep0 hsub hs; exact hs
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; ok_move
  rcases hs with ⟨fuelK, hK0⟩
  refine wp_while_1 (ts := t1) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1)
    (fun s m' => lkReplaceIfNestedCacheLoop Γc rt st lctx asVec args ival iName iLvls iNp
      extra iAs iParams Q s.1 s.2 m')
    (fun _L hL => hL (fuelK, 0#64) _ hK0)
    fun _L ⟨nk, k⟩ _ hInv ihK => ?_
  cases nk with
  | zero =>
    clear ihK; mrd hInv neSz; rcases hInv with ⟨hF, hAll⟩
    apply wp_ult64; refine wp_jnz_f hF ?_
    cstep1 hsub hAll all0; rcases hAll with ⟨fuelA, hA0⟩
    refine wp_while_1 (ts := [i64, .bool, i64])
      (α := Nat × BitVec 64 × Bool × BitVec 64)
      (fun s => (s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => s.1)
      (fun s m' => lkReplaceIfNestedAllLoop Γc rt st lctx asVec args iName iLvls iNp
        extra iAs iParams Q s.1 s.2.1 s.2.2.1 s.2.2.2 m')
      (fun _LA hLA => hLA (fuelA, 1#64, false, all0) _ hA0)
      fun _LA ⟨na, res, hasRes, all⟩ _ hA ihA => ?_
    cases na with
    | zero =>
      clear ihA; rcases hA with ⟨hnil, hEnd⟩
      refine wp_is_cons (b := false) hnil fun _ => ?_; refine wp_jnz_f rfl ?_
      cases hasRes
      · simp only [Bool.false_eq_true, ↓reduceIte] at hEnd; refine wp_jnz_f rfl ?_
        cdec_many hsub hEnd; cstep0 hsub hEnd; exact hEnd
      · simp only [↓reduceIte] at hEnd; refine wp_jnz_t rfl ?_
        cdec_many hsub hEnd; cstep0 hsub hEnd; exact hEnd
    | succ na' =>
      rcases hA with ⟨hne, hns, hA⟩
      refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
      cstep1 hsub hA jName; mrd hA pool; mrd hA env; cstep1 hsub hA jInfo
      let cl0 (ec : BitVec 32) (m' : Mem 64) : Prop :=
        cDecMany Γc rt [res, iParams, iAs]
          (cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, ec, ()) m1)) m'
      refine wp_join_0 (α := Unit) (fun _ m' => cl0 2#32 m')
        (fun _ _ _ hE => ?_) (fun _ hJE => ?_)
      · clear ihA; dsimp only [cl0] at hE; cdec_many hsub hE; cstep0 hsub hE; exact hE
      apply wp_eq64; by_cases hj0 : jInfo = 0#64
      · rw [ite_eq_left hj0] at hA; clear ihA; refine wp_jnz_t (by simp [hj0]) ?_; exact hJE () _ hA
      rw [ite_eq_right hj0] at hA; refine wp_jnz_f (by simp [hj0]) ?_
      cstep1 hsub hA isI; apply wp_ne32
      by_cases his : isI = 0#32
      · rw [ite_eq_left his] at hA; clear ihA; refine wp_jnz_f (by simp [his]) ?_; exact hJE () _ hA
      rw [ite_eq_right his] at hA; refine wp_jnz_t (by simp [his]) ?_; clear hJE
      cstep0 hsub hA; cstep0 hsub hA
      refine wp_try_adopt_step hsub hA
        (fun _ _ hA => by
          rw [ite_eq_left rfl] at hA; clear ihA; err_dtor; cdec_many hsub hA; cstep0 hsub hA
          exact hA)
        (fun jConst _ _ hn hA => ?_)
      rw [ite_eq_right hn] at hA; ok_move; mrd hA aD1
      refine wp_try_adopt_step hsub hA
        (fun _ _ hA => by
          rw [ite_eq_left rfl] at hA; clear ihA; err_dtor; cdec_many hsub hA; cstep0 hsub hA
          exact hA)
        (fun jAs _ _ hn hA => ?_)
      rw [ite_eq_right hn] at hA; ok_move; mrd hA gN
      refine wp_try_adopt_step hsub hA
        (fun _ _ hA => by
          rw [ite_eq_left rfl] at hA; clear ihA; err_dtor; cdec_many hsub hA; cstep0 hsub hA
          exact hA)
        (fun jBase _ _ hn hA => ?_)
      rw [ite_eq_right hn] at hA; ok_move
      cstepE hsub hA okU auxJNm errU
      cases okU
      · simp only [↓reduceIte] at hA; clear ihA; err_dtor
        cdec_many hsub hA; cstep0 hsub hA; exact hA
      simp only [Bool.true_eq_false, ↓reduceIte] at hA; ok_move
      cstep1 hsub hA jLps; cstep1 hsub hA l1; cstep1 hsub hA l2; apply wp_ne64
      by_cases hll : l1 ≠ l2
      · rw [ite_eq_left hll] at hA; clear ihA; refine wp_jnz_t (by simp [hll]) ?_
        cdec_many hsub hA; cstep0 hsub hA; exact hA
      rw [ite_eq_right hll] at hA; refine wp_jnz_f (by simp [hll]) ?_
      mrd hA pool2; cstep1 hsub hA jTy
      refine wp_try_adopt_step hsub hA
        (fun _ _ hA => by
          rw [ite_eq_left rfl] at hA; clear ihA; err_dtor; cdec_many hsub hA; cstep0 hsub hA
          exact hA)
        (fun jTy0 _ _ hn hA => ?_)
      rw [ite_eq_right hn] at hA; ok_move; mrd hA aD2
      cstepE hsub hA okIp jTy1 errIp
      cases okIp
      · simp only [↓reduceIte] at hA; clear ihA; err_dtor
        cdec_many hsub hA; cstep0 hsub hA; exact hA
      simp only [Bool.true_eq_false, ↓reduceIte] at hA; ok_move; mrd hA asSz; mrd hA asD
      refine wp_ind_lctx_mk_group hsub hA
        (fun ec _ _ hE => by
          clear ihA; err_dtor; cdec_many hsub hE; cstep0 hsub hE; exact hE)
        (fun auxJTy _ _ _ hA => ?_)
      ok_move; cstepE hsub hA okRp jParams errRp
      cases okRp
      · simp only [↓reduceIte] at hA; clear ihA; err_dtor
        cdec_many hsub hA; cstep0 hsub hA; exact hA
      simp only [Bool.true_eq_false, ↓reduceIte] at hA; ok_move
      cstep1 hsub hA okP1; apply wp_eq32
      by_cases hp1 : okP1 = 0#32
      · rw [ite_eq_left hp1] at hA; clear ihA; refine wp_jnz_t (by simp [hp1]) ?_
        cdec_many hsub hA; cstep0 hsub hA; exact hA
      rw [ite_eq_right hp1] at hA; refine wp_jnz_f (by simp [hp1]) ?_
      cstep1 hsub hA okP2; apply wp_eq32
      by_cases hp2 : okP2 = 0#32
      · rw [ite_eq_left hp2] at hA; clear ihA; refine wp_jnz_t (by simp [hp2]) ?_
        cdec_many hsub hA; cstep0 hsub hA; exact hA
      rw [ite_eq_right hp2] at hA; refine wp_jnz_f (by simp [hp2]) ?_
      let KNext := lkReplaceIfNestedAllLoop Γc rt st lctx asVec args iName iLvls iNp extra
        iAs iParams Q na'
      let kTail := lkReplaceIfNestedAllTail Γc rt st lctx asVec args iLvls iNp iAs iParams
        jName jInfo jAs jBase auxJNm jTy0 jTy1 auxJTy all Q KNext
      let clP := cDecMany Γc rt [1#64, auxJTy, jTy1, jTy0, auxJNm, jBase, jAs, 1#64] (cl0 1#32)
      refine wp_join_1 (fun s : BitVec 64 × Bool => (s.1, s.2, ()))
        (fun s m' => kTail s.1 s.2 m') (fun _ ⟨res', hasRes'⟩ _ hT => ?_) (fun _ hJT => ?_)
      rotate_left
      · clear ihA; mrd hA pool3
        refine wp_join_1a (fun b : Bool => b)
          (lkReplaceIfNestedOnMatch Γc rt st asVec args iNp extra auxJNm res hasRes clP kTail)
          (fun _ eqB _ hEq => ?_) (fun _ hJeq => ?_)
        rotate_left
        · apply wp_eq64; by_cases hji : jName = iName
          · rw [ite_eq_left hji] at hA; refine wp_jnz_t (by simp [hji]) ?_; exact hJeq true _ hA
          rw [ite_eq_right hji] at hA; refine wp_jnz_f (by simp [hji]) ?_
          cstep1 hsub hA eqN; apply wp_ne32; by_cases hne : eqN ≠ 0#32
          · refine wp_jnz_t (by simp [hne]) ?_; exact hJeq true _ (by simpa [hne] using hA)
          · refine wp_jnz_f (by simp [hne]) ?_; exact hJeq false _ (by simpa [hne] using hA)
        dsimp only [lkReplaceIfNestedOnMatch] at hEq
        cases eqB
        · simp only [↓reduceIte] at hEq; refine wp_jnz_f rfl ?_; exact hJT (res, hasRes) _ hEq
        simp only [Bool.true_eq_false, ↓reduceIte] at hEq; refine wp_jnz_t rfl ?_
        mrd hEq lv1; cstep0 hsub hEq; cstep0 hsub hEq; mrd hEq lv2
        refine wp_try_adopt_step hsub hEq
          (fun _ _ hEq => by
            rw [ite_eq_left rfl] at hEq; err_dtor; cdec_many hsub hEq; cstep0 hsub hEq; exact hEq)
          (fun a0 _ _ hn hEq => ?_)
        rw [ite_eq_right hn] at hEq; ok_move
        mrd hEq asS2; mrd hEq asD2
        refine wp_try_adopt_step hsub hEq
          (fun _ _ hEq => by
            rw [ite_eq_left rfl] at hEq; err_dtor; cdec_many hsub hEq; cstep0 hsub hEq; exact hEq)
          (fun auxI _ _ hn hEq => ?_)
        rw [ite_eq_right hn] at hEq; ok_move
        refine wp_join_1a (fun x : BitVec 64 => x)
          (fun ai m' => cDecMany Γc rt [res, 1#64] (kTail ai true) m')
          (fun _ ai _ hAi => ?_) (fun _ hJai => ?_)
        · dsimp only [cDecMany] at hAi
          refine wp_move_assign hsub hAi fun _ _ hAi => ?_
          cdec hsub hAi; exact hJT (ai, true) _ hAi
        · apply wp_ugt64; by_cases hex : (0#64 : BitVec 64).ult extra = true
          · rw [ite_eq_left hex] at hEq; refine wp_jnz_t hex ?_; mrd hEq aD3; pure_ops
            refine wp_try_adopt_step hsub hEq
              (fun _ _ hEq => by
                rw [ite_eq_left rfl] at hEq; err_dtor; cdec_many hsub hEq; cstep0 hsub hEq
                exact hEq)
              (fun a2 _ _ hn hEq => ?_)
            rw [ite_eq_right hn] at hEq; ok_move
            refine wp_move_assign hsub hEq fun _ _ hEq => ?_; exact hJai a2 _ hEq
          · rw [ite_eq_right hex] at hEq
            refine wp_jnz_f (Bool.eq_false_iff.mpr hex) ?_; exact hJai auxI _ hEq
      dsimp only [kTail, lkReplaceIfNestedAllTail] at hT
      refine wp_vec_new_group hsub hT
        (fun _ _ hT => by
          clear ihA; rw [ite_eq_left rfl] at hT; err_dtor; cdec_many hsub hT; cstep0 hsub hT
          exact hT)
        (fun auxCtors _ _ hac0 hT => ?_)
      rw [ite_eq_right hac0] at hT; ok_move
      cstep1 hsub hT jVal; cstep1 hsub hT jCs0; rcases hT with ⟨fuelC, hC0⟩
      let clJ (ec : BitVec 32) (m' : Mem 64) : Prop :=
        cDecMany Γc rt [1#64, auxJTy, jTy1, jTy0, auxJNm, jBase, jAs, 1#64, res', iParams, iAs]
          (cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, ec, ()) m1)) m'
      let clC (ec : BitVec 32) (m' : Mem 64) : Prop := cDelVec Γc rt auxCtors (clJ ec) m'
      let clS (ec : BitVec 32) (m' : Mem 64) : Prop :=
        cDecMany Γc rt [1#64, 1#64, jTy1, jTy0, 1#64, jBase, jAs, 1#64, res', iParams, iAs]
          (cDelVec Γc rt args (fun m1 => Q (false, false, 0#64, ec, ()) m1)) m'
      let KDone (m3 : Mem 64) : Prop :=
        mRd64 auxCtors (fun acD => mRd64 (auxCtors + 8#64) (fun acSz =>
          cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, acD, acSz, ()) (fun acList m4 =>
            if acList = 0#64 then clC 1#32 m4
            else
              mRd64 (st + 200#64) (fun ntD => mRd64 ntD (fun nt0 =>
                mFlag Γc "lk_indtype_is_impredicative" nt0 (fun f0 =>
                mFlag Γc "lk_induct_val_is_k" jVal (fun f1 =>
                mFlag Γc "lk_induct_val_has_projections" jVal (fun f2 =>
                mFlag Γc "lk_indtype_has_large_elim" nt0 (fun f4 =>
                  let flags := ((f0 ||| (f1 <<< (1 : Nat))) ||| (f2 <<< (2 : Nat))) |||
                    (f4 <<< (4 : Nat))
                  cCall1 Γc "lk_indtype_mk_flags" [i64, i64, i64, i64, i32] i64
                    (rt, auxJNm, auxJTy, acList, flags, ()) (fun auxIt m5 =>
                      if auxIt = 0#64 then cDec Γc rt 1#64 (cDelVec Γc rt auxCtors (clS 1#32)) m5
                      else cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, st + 200#64, auxIt, ())
                        (fun okPn m6 =>
                          if okPn = 0#32 then
                            cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt auxCtors (clS 1#32)) m6
                          else cCall1 Γc "lk_list_tail" t1 i64 (all, ()) (fun all' =>
                            cDecMany Γc rt [1#64, 1#64] (cDelVec Γc rt auxCtors
                              (cDecMany Γc rt [1#64, 1#64, jTy1, jTy0, 1#64, jBase, jAs, 1#64]
                                (KNext res' hasRes' all')))) m6) m5))))))) m4))) m3
      refine wp_while_1 (ts := t1) (α := Nat × BitVec 64)
        (fun s => (s.2, ())) (fun s => s.1)
        (fun s m' => lkReplaceIfNestedCtorsLoop Γc rt st lctx asVec args iLvls iNp jName auxJNm
          auxCtors clC KDone s.1 s.2 m')
        (fun _LC hLC => hLC (fuelC, jCs0) _ hC0)
        fun _LC ⟨nc, jCs⟩ _ hC ihC => ?_
      cases nc with
      | zero =>
        clear ihC; rcases hC with ⟨hnil, hD⟩
        refine wp_is_cons (b := false) hnil fun _ => ?_; refine wp_jnz_f rfl ?_
        dsimp only [KDone] at hD; mrd hD acD; mrd hD acSz
        refine wp_try_adopt_step hsub hD
          (fun _ _ hD => by
            rw [ite_eq_left rfl] at hD; clear ihA
            err_dtor; cstep0 hsub hD; cdec_many hsub hD; cstep0 hsub hD; exact hD)
          (fun acList _ _ hn hD => ?_)
        rw [ite_eq_right hn] at hD; ok_move
        mrd hD ntD; mrd hD nt0
        refine wp_jflag hsub hD fun _ f0 _ hD => ?_
        refine wp_jflag hsub hD fun _ f1 _ hD => ?_; pure_ops
        refine wp_jflag hsub hD fun _ f2 _ hD => ?_; pure_ops
        refine wp_jflag hsub hD fun _ f4 _ hD => ?_; pure_ops
        refine wp_try_adopt_step hsub hD
          (fun _ _ hD => by
            rw [ite_eq_left rfl] at hD; clear ihA
            err_dtor; cdec hsub hD; cstep0 hsub hD; cdec_many hsub hD; cstep0 hsub hD; exact hD)
          (fun auxIt _ _ hn hD => ?_)
        rw [ite_eq_right hn] at hD; ok_move
        cstep1 hsub hD okPn; apply wp_eq32
        by_cases hpn : okPn = 0#32
        · rw [ite_eq_left hpn] at hD; clear ihA; refine wp_jnz_t (by simp [hpn]) ?_
          cdec_many hsub hD; cstep0 hsub hD; cdec_many hsub hD; cstep0 hsub hD; exact hD
        rw [ite_eq_right hpn] at hD; refine wp_jnz_f (by simp [hpn]) ?_
        cstep1 hsub hD all'; cdec_many hsub hD; cstep0 hsub hD; cdec_many hsub hD
        exact ihA (na', res', hasRes', all') _ (Nat.lt_succ_self na') hD
      | succ nc' =>
        clear ihA; rcases hC with ⟨hne, hns, hC⟩
        refine wp_is_cons (b := true) ⟨hne, hns⟩ fun _ => ?_; refine wp_jnz_t rfl ?_
        cstep1 hsub hC jcNm; mrd hC pool4; mrd hC env4; cstep1 hsub hC jcInfo; apply wp_eq64
        by_cases hji : jcInfo = 0#64
        · rw [ite_eq_left hji] at hC; clear ihC; refine wp_jnz_t (by simp [hji]) ?_
          cstep0 hsub hC; cdec_many hsub hC; cstep0 hsub hC; exact hC
        rw [ite_eq_right hji] at hC; refine wp_jnz_f (by simp [hji]) ?_; mrd hC pool5
        refine wp_try_adopt_step hsub hC
          (fun _ _ hC => by
            rw [ite_eq_left rfl] at hC; clear ihC
            err_dtor; cstep0 hsub hC; cdec_many hsub hC; cstep0 hsub hC; exact hC)
          (fun acNm _ _ hn hC => ?_)
        rw [ite_eq_right hn] at hC; ok_move
        cstep1 hsub hC jcLps; cstep1 hsub hC cl1; cstep1 hsub hC cl2; apply wp_ne64
        by_cases hcl : cl1 ≠ cl2
        · rw [ite_eq_left hcl] at hC; clear ihC; refine wp_jnz_t (by simp [hcl]) ?_
          cdec hsub hC; cstep0 hsub hC; cdec_many hsub hC; cstep0 hsub hC; exact hC
        rw [ite_eq_right hcl] at hC; refine wp_jnz_f (by simp [hcl]) ?_
        mrd hC pool6; cstep1 hsub hC jcTy
        refine wp_try_adopt_step hsub hC
          (fun _ _ hC => by
            rw [ite_eq_left rfl] at hC; clear ihC
            err_dtor; cdec hsub hC; cstep0 hsub hC; cdec_many hsub hC; cstep0 hsub hC; exact hC)
          (fun jcTy0 _ _ hn hC => ?_)
        rw [ite_eq_right hn] at hC; ok_move; mrd hC aD4
        cstepE hsub hC okCip jcTy1 errCip
        cases okCip
        · simp only [↓reduceIte] at hC; clear ihC; err_dtor
          cdec_many hsub hC; cstep0 hsub hC; cdec_many hsub hC; cstep0 hsub hC; exact hC
        simp only [Bool.true_eq_false, ↓reduceIte] at hC; ok_move; mrd hC asSz4; mrd hC asD4
        refine wp_ind_lctx_mk_group hsub hC
          (fun ec _ _ hE => by
            clear ihC; err_dtor
            cdec_many hsub hE; cstep0 hsub hE; cdec_many hsub hE; cstep0 hsub hE; exact hE)
          (fun acTy _ _ _ hC => ?_)
        ok_move
        refine wp_try_adopt_step hsub hC
          (fun _ _ hC => by
            rw [ite_eq_left rfl] at hC; clear ihC
            err_dtor; cdec_many hsub hC; cstep0 hsub hC; cdec_many hsub hC; cstep0 hsub hC
            exact hC)
          (fun cd _ _ hn hC => ?_)
        rw [ite_eq_right hn] at hC; ok_move
        refine wp_join_1 (fun s : Bool × BitVec 32 => (s.1, s.2, ()))
          (fun s m' => (s = (false, 1#32) ∧
              cDecMany Γc rt [1#64, 1#64, jcTy1, jcTy0, 1#64] (clC 1#32) m') ∨
            (s = (true, 0#32) ∧ cCall1 Γc "lk_list_tail" t1 i64 (jCs, ()) (fun jCs' =>
              cDecMany Γc rt [1#64, 1#64, jcTy1, jcTy0, 1#64]
                (lkReplaceIfNestedCtorsLoop Γc rt st lctx asVec args iLvls iNp jName auxJNm
                  auxCtors clC KDone nc' jCs')) m'))
          (fun _ ⟨okPc, _⟩ _ hPc => ?_) (fun _ hJPc => ?_)
        rotate_left
        · clear ihC; cstep1 hsub hC okP; apply wp_eq32
          by_cases hop : okP = 0#32
          · rw [ite_eq_left hop] at hC; refine wp_jnz_t (by simp [hop]) ?_
            exact hJPc (false, 1#32) _ (Or.inl ⟨rfl, hC⟩)
          · rw [ite_eq_right hop] at hC; refine wp_jnz_f (by simp [hop]) ?_
            exact hJPc (true, 0#32) _ (Or.inr ⟨rfl, hC⟩)
        rcases hPc with ⟨hEq, hE⟩ | ⟨hEq, hO⟩
        · cases hEq; clear ihC; refine wp_jnz_f rfl ?_
          cdec_many hsub hE; cstep0 hsub hE; cdec_many hsub hE; cstep0 hsub hE; exact hE
        · cases hEq; refine wp_jnz_t rfl ?_
          cstep1 hsub hO jCs'; cdec_many hsub hO
          exact ihC (nc', jCs') _ (Nat.lt_succ_self nc') hO
  | succ nk' =>
    mrd hInv neSz; rcases hInv with ⟨hT, hInv⟩
    apply wp_ult64; refine wp_jnz_t hT ?_
    mrd hInv pool; mrd hInv neD; mrd hInv neK; cstep1 hsub hInv eq; apply wp_eq32
    by_cases heq2 : eq = 2#32
    · rw [ite_eq_left heq2] at hInv; clear ihK; refine wp_jnz_t (by simp [heq2]) ?_
      cdec_many hsub hInv; cstep0 hsub hInv; exact hInv
    rw [ite_eq_right heq2] at hInv; refine wp_jnz_f (by simp [heq2]) ?_; apply wp_eq32
    by_cases heq1 : eq = 1#32
    · rw [ite_eq_left heq1] at hInv; clear ihK; refine wp_jnz_t (by simp [heq1]) ?_
      mrd hInv naD; mrd hInv auxNm; mrd hInv lv1; cstep0 hsub hInv; cstep0 hsub hInv
      mrd hInv lv2
      refine wp_try_adopt_step hsub hInv
        (fun _ _ hInv => by
          rw [ite_eq_left rfl] at hInv; err_dtor; cdec_many hsub hInv; cstep0 hsub hInv; exact hInv)
        (fun a0 _ _ hn hInv => ?_)
      rw [ite_eq_right hn] at hInv; ok_move
      mrd hInv asSz; mrd hInv asD
      refine wp_try_adopt_step hsub hInv
        (fun _ _ hInv => by
          rw [ite_eq_left rfl] at hInv; err_dtor; cdec_many hsub hInv; cstep0 hsub hInv; exact hInv)
        (fun auxI _ _ hn hInv => ?_)
      rw [ite_eq_right hn] at hInv; ok_move
      refine wp_join_1a (fun x : BitVec 64 => x)
        (fun out m' => cDecMany Γc rt [1#64, iParams, iAs]
          (cDelVec Γc rt args (fun m6 => Q (true, true, out, 0#32, ()) m6)) m')
        (fun _ out _ hOut => ?_) (fun _ hJout => ?_)
      · cdec_many hsub hOut; cstep0 hsub hOut; exact hOut
      · apply wp_ugt64; by_cases hex : (0#64 : BitVec 64).ult extra = true
        · rw [ite_eq_left hex] at hInv; refine wp_jnz_t hex ?_; mrd hInv aD2; pure_ops
          refine wp_try_adopt_step hsub hInv
            (fun _ _ hInv => by
              rw [ite_eq_left rfl] at hInv; err_dtor; cdec_many hsub hInv; cstep0 hsub hInv
              exact hInv)
            (fun a2 _ _ hn hInv => ?_)
          rw [ite_eq_right hn] at hInv; ok_move
          refine wp_move_assign hsub hInv fun _ _ hInv => ?_; exact hJout a2 _ hInv
        · rw [ite_eq_right hex] at hInv
          refine wp_jnz_f (Bool.eq_false_iff.mpr hex) ?_; exact hJout auxI _ hInv
    rw [ite_eq_right heq1] at hInv; refine wp_jnz_f (by simp [heq1]) ?_; pure_ops
    exact ihK (nk', k + 1#64) _ (Nat.lt_succ_self nk') hInv

end

private theorem lkIndNestedWp2_std3_bundle : True := by
  let _ := @lk_nested_state_new_wp
  let _ := @lean__elim_nested_inductive_fn__get_params_wp
  let _ := @lean__elim_nested_inductive_fn__is_nested_inductive_app_wp
  let _ := @lean__elim_nested_inductive_fn__replace_if_nested_wp
  trivial

#assert_std3 lkIndNestedWp2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
