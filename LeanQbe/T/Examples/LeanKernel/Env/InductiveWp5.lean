/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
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
# Wave 4e `Env/Inductive` Remaining `c0++1` Loop-WP Closure Part 1 (`Env/InductiveWp5`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc V2.10 WP proofs covering the first `10` of `16` remaining uncertified
`Env/Inductive.lean` `c0++1` functions:
1. `lk_ind_state_new`,
2. `lean__add_inductive_fn__is_valid_ind_app_i`,
3. `lean__add_inductive_fn__get_I_indices`,
4. `lean__add_inductive_fn__is_rec_argument`,
5. `lean__add_inductive_fn__declare_inductive_types_as_axioms`,
6. `lean__add_inductive_fn__declare_inductive_types`,
7. `lean__add_inductive_fn__declare_constructors`,
8. `lean__add_inductive_fn__check_inductive_types`,
9. `lk_ind_has_ind_occ` (`find_tpl` worklist DFS),
10. `lean__check_uniform_ind_occs` (`for_each_offset_tpl` worklist DFS).

Also exports reusable `EnvSub`/`cCall`/`mRd*`/`mWr*` and sequential `envBind`/`envFold`
`ModuleOkRoInd` composition lemmas consumed by `Env/InductiveWp6.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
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
    throwError "Env.InductiveWp5 leaked forbidden imports: {bad.toList}"

public section

/-! ## 1. Compositional Exit-Free CPS, Memory, & Sequential `ModuleOkRoInd` Combinators -/

/-- Environment refinement (`Γ₁ ≤ Γ₂`). -/
@[expose] def EnvSub (Γ₁ Γ₂ : Env) : Prop :=
  ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X

/-- Postcondition/exit monotonicity of an environment `Γ`. -/
@[expose] def EnvMono (Γ : Env) : Prop :=
  ∀ f as bs xs m Q1 Q2 X1 X2,
    (∀ r m', Q1 r m' → Q2 r m') → (∀ s a r m', X1 s a r m' → X2 s a r m') →
    Γ f as bs xs m Q1 X1 → Γ f as bs xs m Q2 X2

/-- Automatically monotonic, exit-free (`XPost := False`) CPS call combinator against `Γc`. -/
@[expose] def cCall (Γc : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (k : Post bs) (m : Mem 64) : Prop :=
  ∃ Q' : Post bs, Γc f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → k r m'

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

/-- Read-only typed cell access at `a` (opaque to `splitNew`). -/
@[expose] def mRd (t : Ty) (a : BitVec 64) (k : Val t → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : Val t) (R : Mem 64 → Prop), (cell (t := t) a v ⋆ R) m ∧ k v m

/-- Overwrite typed cell at `a` with `v` (opaque to `splitNew`). -/
@[expose] def mWr (t : Ty) (a : BitVec 64) (v : Val t) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : Val t) (R : Mem 64 → Prop),
    (cell (t := t) a old ⋆ R) m ∧ ∀ m', (cell (t := t) a v ⋆ R) m' → k m'

/-- Guarded 64-bit cell read (`p v ∧ k m`, opaque to `splitNew`). -/
@[expose] def mGuard64 (a : BitVec 64) (p : BitVec 64 → Prop) (k : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 a v ⋆ R) m ∧ p v ∧ k m

/-- Existential fuel wrapper opaque to `splitNew`. -/
@[expose] def mFuel (P : Nat → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ n : Nat, P n m

abbrev mRd64 := mRd i64
abbrev mRd32 := mRd i32
abbrev mRd8 := mRd i8
abbrev mWr64 := mWr i64
abbrev mWr32 := mWr i32
abbrev mWr8 := mWr i8

abbrev t1 : List Ty := [i64]
abbrev t2 : List Ty := [i64, i64]
abbrev t3 : List Ty := [i64, i64, i64]
abbrev t4 : List Ty := [i64, i64, i64, i64]
abbrev t5 : List Ty := [i64, i64, i64, i64, i64]
abbrev t6 : List Ty := [i64, i64, i64, i64, i64, i64]
abbrev tExpV : List Ty := [.bool, i32]
abbrev tExpB : List Ty := [.bool, .bool, i32]
abbrev tExpE : List Ty := [.bool, i64, i32]
abbrev tExpOE : List Ty := [.bool, .bool, i64, i32]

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

/-- `ScopedLctxCtx` entry (`saved_head = lctx->head`, `saved_num = lctx->num_indices`, `inc`). -/
@[expose] def mScopedLctxEnter (Γc : Env) (lctx : BitVec 64)
    (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 lctx (fun sh => mRd64 (lctx + 8#64) (fun sn => cInc Γc sh (k sh sn)))

/-- `ScopedLctxCtx` destructor (`cur = lctx->head`, restore `saved_head`/`saved_num`, `dec cur`). -/
@[expose] def mScopedLctxExit (Γc : Env) (rt lctx sh sn : BitVec 64)
    (k : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 lctx (fun cur => mWr64 lctx sh (mWr64 (lctx + 8#64) sn (cDec Γc rt cur k)))

theorem wp_cCall {Γ Γc : Env} (hsub : EnvSub Γc Γ) {as bs rs : List Ty} {hint : InlineHint}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs}
    (hpre : cCall Γc f as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m := by
  rcases hpre with ⟨Q0, hΓc, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hsub f as bs (vals args) m Q0 _ hΓc,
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
      · next heq =>
        have hm := List.mem_map_of_mem (f := fun x : EnvStep => x.fn.name) ht
        rw [heq.1] at hm; exact hnd'.1 hm
      · exact hemp t (List.mem_cons_of_mem _ ht) xs m Q X h
    have hm1 := envBind_mono hm₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)
    have ih := envFold_ok ro Ψ ss _ hm1 hnd'.2 hemp1 hrestOk
    have hsubAll : EnvSub Γ₀ (envFold Γ₀ (s :: ss)) := envSub_trans hsub1 ih.1
    refine ⟨hsubAll, fun t ht xs m Q X hpre => ?_⟩
    rcases List.mem_cons.mp ht with hts | ht'
    · subst t
      change envFold (envBind Γ₀ s.fn.name s.fn.as s.fn.rs (s.mkSpec Γ₀)) ss
        s.fn.name s.fn.as s.fn.rs xs m Q X at hpre
      rw [envFold_notin _ ss s.fn.name s.fn.as s.fn.rs hnd'.1] at hpre
      dsimp only [envBind] at hpre; simp only [and_self, ↓reduceDIte] at hpre
      exact wpRoInd_of_specMonoWrap (hsOk _ hsubAll (envFold_mono hm₀ (s :: ss))) xs m Q X hpre
    · exact ih.2 t ht' xs m Q X hpre

end

private theorem apply_mRd {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {a : BitVec 64} {k : Val t → Mem 64 → Prop} {m : Mem 64}
    (hs : mRd t a k m)
    (h : ∀ (v : Val t) (R : Mem 64 → Prop), (cell (t := t) a v ⋆ R) m → k v m → wp Γ Q X e m) :
    wp Γ Q X e m := by rcases hs with ⟨v, R, hm, hk⟩; exact h v R hm hk

private theorem apply_mGuard {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {a : BitVec 64} {p : BitVec 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hs : mGuard64 a p k m)
    (h : ∀ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 a v ⋆ R) m → p v → k m → wp Γ Q X e m) :
    wp Γ Q X e m := by rcases hs with ⟨v, R, hm, hp, hk⟩; exact h v R hm hp hk

private theorem apply_mWr1 {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {a : BitVec 64} {v : Val t} {k : Mem 64 → Prop} {m : Mem 64}
    (hs : mWr t a v k m)
    (h : ∀ (old : Val t) (R : Mem 64 → Prop), (cell (t := t) a old ⋆ R) m →
      (∀ m', (cell (t := t) a v ⋆ R) m' → k m') → wp Γ Q X e m) :
    wp Γ Q X e m := by rcases hs with ⟨old, R, hm, hk⟩; exact h old R hm hk

private theorem apply_mWr2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {P K : Mem 64 → Prop} {m' : Mem 64}
    (hm' : P m') (hk : ∀ m'', P m'' → K m'') (h : K m' → wp Γ Q X e m') :
    wp Γ Q X e m' := h (hk m' hm')

local macro "gmrd" hs:ident v:ident : grind =>
  `(grind| (fsteps_nogrp;
            (ftactic => (refine apply_mRd $hs ?_; clear $hs; rintro $v _ hm0 $hs));
            fstep using hm0;
            (ftactic => try clear hm0)))

local macro "gmguard" hs:ident : grind =>
  `(grind| (fsteps_nogrp;
            (ftactic => (refine apply_mGuard $hs ?_; clear $hs; rintro _ _ hm0 hgp $hs));
            fstep using hm0;
            (ftactic => try clear hm0);
            fsteps_nogrp))

local macro "gmwr" hs:ident : grind =>
  `(grind| (fsteps_nogrp;
            (ftactic => (refine apply_mWr1 $hs ?_; clear $hs; rintro _ _ hm0 hk0));
            fstep using hm0;
            (ftactic => (rename_i hm1; refine apply_mWr2 hm1 hk0 ?_; clear hm1 hm0 hk0;
                         rintro $hs))))

local macro "gcstep1" hsub:ident hs:ident v:ident : grind =>
  `(grind| (fsteps_nogrp;
            (ftactic => (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))))

local macro "gcstep0" hsub:ident hs:ident : grind =>
  `(grind| (fsteps_nogrp;
            (ftactic => (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))))

local macro "gcdec" hsub:ident hs:ident : grind =>
  `(grind| (fsteps_nogrp;
            (ftactic => (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))))

local macro "cstep1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cstep0" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdec" hsub:ident hs:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

private theorem wp_unroll_acyc {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ (J : Cont ts),
      (∀ xs m', wp Γ Q X (Blocks.get body .here xs) m' → J xs m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => body) entry) m :=
  wp_unroll_group h

private theorem wp_mRd {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a : Arg Val i64} {k : Val t → Mem 64 → Prop} {e : Val t → Expr Val Cont rs} {m : Mem 64}
    (hb : t.bytes ≤ 2 ^ 64) (hs : mRd t a.val k m) (h : ∀ v, k v m → wp Γ Q X (e v) m) :
    wp Γ Q X (.load t a e) m := by
  rcases hs with ⟨v, R, hm, hk⟩; exact wp_load_cell hb hm (h v hk)

private theorem wp_mGuard {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {a : Arg Val i64} {p : BitVec 64 → Prop} {k : Mem 64 → Prop}
    {e : BitVec 64 → Expr Val Cont rs} {m : Mem 64}
    (hs : mGuard64 a.val p k m) (h : ∀ v, p v → k m → wp Γ Q X (e v) m) :
    wp Γ Q X (.load i64 a e) m := by
  rcases hs with ⟨v, R, hm, hp, hk⟩; exact wp_load_cell64 hm (h v hp hk)

private theorem wp_mWr {t : Ty} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {v : Arg Val t} {a : Arg Val i64} {k : Mem 64 → Prop} {e : Expr Val Cont rs} {m : Mem 64}
    (hb : t.bytes ≤ 2 ^ 64) (hs : mWr t a.val v.val k m) (h : ∀ m', k m' → wp Γ Q X e m') :
    wp Γ Q X (.store v a e) m := by
  rcases hs with ⟨old, R, hm, hk⟩; exact wp_store_cell hb hm fun m' hm' => h m' (hk m' hm')

local macro "mrd" hs:ident v:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_mRd (by decide) $hs ?_; clear $hs; rintro $v $hs))

local macro "mguard" hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_mGuard $hs ?_; clear $hs; rintro _ hgp $hs;
             simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at hgp;
             fguard; fsteps_straight))

local macro "mwr" hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_mWr (by decide) $hs ?_; clear $hs; rintro _ $hs))

local macro "cs1" hsub:ident hs:ident v:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$v, ⟨⟩⟩ _ $hs))

local macro "cs0" hsub:ident hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨⟩ _ $hs))

local macro "cdc" hsub:ident hs:ident : tactic =>
  `(tactic| (fsteps_straight; refine wp_cCall $hsub $hs ?_; clear $hs; rintro _ _ $hs))

local macro "cret" : tactic =>
  `(tactic| (fsteps_straight; assumption))

local macro "fg" : tactic =>
  `(tactic| (fsteps_straight;
             repeat (refine wp_unroll_acyc ?_; intro _ _; fsteps_straight);
             fguard;
             repeat (first | fsteps_straight! | (refine wp_unroll_acyc ?_; intro _ _))))

local macro "fgn" : tactic =>
  `(tactic| (fsteps_straight;
             try (refine wp_unroll_acyc ?_; intro _ _; fsteps_straight);
             fguard; fsteps_straight))

local macro "fga" : tactic =>
  `(tactic| repeat (first | fsteps_straight! | (refine wp_unroll_acyc ?_; intro _ _) | fguard))

local macro "fg_close" : tactic =>
  `(tactic| (fga; assumption))

local macro "cstepE" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepB" hsub:ident hs:ident ok:ident v:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $v, $err, ⟨⟩⟩ _ $hs))

local macro "cstepV" hsub:ident hs:ident ok:ident err:ident : tactic =>
  `(tactic| (refine wp_cCall $hsub $hs ?_; clear $hs; rintro ⟨$ok, $err, ⟨⟩⟩ _ $hs))

local macro "cnot" h:ident : tactic =>
  `(tactic| (have := Decidable.of_not_not $h; subst this))

private theorem bv64_and1_ne_of_scalar5 {x : BitVec 64} (h : isTaggedScalar x = true) :
    x &&& 1#64 ≠ 0#64 := by
  intro he; simp [isTaggedScalar, he] at h

private theorem bv64_and1_eq_of_not_scalar5 {x : BitVec 64} (h : isTaggedScalar x = false) :
    x &&& 1#64 = 0#64 :=
  Classical.byContradiction fun hne => by simp [isTaggedScalar, hne] at h

private theorem scopedLctxExit_wp {Γ Γc : Env} (hsub : EnvSub Γc Γ) {rs : List Ty}
    {rt lctx sh sn : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hs : mScopedLctxExit Γc rt lctx sh sn (fun m' => ∀ r, wp Γ Q X (k r) m') m) :
    wp Γ Q X
      (.load i64 (.var lctx) fun cur =>
        .store (t := i64) (.var sh) (.var lctx)
          (.let_ (Op.mk (.add i64) (.var lctx, .imm 8#64, ())) fun p8 =>
            .store (t := i64) (.var sn) (.var p8.1)
              (.call "lk_dec" (as := t2) (bs := [i32]) (.var rt, .var cur, ()) k))) m := by
  sym => gmrd hs cur; gmwr hs; gmwr hs; ftactic => exact wp_cCall hsub hs fun r _ hk => hk r

/-! ## 2. `lk_ind_state_new` (`Inductive.lean:1136-1206`) -/

public section

/-- Loop pushing `bd.induct_types()` into `st->ind_types` during `lk_ind_state_new`. -/
@[expose] def lkIndStateNewTypesLoop (Γc : Env) (rt st : BitVec 64)
    (Q : Post [i64]) (K : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, ts, m => (ts = 0#64 ∨ isTaggedScalar ts = true) ∧ K m
  | n + 1, ts, m =>
    ts ≠ 0#64 ∧ isTaggedScalar ts = false ∧
    cCall1 Γc "lk_list_head" t1 i64 (ts, ()) (fun hd =>
    cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32 (rt, st + 168#64, hd, ()) (fun ok m1 =>
      if ok = 0#32 then
        cCall0 Γc "lk_ind_state_destroy" [i64, i32] (st, 0#32, ()) (fun m2 => Q (0#64, ()) m2) m1
      else
        cCall1 Γc "lk_list_tail" t1 i64 (ts, ())
          (fun nxt m2 => lkIndStateNewTypesLoop Γc rt st Q K n nxt m2) m1)) m

/-- Zero-initialization loop for `nindices`/`m_has_projs`/`m_has_eta` in `lk_ind_state_new`. -/
@[expose] def lkIndStateNewZeroLoop (st : BitVec 64) (K : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => mGuard64 (st + 176#64) (fun sz => i.ult sz = false) K m
  | n + 1, i, m =>
    mGuard64 (st + 176#64) (fun sz => i.ult sz = true)
      (mRd64 (st + 144#64) fun ni =>
        mWr64 (ni + i * 8#64) 0#64 <|
          mRd64 (st + 272#64) fun hp =>
            mWr8 (hp + i) 0#8 <|
              mRd64 (st + 280#64) fun he =>
                mWr8 (he + i) 0#8 (lkIndStateNewZeroLoop st K n (i + 1#64))) m

/-- Post-`ind_types` tail of `lk_ind_state_new` (allocating & zeroing `nindices`/`projs`/`eta`). -/
@[expose] def lkIndStateNewTail (Γc : Env) (rt st : BitVec 64) (Q : Post [i64]) (m : Mem 64) :
    Prop :=
  mRd64 (st + 176#64) (fun sz m1 =>
    if sz = 0#64 then Q (st, ()) m1
    else
      mRd64 (st + 176#64) (fun sz1 =>
      cMalloc Γc rt (sz1 <<< (3 : Nat)) (fun nraw =>
      mRd64 (st + 176#64) (fun sz2 =>
      cMalloc Γc rt sz2 (fun praw =>
      mRd64 (st + 176#64) (fun sz3 =>
      cMalloc Γc rt sz3 (fun eraw =>
      mWr64 (st + 144#64) nraw (mWr64 (st + 272#64) praw (mWr64 (st + 280#64) eraw fun m2 =>
        if nraw = 0#64 ∨ praw = 0#64 ∨ eraw = 0#64 then
          cCall0 Γc "lk_ind_state_destroy" [i64, i32] (st, 0#32, ()) (fun m3 => Q (0#64, ()) m3) m2
        else ∃ fuel : Nat, lkIndStateNewZeroLoop st (fun m3 => Q (st, ()) m3) fuel 0#64 m2))))))))
      m1) m

/-- Body of `lk_ind_state_new` after `safety` is chosen. -/
@[expose] def lkIndStateNewAfterSaf (Γc : Env) (rt decl nnested st : BitVec 64)
    (saf : BitVec 32) (Q : Post [i64]) : Mem 64 → Prop :=
  mWr32 (st + 92#64) saf <| mWr64 (st + 96#64) nnested <| mWr64 (st + 104#64) 1#64 <|
  mWr64 (st + 112#64) 1#64 <| mWr32 (st + 120#64) 0#32 <| mWr32 (st + 264#64) 0#32 <|
  mWr32 (st + 268#64) 0#32 <| mWr32 (st + 124#64) 0#32 <| mWr64 (st + 128#64) 1#64 <|
  mWr64 (st + 136#64) 1#64 <| mWr64 (st + 144#64) 0#64 <| mWr64 (st + 272#64) 0#64 <|
  mWr64 (st + 280#64) 0#64 <| mWr64 (st + 152#64) 0#64 <| mWr64 (st + 160#64) 0#64 <|
  cCall0 Γc "lk_ind_objvec_init" t1 (st + 168#64, ()) <|
  cCall0 Γc "lk_ind_objvec_init" t1 (st + 192#64, ()) <|
  cCall0 Γc "lk_ind_objvec_init" t1 (st + 216#64, ()) <|
  cCall0 Γc "lk_ind_objvec_init" t1 (st + 240#64, ()) <|
  cCall1 Γc "lk_ind_mk_ind_fresh_name" t1 i64 (rt, ()) fun pfx m1 =>
    if pfx = 0#64 then
      cCall0 Γc "lk_ind_state_destroy" [i64, i32] (st, 0#32, ()) (fun m2 => Q (0#64, ()) m2) m1
    else
      cCall0 Γc "lk_ngen_init" t2 (st + 32#64, pfx, ())
        (cDec Γc rt pfx <|
          cCall1 Γc "lk_decl_induct_types" t1 i64 (decl, ()) fun ts0 m2 =>
            ∃ fuelT : Nat,
              lkIndStateNewTypesLoop Γc rt st Q (lkIndStateNewTail Γc rt st Q) fuelT ts0 m2) m1

/-- Body of `lk_ind_state_new` after `is_unsafe` is chosen. -/
@[expose] def lkIndStateNewAfterIsU (Γc : Env) (rt decl nnested st : BitVec 64)
    (isU : BitVec 32) (Q : Post [i64]) : Mem 64 → Prop :=
  mWr32 (st + 88#64) isU <| mRd32 (st + 88#64) fun uVal =>
    lkIndStateNewAfterSaf Γc rt decl nnested st (if uVal ≠ 0#32 then 0#32 else 1#32) Q

/-- Exact exit-free WP contract for `lk_ind_state_new(rt, pool, env, decl, nnested, ops)`. -/
@[expose] def lkIndStateNewSpec (Γc : Env) : Spec t6 [i64] :=
  fun (rt, pool, env, decl, nnested, ops, ()) m Q _ =>
    cMalloc Γc rt 288#64 (fun st m0 =>
      if st = 0#64 then Q (0#64, ()) m0
      else
        (mWr64 st rt <| mWr64 (st + 8#64) pool <| mWr64 (st + 16#64) env <|
        mWr64 (st + 24#64) ops <| mWr64 (st + 32#64) 1#64 <| mWr64 (st + 40#64) 0#64 <|
        cCall0 Γc "lk_lctx_init" t2 (st + 48#64, pool, ()) <|
        cCall1 Γc "lk_decl_induct_lparams" t1 i64 (decl, ()) fun lps =>
        mWr64 (st + 72#64) lps <|
        cCall1 Γc "lk_decl_induct_nparams" t1 i64 (decl, ()) fun npRaw =>
        cCall1 Γc "lk_unbox" t1 i64 (npRaw, ()) fun np =>
        mWr64 (st + 80#64) np <|
        cCall1 Γc "lk_decl_is_unsafe_induct" t1 i32 (decl, ()) fun iu =>
          lkIndStateNewAfterIsU Γc rt decl nnested st (if iu ≠ 0#32 then 1#32 else 0#32) Q) m0) m

theorem lk_ind_state_new_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkIndStateNewSpec Γc xs m Q X →
      Func.wp Γ lk_ind_state_new.body xs m Q X := by
  dsimp [lk_ind_state_new]; rintro ⟨rt, pool, env, decl, nnested, ops, ⟨⟩⟩ m Q X hs
  unfold Func.wp lk_ind_state_new_body; dsimp only [lkIndStateNewSpec] at hs
  cstep1 hsub hs st
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at hs; subst hst; sym => fsteps
  rw [ite_eq_right hst] at hs
  sym =>
    fsteps_nogrp; gmwr hs; gmwr hs; gmwr hs; gmwr hs; gmwr hs; gmwr hs
    gcstep0 hsub hs; gcstep1 hsub hs lps; gmwr hs
    gcstep1 hsub hs npRaw; gcstep1 hsub hs np; gmwr hs
    ftactic =>
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun isU m0 => lkIndStateNewAfterIsU Γc rt decl nnested st isU Q m0)
        (fun _J1 isU m0 h1 => ?_) (fun J1 hJ1 => ?_)
      · dsimp only [lkIndStateNewAfterIsU] at h1
        sym =>
          gmwr h1
          ftactic =>
            refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
              (fun saf m1 => lkIndStateNewAfterSaf Γc rt decl nnested st saf Q m1)
              (fun _J2 saf m1 h2 => ?_) (fun J2 hJ2 => ?_)
            · dsimp only [lkIndStateNewAfterSaf] at h2
              sym =>
                gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2
                gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2; gmwr h2
                gcstep0 hsub h2; gcstep0 hsub h2; gcstep0 hsub h2; gcstep0 hsub h2
                gcstep1 hsub h2 pfx
                ftactic =>
                  by_cases hp : pfx = 0#64
                  · rw [ite_eq_left hp] at h2; subst hp; sym => fsteps; ftactic =>
                      cstep0 hsub h2; sym => fsteps
                  rw [ite_eq_right hp] at h2; sym => fsteps_nogrp; ftactic =>
                    cstep0 hsub h2; cdec hsub h2; cstep1 hsub h2 ts0
                    rcases h2 with ⟨fuelT, hLoopT⟩
                    refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                      (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                      (fun s m3 => lkIndStateNewTypesLoop Γc rt st Q (lkIndStateNewTail Γc rt st Q)
                        s.1 s.2 m3)
                      emp (fun _L hL => hL (fuelT, ts0) _ trivial (by simpa [sep_emp] using hLoopT))
                      fun _L ⟨nf, ts⟩ m3 _ hInv ih => ?_
                    rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
                    cases nf with
                    | zero =>
                      rcases hInv with ⟨hnil, hTail⟩; clear ih
                      refine wp_join_state1 (α := Unit) (t := .bool) (fun _ => false)
                        (fun _ m4 => lkIndStateNewTail Γc rt st Q m4)
                        (fun _J _ m4 hT => ?_) (fun J hJ => ?_)
                      · dsimp only [Blocks.get, lkIndStateNewTail] at hT ⊢
                        sym =>
                          fsteps; gmrd hT sz
                          ftactic =>
                            by_cases hsz : sz = 0#64
                            · rw [ite_eq_left hsz] at hT; subst hsz; sym => fsteps
                            rw [ite_eq_right hsz] at hT
                            have hpos : (0#64 : BitVec 64).ult sz = true := by
                              simp [BitVec.ult]
                              have : sz.toNat ≠ 0 := fun hz => hsz (BitVec.eq_of_toNat_eq hz)
                              omega
                            sym =>
                              fsteps_nogrp; gmrd hT sz1; gcstep1 hsub hT nraw
                              gmrd hT sz2; gcstep1 hsub hT praw
                              gmrd hT sz3; gcstep1 hsub hT eraw
                              gmwr hT; gmwr hT; gmwr hT
                              ftactic =>
                                by_cases hoom : nraw = 0#64 ∨ praw = 0#64 ∨ eraw = 0#64
                                · rw [ite_eq_left hoom] at hT
                                  rcases hoom with rfl | rfl | rfl
                                  · sym => fsteps; ftactic => cstep0 hsub hT; sym => fsteps
                                  · by_cases hn0 : nraw = 0#64
                                    · subst hn0; sym => fsteps; ftactic =>
                                        cstep0 hsub hT; sym => fsteps
                                    · sym => fsteps; ftactic => cstep0 hsub hT; sym => fsteps
                                  · by_cases hn0 : nraw = 0#64
                                    · subst hn0; sym => fsteps; ftactic =>
                                        cstep0 hsub hT; sym => fsteps
                                    · by_cases hp0 : praw = 0#64
                                      · subst hp0; sym => fsteps; ftactic =>
                                          cstep0 hsub hT; sym => fsteps
                                      · sym => fsteps; ftactic => cstep0 hsub hT; sym => fsteps
                                rw [ite_eq_right hoom] at hT
                                have hn0 : nraw ≠ 0#64 := fun h => hoom (Or.inl h)
                                have hp0 : praw ≠ 0#64 := fun h => hoom (Or.inr (Or.inl h))
                                have he0 : eraw ≠ 0#64 := fun h => hoom (Or.inr (Or.inr h))
                                rcases hT with ⟨fz, hZ0⟩
                                refine wp_join_state0 (α := Unit) (fun _ _ => False)
                                  (fun _Jz _ _ hf => hf.elim) (fun Jz _ => ?_)
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                                    (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                                    (fun s m6 => lkIndStateNewZeroLoop st
                                      (fun m7 => Q (st, ()) m7) s.1 s.2 m6)
                                    emp (fun _LZ hLZ => hLZ (fz, 0#64) _ trivial
                                      (by simpa [sep_emp] using hZ0))
                                    fun _LZ ⟨kz, iz⟩ m6 _ hIz ihZ => ?_
                                  rw [sep_emp] at hIz; dsimp only [Blocks.get] at hIz ⊢
                                  cases kz with
                                  | zero =>
                                    clear ihZ; dsimp only [lkIndStateNewZeroLoop] at hIz
                                    sym => gmguard hIz
                                  | succ kz' =>
                                    dsimp only [lkIndStateNewZeroLoop] at hIz
                                    sym =>
                                      gmguard hIz; gmrd hIz ni; gmwr hIz
                                      gmrd hIz hpv; gmwr hIz; gmrd hIz hev; gmwr hIz
                                      ftactic =>
                                        exact ihZ (kz', iz + 1#64) _ (Nat.lt_succ_self kz')
                                          trivial (by rw [sep_emp]; exact hIz)
                      · rcases hnil with rfl | hsc
                        · have := hJ () _ hTail; clear hJ; sym => fsteps
                        · have hand := bv64_and1_ne_of_scalar5 hsc
                          have := hJ () _ hTail; clear hJ; sym => fsteps
                    | succ nf' =>
                      rcases hInv with ⟨htsNe, htsNs, hInv⟩
                      have hand0 := bv64_and1_eq_of_not_scalar5 htsNs
                      sym => fsteps; ftactic =>
                        cstep1 hsub hInv hd; cstep1 hsub hInv okP
                        by_cases hok : okP = 0#32
                        · rw [ite_eq_left hok] at hInv; subst hok; clear ih
                          sym => fsteps; ftactic => cstep0 hsub hInv; sym => fsteps
                        rw [ite_eq_right hok] at hInv; sym => fsteps; ftactic =>
                          cstep1 hsub hInv nxt
                          exact ih (nf', nxt) _ (Nat.lt_succ_self nf') trivial
                            (by rw [sep_emp]; exact hInv)
            · dsimp only [mRd32, mRd] at h1; rcases h1 with ⟨uVal, _, hm, h1⟩
              by_cases huv : uVal ≠ 0#32
              · rw [ite_eq_left huv] at h1; have := hJ2 0#32 _ h1; clear hJ2
                sym => fsteps
              · rw [ite_eq_right huv] at h1; cnot huv; have := hJ2 1#32 _ h1; clear hJ2
                sym => fsteps
      · cstep1 hsub hs iu
        by_cases hiu : iu ≠ 0#32
        · rw [ite_eq_left hiu] at hs; have := hJ1 1#32 _ hs; clear hJ1; sym => fsteps
        · rw [ite_eq_right hiu] at hs; cnot hiu; have := hJ1 0#32 _ hs; clear hJ1; sym => fsteps

/-! ## 3. `is_valid_ind_app_i`, `get_I_indices`, `is_rec_argument` -/

/-- Index-check loop (`while (i < args->size)`) of `add_inductive_fn::is_valid_ind_app_i`. -/
@[expose] def lkIsValidIndAppIdxLoop (Γc : Env) (rt st args : BitVec 64) (Q : Post tExpB) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m =>
    mGuard64 (args + 8#64) (fun asz => i.ult asz = false)
      (cDelVec Γc rt args (fun m2 => Q (true, true, 0#32, ()) m2)) m
  | n + 1, i, m =>
    mGuard64 (args + 8#64) (fun asz => i.ult asz = true)
      (mRd64 args fun adata =>
      mRd64 (adata + i * 8#64) fun ai =>
      cCall1 Γc "lk_ind_has_ind_occ" t2 i32 (st, ai, ()) fun ho m2 =>
        if ho = 2#32 then cDelVec Γc rt args (fun m3 => Q (false, false, 1#32, ()) m3) m2
        else if ho ≠ 0#32 then cDelVec Γc rt args (fun m3 => Q (true, false, 0#32, ()) m3) m2
        else lkIsValidIndAppIdxLoop Γc rt st args Q n (i + 1#64) m2) m

/-- Parameter-equality loop (`while (i < st->nparams)`) of `is_valid_ind_app_i`. -/
@[expose] def lkIsValidIndAppParamLoop (Γc : Env) (rt st args : BitVec 64) (Q : Post tExpB) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m =>
    mGuard64 (st + 80#64) (fun np => i.ult np = false)
      (mFuel (fun n2 => lkIsValidIndAppIdxLoop Γc rt st args Q n2 i)) m
  | n + 1, i, m =>
    mGuard64 (st + 80#64) (fun np => i.ult np = true)
      (mRd64 (st + 8#64) fun pool =>
      mRd64 (st + 192#64) fun pdata =>
      mRd64 (pdata + i * 8#64) fun pi =>
      mRd64 args fun adata =>
      mRd64 (adata + i * 8#64) fun ai =>
      cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, pi, ai, ()) fun peq m2 =>
        if peq = 2#32 then cDelVec Γc rt args (fun m3 => Q (false, false, 1#32, ()) m3) m2
        else if peq = 0#32 then cDelVec Γc rt args (fun m3 => Q (true, false, 0#32, ()) m3) m2
        else lkIsValidIndAppParamLoop Γc rt st args Q n (i + 1#64) m2) m

/-- Exact WP contract for `lean::add_inductive_fn::is_valid_ind_app_i` (`Inductive.lean:1322`). -/
@[expose] def lkAddIndIsValidIndAppISpec (Γc : Env) : Spec t4 tExpB :=
  fun (rt, st, t, idx, ()) m Q _ =>
    cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun args m0 =>
      if args = 0#64 then Q (false, false, 1#32, ()) m0
      else
        cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, t, args, ()) (fun hd m1 =>
          if hd = 0#64 then cDelVec Γc rt args (fun m2 => Q (false, false, 1#32, ()) m2) m1
          else
            mRd64 (args + 8#64) (fun asz =>
            mRd64 (st + 80#64) (fun np =>
            mRd64 (st + 144#64) (fun nindP =>
            mRd64 (nindP + idx * 8#64) (fun ni m2 =>
              if asz ≠ np + ni then
                cDelVec Γc rt args (fun m3 => Q (true, false, 0#32, ()) m3) m2
              else
                mRd64 (st + 8#64) (fun pool =>
                mRd64 (st + 216#64) (fun icData =>
                mRd64 (icData + idx * 8#64) (fun ic =>
                cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, hd, ic, ()) (fun heq m3 =>
                  if heq = 2#32 then
                    cDelVec Γc rt args (fun m4 => Q (false, false, 1#32, ()) m4) m3
                  else if heq = 0#32 then
                    cDelVec Γc rt args (fun m4 => Q (true, false, 0#32, ()) m4) m3
                  else ∃ n1 : Nat, lkIsValidIndAppParamLoop Γc rt st args Q n1 0#64 m3))))
                m2)))) m1) m0) m

theorem lean__add_inductive_fn__is_valid_ind_app_i_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndIsValidIndAppISpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__is_valid_ind_app_i.body xs m Q X := by
  dsimp [lean__add_inductive_fn__is_valid_ind_app_i]
  rintro ⟨rt, st, t, idx, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__add_inductive_fn__is_valid_ind_app_i_body
  dsimp only [lkAddIndIsValidIndAppISpec] at hs
  refine wp_join_state (ts := [.bool, i64, i32]) (α := Bool × BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ()))
    (fun s m0 =>
      if s.1 = false then Q (false, false, s.2.2, ()) m0
      else
        let args := s.2.1
        cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, t, args, ()) (fun hd m1 =>
          if hd = 0#64 then cDelVec Γc rt args (fun m2 => Q (false, false, 1#32, ()) m2) m1
          else
            mRd64 (args + 8#64) (fun asz =>
            mRd64 (st + 80#64) (fun np =>
            mRd64 (st + 144#64) (fun nindP =>
            mRd64 (nindP + idx * 8#64) (fun ni m2 =>
              if asz ≠ np + ni then
                cDelVec Γc rt args (fun m3 => Q (true, false, 0#32, ()) m3) m2
              else
                mRd64 (st + 8#64) (fun pool =>
                mRd64 (st + 216#64) (fun icData =>
                mRd64 (icData + idx * 8#64) (fun ic =>
                cCall1 Γc "lk_expr_eqv" t4 i32 (rt, pool, hd, ic, ()) (fun heq m3 =>
                  if heq = 2#32 then
                    cDelVec Γc rt args (fun m4 => Q (false, false, 1#32, ()) m4) m3
                  else if heq = 0#32 then
                    cDelVec Γc rt args (fun m4 => Q (true, false, 0#32, ()) m4) m3
                  else
                    ∃ n1 : Nat, lkIsValidIndAppParamLoop Γc rt st args Q n1 0#64 m3))))
                  m2)))) m1) m0)
    (fun _J ⟨okA, args, errA⟩ m0 hA => ?_) (fun J hJ => ?_)
  · dsimp only [Blocks.get] at hA ⊢
    cases okA
    · simp only [↓reduceIte] at hA; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at hA
    sym => fsteps; ftactic =>
      cstep1 hsub hA hd
      by_cases hhd : hd = 0#64
      · rw [ite_eq_left hhd] at hA; subst hhd; sym => fsteps; ftactic =>
          cstep0 hsub hA; sym => fsteps
      rw [ite_eq_right hhd] at hA
      sym =>
        fsteps_nogrp; gmrd hA asz; gmrd hA np; gmrd hA nindP; gmrd hA ni
        ftactic =>
          by_cases hsz : asz ≠ np + ni
          · rw [ite_eq_left hsz] at hA; sym => fsteps; ftactic => cstep0 hsub hA; sym => fsteps
          rw [ite_eq_right hsz] at hA; cnot hsz
          sym =>
            fsteps_nogrp; gmrd hA pool; gmrd hA icData; gmrd hA ic; gcstep1 hsub hA heq
            ftactic =>
              by_cases h2 : heq = 2#32
              · rw [ite_eq_left h2] at hA; subst h2; sym => fsteps; ftactic =>
                  cstep0 hsub hA; sym => fsteps
              rw [ite_eq_right h2] at hA
              by_cases h0 : heq = 0#32
              · rw [ite_eq_left h0] at hA; subst h0; sym => fsteps; ftactic =>
                  cstep0 hsub hA; sym => fsteps
              rw [ite_eq_right h0] at hA; rcases hA with ⟨n1, hL1⟩
              sym => fsteps_nogrp; ftactic =>
                refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                  (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                  (fun s m1 => lkIsValidIndAppParamLoop Γc rt st args Q s.1 s.2 m1)
                  emp (fun _L hL => hL (n1, 0#64) _ trivial (by simpa [sep_emp] using hL1))
                  fun _L ⟨k1, i⟩ m1 _ hI1 ih1 => ?_
                rw [sep_emp] at hI1; dsimp only [Blocks.get] at hI1 ⊢
                cases k1 with
                | zero =>
                  clear ih1; dsimp only [lkIsValidIndAppParamLoop] at hI1
                  sym =>
                    gmguard hI1
                    ftactic =>
                      rcases hI1 with ⟨n2, hL2⟩
                      refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                        (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                        (fun s m2 => lkIsValidIndAppIdxLoop Γc rt st args Q s.1 s.2 m2)
                        emp (fun _L2 hL2' => hL2' (n2, i) _ trivial (by simpa [sep_emp] using hL2))
                        fun _L2 ⟨k2, j⟩ m2 _ hI2 ih2 => ?_
                      rw [sep_emp] at hI2; dsimp only [Blocks.get] at hI2 ⊢
                      cases k2 with
                      | zero =>
                        clear ih2; dsimp only [lkIsValidIndAppIdxLoop] at hI2
                        sym => gmguard hI2; gcstep0 hsub hI2; fsteps
                      | succ k2' =>
                        dsimp only [lkIsValidIndAppIdxLoop] at hI2
                        sym =>
                          gmguard hI2; gmrd hI2 adata; gmrd hI2 aj
                          ftactic =>
                            refine wp_join_state (ts := [.bool, .bool, i32])
                              (α := Bool × Bool × BitVec 32)
                              (fun s => (s.1, s.2.1, s.2.2, ()))
                              (fun s m3 =>
                                if s.1 = false then
                                  cDelVec Γc rt args (fun m4 => Q (false, false, s.2.2, ()) m4) m3
                                else if s.2.1 = true then
                                  cDelVec Γc rt args (fun m4 => Q (true, false, 0#32, ()) m4) m3
                                else lkIsValidIndAppIdxLoop Γc rt st args Q k2' (j + 1#64) m3)
                              (fun _Jh ⟨okH, hoB, errH⟩ m3 hH => ?_) (fun Jh hJh => ?_)
                            · dsimp only [Blocks.get] at hH ⊢
                              cases okH
                              · simp only [↓reduceIte] at hH; clear ih2
                                sym => fsteps; ftactic => cstep0 hsub hH; sym => fsteps
                              simp only [Bool.true_eq_false, ↓reduceIte] at hH
                              cases hoB
                              · simp only [Bool.false_eq_true, ↓reduceIte] at hH
                                sym => fsteps_nogrp; ftactic =>
                                  exact ih2 (k2', j + 1#64) _ (Nat.lt_succ_self k2') trivial
                                    (by rw [sep_emp]; exact hH)
                              · simp only [↓reduceIte] at hH; clear ih2
                                sym => fsteps; ftactic => cstep0 hsub hH; sym => fsteps
                            · cstep1 hsub hI2 ho
                              by_cases ho2 : ho = 2#32
                              · rw [ite_eq_left ho2] at hI2; subst ho2
                                have := hJh (false, false, 1#32) _
                                  (by simpa only [↓reduceIte] using hI2)
                                clear hJh ih2; sym => fsteps
                              rw [ite_eq_right ho2] at hI2
                              by_cases ho0 : ho ≠ 0#32
                              · rw [ite_eq_left ho0] at hI2
                                have := hJh (true, decide (ho ≠ 0#32), 0#32) _
                                  (by simpa only [Bool.true_eq_false, decide_eq_true ho0,
                                    ↓reduceIte] using hI2)
                                clear hJh ih2; sym => fsteps
                              rw [ite_eq_right ho0] at hI2; cnot ho0
                              have := hJh (true, false, 0#32) _
                                (by simpa only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
                                  using hI2)
                              clear hJh ih2; sym => fsteps
                | succ k1' =>
                  dsimp only [lkIsValidIndAppParamLoop] at hI1
                  sym =>
                    gmguard hI1; gmrd hI1 pool1; gmrd hI1 pdata; gmrd hI1 pi
                    gmrd hI1 adata; gmrd hI1 ai; gcstep1 hsub hI1 peq
                    ftactic =>
                      by_cases hp2 : peq = 2#32
                      · rw [ite_eq_left hp2] at hI1; subst hp2; clear ih1
                        sym => fsteps; ftactic => cstep0 hsub hI1; sym => fsteps
                      rw [ite_eq_right hp2] at hI1
                      by_cases hp0 : peq = 0#32
                      · rw [ite_eq_left hp0] at hI1; subst hp0; clear ih1
                        sym => fsteps; ftactic => cstep0 hsub hI1; sym => fsteps
                      rw [ite_eq_right hp0] at hI1; sym => fsteps_nogrp; ftactic =>
                        exact ih1 (k1', i + 1#64) _ (Nat.lt_succ_self k1') trivial
                          (by rw [sep_emp]; exact hI1)
  · cstep1 hsub hs args
    by_cases ha : args = 0#64
    · rw [ite_eq_left ha] at hs; subst ha
      have := hJ (false, 0#64, 1#32) _ (by simpa only [↓reduceIte] using hs)
      clear hJ; sym => fsteps
    · rw [ite_eq_right ha] at hs
      have := hJ (true, args, 0#32) _ (by simpa only [Bool.true_eq_false, ↓reduceIte] using hs)
      clear hJ; sym => fsteps

/-- Copy loop of `add_inductive_fn::get_I_indices`. -/
@[expose] def lkGetIIndicesLoop (Γc : Env) (rt outIdx allArgs r : BitVec 64) (Q : Post tExpE) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m =>
    mGuard64 (allArgs + 8#64) (fun sz => i.ult sz = false)
      (cDelVec Γc rt allArgs (fun m2 => Q (true, r, 0#32, ()) m2)) m
  | n + 1, i, m =>
    mGuard64 (allArgs + 8#64) (fun sz => i.ult sz = true)
      (mRd64 allArgs fun data =>
      mRd64 (data + i * 8#64) fun el =>
      cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32 (rt, outIdx, el, ()) fun ok m2 =>
        if ok = 0#32 then cDelVec Γc rt allArgs (fun m3 => Q (false, 0#64, 1#32, ()) m3) m2
        else lkGetIIndicesLoop Γc rt outIdx allArgs r Q n (i + 1#64) m2) m

/-- Exact WP contract for `lean::add_inductive_fn::get_I_indices` (`Inductive.lean:1414`). -/
@[expose] def lkAddIndGetIIndicesSpec (Γc : Env) : Spec t4 tExpE :=
  fun (rt, st, t, outIdx, ()) m Q _ =>
    cCall1 Γc "lk_ind_is_valid_ind_app" t2 i64 (st, t, ()) (fun r m0 =>
      if r = 0xFFFFFFFFFFFFFFFF#64 then Q (false, 0#64, 1#32, ()) m0
      else if r = 0xFFFFFFFFFFFFFFFE#64 then Q (false, 0#64, 13#32, ()) m0
      else
        cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun allArgs m1 =>
          if allArgs = 0#64 then Q (false, 0#64, 1#32, ()) m1
          else
            cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, t, allArgs, ()) (fun hd m2 =>
              if hd = 0#64 then cDelVec Γc rt allArgs (fun m3 => Q (false, 0#64, 1#32, ()) m3) m2
              else mRd64 (st + 80#64) (fun np =>
                mFuel (fun n => lkGetIIndicesLoop Γc rt outIdx allArgs r Q n np)) m2) m1) m0) m

theorem lean__add_inductive_fn__get_I_indices_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndGetIIndicesSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__get_I_indices.body xs m Q X := by
  dsimp [lean__add_inductive_fn__get_I_indices]; rintro ⟨rt, st, t, outIdx, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__add_inductive_fn__get_I_indices_body
  dsimp only [lkAddIndGetIIndicesSpec] at hs
  refine wp_join_state (ts := [.bool, .bool, i64, i32]) (α := Bool × Bool × BitVec 64 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
    (fun s m0 =>
      if s.1 = false then Q (false, 0#64, s.2.2.2, ()) m0
      else if s.2.1 = false then Q (false, 0#64, 13#32, ()) m0
      else
        let r := s.2.2.1
        cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun allArgs m1 =>
          if allArgs = 0#64 then Q (false, 0#64, 1#32, ()) m1
          else
            cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, t, allArgs, ()) (fun hd m2 =>
              if hd = 0#64 then cDelVec Γc rt allArgs (fun m3 => Q (false, 0#64, 1#32, ()) m3) m2
              else mRd64 (st + 80#64) (fun np =>
                mFuel (fun n => lkGetIIndicesLoop Γc rt outIdx allArgs r Q n np)) m2) m1) m0)
    (fun _J1 ⟨okR, hasR, r, errR⟩ m0 h1 => ?_) (fun J1 hJ1 => ?_)
  · dsimp only [Blocks.get] at h1 ⊢
    cases okR
    · simp only [↓reduceIte] at h1; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at h1
    cases hasR
    · simp only [↓reduceIte] at h1; sym => fsteps
    simp only [Bool.true_eq_false, ↓reduceIte] at h1
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_state (ts := [.bool, i64, i32]) (α := Bool × BitVec 64 × BitVec 32)
        (fun s => (s.1, s.2.1, s.2.2, ()))
        (fun s m1 =>
          if s.1 = false then Q (false, 0#64, s.2.2, ()) m1
          else
            let allArgs := s.2.1
            cCall1 Γc "lk_ind_get_app_args" t3 i64 (rt, t, allArgs, ()) (fun hd m2 =>
              if hd = 0#64 then cDelVec Γc rt allArgs (fun m3 => Q (false, 0#64, 1#32, ()) m3) m2
              else mRd64 (st + 80#64) (fun np =>
                mFuel (fun n => lkGetIIndicesLoop Γc rt outIdx allArgs r Q n np)) m2) m1)
        (fun _J2 ⟨okA, allArgs, errA⟩ m1 h2 => ?_) (fun J2 hJ2 => ?_)
      · dsimp only [Blocks.get] at h2 ⊢
        cases okA
        · simp only [↓reduceIte] at h2; sym => fsteps
        simp only [Bool.true_eq_false, ↓reduceIte] at h2
        sym => fsteps; ftactic =>
          cstep1 hsub h2 hd
          by_cases hhd : hd = 0#64
          · rw [ite_eq_left hhd] at h2; subst hhd; sym => fsteps; ftactic =>
              cstep0 hsub h2; sym => fsteps
          rw [ite_eq_right hhd] at h2
          sym =>
            fsteps_nogrp; gmrd h2 np
            ftactic =>
              rcases h2 with ⟨n, hL⟩
              refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                (fun s m3 => lkGetIIndicesLoop Γc rt outIdx allArgs r Q s.1 s.2 m3)
                emp (fun _L hL' => hL' (n, np) _ trivial (by simpa [sep_emp] using hL))
                fun _L ⟨k, i⟩ m3 _ hI ih => ?_
              rw [sep_emp] at hI
              cases k with
              | zero =>
                clear ih; dsimp only [lkGetIIndicesLoop] at hI
                sym => gmguard hI; gcstep0 hsub hI; fsteps
              | succ k' =>
                dsimp only [lkGetIIndicesLoop] at hI
                sym =>
                  gmguard hI; gmrd hI data; gmrd hI el; gcstep1 hsub hI ok
                  ftactic =>
                    by_cases hok : ok = 0#32
                    · rw [ite_eq_left hok] at hI; subst hok; clear ih
                      sym => fsteps; ftactic => cstep0 hsub hI; sym => fsteps
                    rw [ite_eq_right hok] at hI; sym => fsteps_nogrp; ftactic =>
                      exact ih (k', i + 1#64) _ (Nat.lt_succ_self k') trivial
                        (by rw [sep_emp]; exact hI)
      · cstep1 hsub h1 allArgs
        by_cases ha : allArgs = 0#64
        · rw [ite_eq_left ha] at h1; subst ha
          have := hJ2 (false, 0#64, 1#32) _ (by simpa only [↓reduceIte] using h1)
          clear hJ2; sym => fsteps
        · rw [ite_eq_right ha] at h1
          have := hJ2 (true, allArgs, 0#32) _
            (by simpa only [Bool.true_eq_false, ↓reduceIte] using h1)
          clear hJ2; sym => fsteps
  · cstep1 hsub hs r
    by_cases h1 : r = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left h1] at hs; subst h1
      have := hJ1 (false, false, 0#64, 1#32) _ (by simpa only [↓reduceIte] using hs)
      clear hJ1; sym => fsteps
    rw [ite_eq_right h1] at hs
    by_cases h2 : r = 0xFFFFFFFFFFFFFFFE#64
    · rw [ite_eq_left h2] at hs; subst h2
      have := hJ1 (true, false, 0#64, 0#32) _
        (by simpa only [Bool.true_eq_false, ↓reduceIte] using hs)
      clear hJ1; sym => fsteps
    rw [ite_eq_right h2] at hs
    have := hJ1 (true, true, r, 0#32) _
      (by simpa only [Bool.true_eq_false, ↓reduceIte] using hs)
    clear hJ1; sym => fsteps

/-- `while (cur.is_pi())` loop of `add_inductive_fn::is_rec_argument`. -/
@[expose] def lkIsRecArgLoop (Γc : Env) (rt st sh sn : BitVec 64) (Q : Post tExpOE) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, cur, m =>
    cTag Γc cur (fun tg m1 =>
      tg ≠ 7#32 ∧
      cCall1 Γc "lk_ind_is_valid_ind_app" t2 i64 (st, cur, ()) (fun r =>
        cDec Γc rt cur (mScopedLctxExit Γc rt (st + 48#64) sh sn fun m2 =>
          if r = 0xFFFFFFFFFFFFFFFF#64 then Q (false, false, 0#64, 1#32, ()) m2
          else if r = 0xFFFFFFFFFFFFFFFE#64 then Q (true, false, 0#64, 0#32, ()) m2
          else Q (true, true, r, 0#32, ()) m2)) m1) m
  | n + 1, cur, m =>
    cTag Γc cur (fun tg m1 =>
      tg = 7#32 ∧
      cCall1 Γc "lk_ind_mk_local_decl_for" t2 i64 (st, cur, ()) (fun loc m2 =>
        if loc = 0#64 then
          cDec Γc rt cur (mScopedLctxExit Γc rt (st + 48#64) sh sn
            (fun m3 => Q (false, false, 0#64, 1#32, ()) m3)) m2
        else
          cGet Γc cur 2#32 (fun body =>
          cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, loc, ()) (fun inst m3 =>
            if inst = 0#64 then
              cDec Γc rt loc (cDec Γc rt cur (mScopedLctxExit Γc rt (st + 48#64) sh sn
                (fun m4 => Q (false, false, 0#64, 1#32, ()) m4))) m3
            else
              cCall Γc "lean__add_inductive_fn__whnf" t3 tExpE (rt, st, inst, ())
                (fun (okW, nw, errW, ()) m4 =>
                  if okW = false then
                    cDec Γc rt inst (cDec Γc rt loc (cDec Γc rt cur
                      (mScopedLctxExit Γc rt (st + 48#64) sh sn
                        (fun m5 => Q (false, false, 0#64, errW, ()) m5)))) m4
                  else
                    cDec Γc rt cur (cDec Γc rt inst (cDec Γc rt loc
                      (lkIsRecArgLoop Γc rt st sh sn Q n nw))) m4) m3)) m2) m1) m

/-- Exact WP contract for `lean::add_inductive_fn::is_rec_argument` (`Inductive.lean:1435`). -/
@[expose] def lkAddIndIsRecArgSpec (Γc : Env) : Spec t3 tExpOE :=
  fun (rt, st, t, ()) m Q _ =>
    mScopedLctxEnter Γc (st + 48#64) (fun sh sn =>
      cCall Γc "lean__add_inductive_fn__whnf" t3 tExpE (rt, st, t, ())
        (fun (ok0, cur0, err0, ()) m1 =>
        if ok0 = false then
          mScopedLctxExit Γc rt (st + 48#64) sh sn
            (fun m2 => Q (false, false, 0#64, err0, ()) m2) m1
        else ∃ n : Nat, lkIsRecArgLoop Γc rt st sh sn Q n cur0 m1)) m

theorem lean__add_inductive_fn__is_rec_argument_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndIsRecArgSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__is_rec_argument.body xs m Q X := by
  dsimp [lean__add_inductive_fn__is_rec_argument]; rintro ⟨rt, st, t, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__add_inductive_fn__is_rec_argument_body
  dsimp only [lkAddIndIsRecArgSpec, mScopedLctxEnter] at hs
  sym =>
    gmrd hs sh; gmrd hs sn; gcstep0 hsub hs
    ftactic =>
      cstepE hsub hs ok0 cur0 err0
      cases ok0
      · simp only [↓reduceIte] at hs; sym => fsteps; ftactic =>
          exact scopedLctxExit_wp hsub (by
            obtain ⟨cur, _, hm0, h1⟩ := hs; refine ⟨cur, _, hm0, ?_⟩
            obtain ⟨o1, R1, hm1, hk1⟩ := h1; refine ⟨o1, R1, hm1, fun m1 hm1' => ?_⟩
            obtain ⟨o2, R2, hm2, hk2⟩ := hk1 m1 hm1'; refine ⟨o2, R2, hm2, fun m2 hm2' => ?_⟩
            exact cCall_mono (hk2 m2 hm2') fun _ _ hq _ => by sym => fsteps)
      simp only [Bool.true_eq_false, ↓reduceIte] at hs; rcases hs with ⟨n0, hL0⟩
      sym => fsteps; ftactic =>
        refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
          (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
          (fun s m1 => lkIsRecArgLoop Γc rt st sh sn Q s.1 s.2 m1)
          emp (fun _L hL => hL (n0, cur0) _ trivial (by simpa [sep_emp] using hL0))
          fun _L ⟨k, cur⟩ m1 _ hI ih => ?_
        rw [sep_emp] at hI; dsimp only [Blocks.get] at hI ⊢
        cases k with
        | zero =>
          clear ih; cstep1 hsub hI tg; rcases hI with ⟨htg, hI⟩
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_state (ts := [.bool, .bool, i64, i32])
              (α := Bool × Bool × BitVec 64 × BitVec 32)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ()))
              (fun s m2 => cDec Γc rt cur (mScopedLctxExit Γc rt (st + 48#64) sh sn
                (fun m3 => Q (s.1, s.2.1, s.2.2.1, s.2.2.2, ()) m3)) m2)
              (fun _Jr ⟨okR, hasR, r, errR⟩ m2 hR => ?_) (fun Jr hJr => ?_)
            · dsimp only [Blocks.get] at hR ⊢; cdec hsub hR
              exact scopedLctxExit_wp hsub (by
                obtain ⟨c, _, hm0, h1⟩ := hR; refine ⟨c, _, hm0, ?_⟩
                obtain ⟨o1, R1, hm1, hk1⟩ := h1; refine ⟨o1, R1, hm1, fun m3 hm1' => ?_⟩
                obtain ⟨o2, R2, hm2, hk2⟩ := hk1 m3 hm1'; refine ⟨o2, R2, hm2, fun m4 hm2' => ?_⟩
                exact cCall_mono (hk2 m4 hm2') fun _ _ hq _ => by sym => fsteps)
            · cstep1 hsub hI r; dsimp only at hI
              by_cases h1' : r = 0xFFFFFFFFFFFFFFFF#64
              · simp only [ite_eq_left h1'] at hI; subst h1'
                have := hJr (false, false, 0#64, 1#32) _ hI; clear hJr; sym => fsteps
              simp only [ite_eq_right h1'] at hI
              by_cases h2' : r = 0xFFFFFFFFFFFFFFFE#64
              · simp only [ite_eq_left h2'] at hI; subst h2'
                have := hJr (true, false, 0#64, 0#32) _ hI; clear hJr; sym => fsteps
              simp only [ite_eq_right h2'] at hI
              have := hJr (true, true, r, 0#32) _ hI; clear hJr; sym => fsteps
        | succ k' =>
          cstep1 hsub hI tg; rcases hI with ⟨rfl, hI⟩; sym => fsteps_nogrp; ftactic =>
            cstep1 hsub hI loc
            by_cases hloc : loc = 0#64
            · rw [ite_eq_left hloc] at hI; subst hloc; clear ih; sym => fsteps; ftactic =>
                cdec hsub hI
                exact scopedLctxExit_wp hsub (by
                  obtain ⟨c, _, hm0, h1⟩ := hI; refine ⟨c, _, hm0, ?_⟩
                  obtain ⟨o1, R1, hm1, hk1⟩ := h1; refine ⟨o1, R1, hm1, fun m2 hm1' => ?_⟩
                  obtain ⟨o2, R2, hm2, hk2⟩ := hk1 m2 hm1'; refine ⟨o2, R2, hm2, fun m3 hm2' => ?_⟩
                  exact cCall_mono (hk2 m3 hm2') fun _ _ hq _ => by sym => fsteps)
            rw [ite_eq_right hloc] at hI; sym => fsteps; ftactic =>
              cstep1 hsub hI body; cstep1 hsub hI inst
              by_cases hinst : inst = 0#64
              · rw [ite_eq_left hinst] at hI; subst hinst; clear ih; sym => fsteps; ftactic =>
                  cdec hsub hI; cdec hsub hI
                  exact scopedLctxExit_wp hsub (by
                    obtain ⟨c, _, hm0, h1⟩ := hI; refine ⟨c, _, hm0, ?_⟩
                    obtain ⟨o1, R1, hm1, hk1⟩ := h1; refine ⟨o1, R1, hm1, fun m2 hm1' => ?_⟩
                    obtain ⟨o2, R2, hm2, hk2⟩ := hk1 m2 hm1'
                    refine ⟨o2, R2, hm2, fun m3 hm2' => ?_⟩
                    exact cCall_mono (hk2 m3 hm2') fun _ _ hq _ => by sym => fsteps)
              rw [ite_eq_right hinst] at hI; sym => fsteps; ftactic =>
                cstepE hsub hI okW nw errW
                cases okW
                · simp only [↓reduceIte] at hI; clear ih; sym => fsteps; ftactic =>
                    cdec hsub hI; cdec hsub hI; cdec hsub hI
                    exact scopedLctxExit_wp hsub (by
                      obtain ⟨c, _, hm0, h1⟩ := hI; refine ⟨c, _, hm0, ?_⟩
                      obtain ⟨o1, R1, hm1, hk1⟩ := h1; refine ⟨o1, R1, hm1, fun m2 hm1' => ?_⟩
                      obtain ⟨o2, R2, hm2, hk2⟩ := hk1 m2 hm1'
                      refine ⟨o2, R2, hm2, fun m3 hm2' => ?_⟩
                      exact cCall_mono (hk2 m3 hm2') fun _ _ hq _ => by sym => fsteps)
                simp only [Bool.true_eq_false, ↓reduceIte] at hI; sym => fsteps; ftactic =>
                  cdec hsub hI; sym => fsteps; ftactic =>
                    cdec hsub hI; cdec hsub hI
                    exact ih (k', nw) _ (Nat.lt_succ_self k') trivial (by rw [sep_emp]; exact hI)

/-! ## 4. `declare_inductive_types_as_axioms` (`Inductive.lean:1603-1629`) -/

/-- Loop of `add_inductive_fn::declare_inductive_types_as_axioms`. -/
@[expose] def lkDeclIndAsAxiomsLoop (Γc : Env) (rt st axNames : BitVec 64) (Q : Post tExpV) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, idx, m =>
    mGuard64 (st + 176#64) (fun sz => idx.ult sz = false) (fun m1 => Q (true, 0#32, ()) m1) m
  | n + 1, idx, m =>
    mGuard64 (st + 176#64) (fun sz => idx.ult sz = true)
      (mRd64 (st + 168#64) fun itData =>
      mRd64 (itData + idx * 8#64) fun it =>
      cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) fun nm =>
      cCall1 Γc "lk_indtype_type" t1 i64 (it, ()) fun ty =>
      mRd64 (st + 8#64) fun pool =>
      mRd64 (st + 16#64) fun env =>
      cCall1 Γc "lk_env_contains" t3 i32 (pool, env, nm, ()) fun cont m2 =>
        if cont ≠ 0#32 then Q (false, 4#32, ()) m2
        else
          (mRd64 (st + 72#64) fun lps =>
          cInc Γc lps <| cInc Γc nm <| mRd64 (st + 72#64) fun lps2 => cInc Γc ty <|
          cCall1 Γc "lk_cval_mk" t4 i64 (rt, nm, lps2, ty, ()) fun cval m3 =>
            if cval = 0#64 then Q (false, 1#32, ()) m3
            else
              (mRd32 (st + 88#64) fun isU =>
              cCall1 Γc "lk_ax_val_mk" [i64, i64, i32] i64 (rt, cval, isU, ()) fun aval m4 =>
                if aval = 0#64 then cDec Γc rt 1#64 (fun m5 => Q (false, 1#32, ()) m5) m4
                else
                  cCall1 Γc "lk_cinfo_mk_ax" t2 i64 (rt, aval, ()) (fun ci m5 =>
                    if ci = 0#64 then
                      cDec Γc rt 1#64 (cDec Γc rt 1#64 (fun m6 => Q (false, 1#32, ()) m6)) m5
                    else
                      (mRd64 (st + 8#64) fun pool2 =>
                      mRd64 (st + 16#64) fun env2 =>
                      cCall1 Γc "lk_env_add_const" t4 i32 (rt, pool2, env2, ci, ()) fun arc m6 =>
                        if arc ≠ 0#32 then
                          cDec Γc rt ci (cDec Γc rt 1#64 (cDec Γc rt 1#64 (fun m7 =>
                            Q (false, if arc = 2#32 then 4#32 else 1#32, ()) m7))) m6
                        else
                          cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32 (rt, axNames, nm, ())
                            (fun okP m7 =>
                              if okP = 0#32 then
                                (mRd64 (st + 8#64) fun pool3 =>
                                mRd64 (st + 16#64) fun env3 =>
                                cCall Γc "lk_env_erase" t4 [i32] (rt, pool3, env3, nm, ())
                                  fun _ => cDec Γc rt ci <| cDec Γc rt 1#64 <| cDec Γc rt 1#64
                                    fun m8 => Q (false, 1#32, ()) m8) m7
                              else
                                cDec Γc rt ci (cDec Γc rt 1#64 (cDec Γc rt 1#64
                                  (lkDeclIndAsAxiomsLoop Γc rt st axNames Q n
                                    (idx + 1#64)))) m7) m6) m5) m4) m3) m2) m

/-- Exact WP contract for `lean::add_inductive_fn::declare_inductive_types_as_axioms`. -/
@[expose] def lkAddIndDeclareAxiomsSpec (Γc : Env) : Spec t3 tExpV :=
  fun (rt, st, axNames, ()) m Q _ =>
    ∃ n : Nat, lkDeclIndAsAxiomsLoop Γc rt st axNames Q n 0#64 m

theorem lean__add_inductive_fn__declare_inductive_types_as_axioms_wp (Γ Γc : Env)
    (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndDeclareAxiomsSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__declare_inductive_types_as_axioms.body xs m Q X := by
  dsimp [lean__add_inductive_fn__declare_inductive_types_as_axioms]
  rintro ⟨rt, st, axNames, ⟨⟩⟩ m Q X ⟨n0, hL0⟩
  unfold Func.wp lean__add_inductive_fn__declare_inductive_types_as_axioms_body
  refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
    (fun s m1 => lkDeclIndAsAxiomsLoop Γc rt st axNames Q s.1 s.2 m1)
    emp (fun _L hL => hL (n0, 0#64) _ trivial (by simpa [sep_emp] using hL0))
    fun _L ⟨k, idx⟩ m1 _ hI ih => ?_
  rw [sep_emp] at hI; dsimp only [Blocks.get] at hI ⊢
  cases k with
  | zero =>
    clear ih; dsimp only [lkDeclIndAsAxiomsLoop] at hI; sym => gmguard hI
  | succ k' =>
    dsimp only [lkDeclIndAsAxiomsLoop] at hI
    sym =>
      gmguard hI; gmrd hI itData; gmrd hI it; gcstep1 hsub hI nm; gcstep1 hsub hI ty
      gmrd hI pool; gmrd hI env; gcstep1 hsub hI cont
      ftactic =>
            by_cases hcont : cont ≠ 0#32
            · rw [ite_eq_left hcont] at hI; clear ih; sym => fsteps
            rw [ite_eq_right hcont] at hI; cnot hcont
            sym =>
              fsteps; gmrd hI lps; gcstep0 hsub hI; gcstep0 hsub hI
              gmrd hI lps2; gcstep0 hsub hI; gcstep1 hsub hI cval
              ftactic =>
                by_cases hcv : cval = 0#64
                · rw [ite_eq_left hcv] at hI; subst hcv; clear ih; sym => fsteps
                rw [ite_eq_right hcv] at hI
                sym =>
                  fsteps; gmrd hI isU; gcstep1 hsub hI aval
                  ftactic =>
                    by_cases hav : aval = 0#64
                    · rw [ite_eq_left hav] at hI; subst hav; clear ih
                      sym => fsteps; ftactic => cdec hsub hI; sym => fsteps
                    rw [ite_eq_right hav] at hI; sym => fsteps; ftactic =>
                      cstep1 hsub hI ci
                      by_cases hci : ci = 0#64
                      · rw [ite_eq_left hci] at hI; subst hci; clear ih
                        sym => fsteps; ftactic => cdec hsub hI; cdec hsub hI; sym => fsteps
                      rw [ite_eq_right hci] at hI
                      sym =>
                        fsteps; gmrd hI pool2; gmrd hI env2; gcstep1 hsub hI arc
                        ftactic =>
                          by_cases harc : arc ≠ 0#32
                          · rw [ite_eq_left harc] at hI; clear ih
                            by_cases h2 : arc = 2#32
                            · rw [ite_eq_left h2] at hI; subst h2; sym => fsteps; ftactic =>
                                cdec hsub hI; cdec hsub hI; cdec hsub hI; sym => fsteps
                            · rw [ite_eq_right h2] at hI; sym => fsteps; ftactic =>
                                cdec hsub hI; cdec hsub hI; cdec hsub hI; sym => fsteps
                          rw [ite_eq_right harc] at hI; cnot harc; sym => fsteps_nogrp; ftactic =>
                            cstep1 hsub hI okP
                            by_cases hok : okP = 0#32
                            · rw [ite_eq_left hok] at hI; subst hok; clear ih
                              sym =>
                                fsteps_nogrp; gmrd hI pool3; gmrd hI env3; gcdec hsub hI
                                gcdec hsub hI; gcdec hsub hI; gcdec hsub hI; fsteps
                            rw [ite_eq_right hok] at hI; sym => fsteps; ftactic =>
                              cdec hsub hI; cdec hsub hI; cdec hsub hI
                              exact ih (k', idx + 1#64) _ (Nat.lt_succ_self k') trivial
                                (by rw [sep_emp]; exact hI)

/-! ## 5. `declare_inductive_types` & `declare_constructors` -/

/-- Inner ctor-name collector loop of `add_inductive_fn::declare_inductive_types`. -/
@[expose] def lkDeclIndCtorsLoop (Γc : Env) (rt all cnVec : BitVec 64)
    (Q : Post tExpV) (K : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, cs, m => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ K m
  | n + 1, cs, m =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    (cCall1 Γc "lk_list_head" t1 i64 (cs, ()) fun hd =>
    cCall1 Γc "lk_ctor_decl_name" t1 i64 (hd, ()) fun cnm =>
    cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32 (rt, cnVec, cnm, ()) fun okP m1 =>
      if okP = 0#32 then
        cDelVec Γc rt cnVec (cDec Γc rt all fun m2 => Q (false, 1#32, ()) m2) m1
      else
        cCall1 Γc "lk_list_tail" t1 i64 (cs, ())
          (fun nxt => lkDeclIndCtorsLoop Γc rt all cnVec Q K n nxt) m1) m

/-- Helper: 4 trailing `lk_dec(rt, 1)` + `objvec_delete` + `lk_dec(rt, all)` exit chain. -/
abbrev cDecN (Γc : Env) (rt : BitVec 64) : Nat → (Mem 64 → Prop) → Mem 64 → Prop
  | 0, k, m => k m
  | n + 1, k, m => cDec Γc rt 1#64 (cDecN Γc rt n k) m

/-- Post-ctor-names body of `add_inductive_fn::declare_inductive_types`. -/
@[expose] def lkDeclIndAfterCtors (Γc : Env) (rt st all cnVec nm ty idx : BitVec 64)
    (baseFlags : BitVec 32) (Q : Post tExpV) (Knext : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 cnVec fun cd =>
  mRd64 (cnVec + 8#64) fun csz =>
  cCall1 Γc "lk_ind_vec_to_list" t3 i64 (rt, cd, csz, ()) fun cnList m3 =>
    if cnList = 0#64 then
      cDelVec Γc rt cnVec (cDec Γc rt all fun m4 => Q (false, 1#32, ()) m4) m3
    else
      (mRd64 (st + 72#64) fun lps =>
      cInc Γc lps <| cInc Γc nm <| mRd64 (st + 72#64) fun lps2 => cInc Γc ty <|
      cCall1 Γc "lk_cval_mk" t4 i64 (rt, nm, lps2, ty, ()) fun cval m4 =>
        if cval = 0#64 then
          cDec Γc rt cnList (cDelVec Γc rt cnVec
            (cDec Γc rt all fun m5 => Q (false, 1#32, ()) m5)) m4
        else
          (mRd64 (st + 272#64) fun pP => mRd8 (pP + idx) fun hp =>
          mRd64 (st + 280#64) fun eP => mRd8 (eP + idx) fun he =>
          let fl : BitVec 32 :=
            baseFlags ||| ((hp.setWidth 32 &&& 1#32) <<< (4 : Nat)) |||
              ((he.setWidth 32 &&& 1#32) <<< (5 : Nat))
          mRd64 (st + 80#64) fun np =>
          cCall1 Γc "lk_box" t1 i64 (np, ()) fun npB =>
          mRd64 (st + 144#64) fun niP => mRd64 (niP + idx * 8#64) fun ni =>
          cCall1 Γc "lk_box" t1 i64 (ni, ()) fun niB =>
          cInc Γc all <|
          cCall1 Γc "lk_induct_val_mk" t6 i64 (rt, cval, npB, niB, all, cnList, ())
            fun ival0 m5 =>
            if ival0 = 0#64 then
              cDecN Γc rt 2 (cDelVec Γc rt cnVec
                (cDec Γc rt all fun m6 => Q (false, 1#32, ()) m6)) m5
            else
              (mRd64 (st + 96#64) fun nn =>
              cCall1 Γc "lk_box" t1 i64 (nn, ()) fun nnB =>
              cCall1 Γc "lk_induct_val_finish" [i64, i64, i64, i32] i64
                (rt, ival0, nnB, fl, ()) fun ival m6 =>
                if ival = 0#64 then
                  cDecN Γc rt 3 (cDelVec Γc rt cnVec
                    (cDec Γc rt all fun m7 => Q (false, 1#32, ()) m7)) m6
                else
                  cCall1 Γc "lk_cinfo_mk_induct" t2 i64 (rt, ival, ()) (fun ci m7 =>
                    if ci = 0#64 then
                      cDecN Γc rt 4 (cDelVec Γc rt cnVec
                        (cDec Γc rt all fun m8 => Q (false, 1#32, ()) m8)) m7
                    else
                      cCall Γc "lean__add_inductive_fn__add_const_tracked" t4 tExpV
                        (rt, st, ci, nm, ()) (fun (okT, errT, ()) m8 =>
                          if okT = false then
                            cDec Γc rt ci (cDecN Γc rt 4 (cDelVec Γc rt cnVec
                              (cDec Γc rt all fun m9 => Q (false, errT, ()) m9))) m8
                          else
                            cDec Γc rt ci (cDecN Γc rt 4 (cDelVec Γc rt cnVec Knext)) m8) m7) m6)
              m5) m4) m3

/-- Outer loop of `add_inductive_fn::declare_inductive_types`. -/
@[expose] def lkDeclIndTypesLoop (Γc : Env) (rt st all : BitVec 64) (baseFlags : BitVec 32)
    (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, idx, m =>
    mGuard64 (st + 176#64) (fun sz => idx.ult sz = false)
      (cDec Γc rt all fun m1 => Q (true, 0#32, ()) m1) m
  | n + 1, idx, m =>
    mGuard64 (st + 176#64) (fun sz => idx.ult sz = true)
      (mRd64 (st + 168#64) fun itData =>
      mRd64 (itData + idx * 8#64) fun it =>
      cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) fun nm =>
      cCall1 Γc "lk_indtype_type" t1 i64 (it, ()) fun ty =>
      mRd64 (st + 8#64) fun pool =>
      mRd64 (st + 16#64) fun env =>
      cCall1 Γc "lk_env_contains" t3 i32 (pool, env, nm, ()) fun cont m1 =>
        if cont ≠ 0#32 then cDec Γc rt all (fun m2 => Q (false, 4#32, ()) m2) m1
        else
          cCall1 Γc "lk_ind_objvec_new" t1 i64 (rt, ()) (fun cnVec m2 =>
            if cnVec = 0#64 then cDec Γc rt all (fun m3 => Q (false, 1#32, ()) m3) m2
            else
              cCall1 Γc "lk_indtype_ctors" t1 i64 (it, ()) (fun cs0 =>
                mFuel fun nc => lkDeclIndCtorsLoop Γc rt all cnVec Q
                  (lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx baseFlags Q
                    (lkDeclIndTypesLoop Γc rt st all baseFlags Q n (idx + 1#64)))
                  nc cs0) m2) m1) m

/-- Post-`base_flags` tail of `add_inductive_fn::declare_inductive_types`. -/
@[expose] def lkDeclIndTypesAfterFlags (Γc : Env) (rt st all : BitVec 64)
    (recBit : BitVec 32) (Q : Post tExpV) : Mem 64 → Prop :=
  mRd32 (st + 88#64) fun isU =>
  mRd32 (st + 264#64) fun imp =>
  mRd32 (st + 124#64) fun kt =>
  mRd32 (st + 268#64) fun le =>
  let bf : BitVec 32 :=
    recBit ||| ((isU &&& 1#32) <<< (1 : Nat)) ||| ((imp &&& 1#32) <<< (2 : Nat)) |||
      ((kt &&& 1#32) <<< (3 : Nat)) ||| ((le &&& 1#32) <<< (6 : Nat))
  mFuel fun n => lkDeclIndTypesLoop Γc rt st all bf Q n 0#64

/-- Exact WP contract for `lean::add_inductive_fn::declare_inductive_types`. -/
@[expose] def lkAddIndDeclareTypesSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, st, ()) m Q _ =>
    cCall Γc "lean__add_inductive_fn__is_rec" t2 tExpB (rt, st, ()) (fun (okR, rec, errR, ()) m1 =>
      if okR = false then Q (false, errR, ()) m1
      else
        cCall1 Γc "lk_ind_all_names_list" t1 i64 (st, ()) (fun all m2 =>
          if all = 0#64 then Q (false, 1#32, ()) m2
          else lkDeclIndTypesAfterFlags Γc rt st all (if rec then 1#32 else 0#32) Q m2) m1) m

theorem lean__add_inductive_fn__declare_inductive_types_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndDeclareTypesSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__declare_inductive_types.body xs m Q X := by
  dsimp [lean__add_inductive_fn__declare_inductive_types]; rintro ⟨rt, st, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__add_inductive_fn__declare_inductive_types_body
  dsimp only [lkAddIndDeclareTypesSpec] at hs
  cstepB hsub hs okR rec errR
  cases okR
  · simp only [↓reduceIte] at hs; sym => fsteps
  simp only [Bool.true_eq_false, ↓reduceIte] at hs; sym => fsteps_nogrp; ftactic =>
    cstep1 hsub hs all
    refine wp_join_state (ts := [.bool, i64, i32]) (α := Bool × BitVec 64 × BitVec 32)
      (fun s => (s.1, s.2.1, s.2.2, ()))
      (fun s m2 =>
        if s.1 = false then Q (false, s.2.2, ()) m2
        else lkDeclIndTypesAfterFlags Γc rt st s.2.1 (if rec then 1#32 else 0#32) Q m2)
      (fun _Ja ⟨okA, all, errA⟩ m2 hA => ?_) (fun Ja hJa => ?_)
    · dsimp only at hA
      cases okA
      · simp only [↓reduceIte] at hA; sym => fsteps
      simp only [Bool.true_eq_false, ↓reduceIte] at hA
      sym => fsteps_nogrp; ftactic =>
        refine wp_join_state (ts := [.bool, i64, i32]) (α := Unit)
          (fun _ => (false, 0#64, 0#32, ()))
          (fun _ m3 => lkDeclIndTypesAfterFlags Γc rt st all (if rec then 1#32 else 0#32) Q m3)
          (fun _Jm _ m3 hM => ?_) (fun Jm hJm => ?_)
        · refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
            (fun rb m3 => lkDeclIndTypesAfterFlags Γc rt st all rb Q m3)
            (fun _J rb m3 h2 => ?_) (fun J hJ => ?_)
          · dsimp only [lkDeclIndTypesAfterFlags] at h2
            sym =>
              gmrd h2 isU; gmrd h2 imp; gmrd h2 kt; gmrd h2 le
              ftactic =>
                let bf : BitVec 32 :=
                  rb ||| ((isU &&& 1#32) <<< (1 : Nat)) ||| ((imp &&& 1#32) <<< (2 : Nat)) |||
                    ((kt &&& 1#32) <<< (3 : Nat)) ||| ((le &&& 1#32) <<< (6 : Nat))
                rcases h2 with ⟨n0, hL0⟩
                refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                  (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                  (fun s m4 => lkDeclIndTypesLoop Γc rt st all bf Q s.1 s.2 m4)
                  emp (fun _L hL => hL (n0, 0#64) _ trivial (by simpa [sep_emp] using hL0))
                  fun _L ⟨k, idx⟩ m4 _ hI ih => ?_
                rw [sep_emp] at hI
                cases k with
                | zero =>
                  clear ih; dsimp only [lkDeclIndTypesLoop] at hI
                  sym => gmguard hI; gcdec hsub hI; fsteps
                | succ k' =>
                  dsimp only [lkDeclIndTypesLoop] at hI
                  sym =>
                    gmguard hI; gmrd hI itData; gmrd hI it; gcstep1 hsub hI nm; gcstep1 hsub hI ty
                    gmrd hI pool; gmrd hI env; gcstep1 hsub hI cont
                    ftactic =>
                      by_cases hcont : cont ≠ 0#32
                      · rw [ite_eq_left hcont] at hI; clear ih
                        sym => fsteps; ftactic => cdec hsub hI; sym => fsteps
                      rw [ite_eq_right hcont] at hI; cnot hcont; sym => fsteps_nogrp; ftactic =>
                        refine wp_join_state (ts := [.bool, i64, i32])
                          (α := Bool × BitVec 64 × BitVec 32) (fun s => (s.1, s.2.1, s.2.2, ()))
                          (fun s m5 =>
                            if s.1 = false then
                              cDec Γc rt all (fun m6 => Q (false, s.2.2, ()) m6) m5
                            else
                              let cnVec := s.2.1
                              cCall1 Γc "lk_indtype_ctors" t1 i64 (it, ()) (fun cs0 =>
                                mFuel fun nc => lkDeclIndCtorsLoop Γc rt all cnVec Q
                                  (lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q
                                    (lkDeclIndTypesLoop Γc rt st all bf Q k' (idx + 1#64)))
                                  nc cs0) m5)
                          (fun _Jv ⟨okV, cnVec, errV⟩ m5 hV => ?_) (fun Jv hJv => ?_)
                        · dsimp only [Blocks.get] at hV ⊢
                          cases okV
                          · simp only [↓reduceIte] at hV; clear ih
                            sym => fsteps; ftactic => cdec hsub hV; sym => fsteps
                          simp only [Bool.true_eq_false, ↓reduceIte] at hV
                          sym => fsteps; ftactic =>
                            cstep1 hsub hV cs0; rcases hV with ⟨nc0, hC0⟩
                            refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
                              (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
                              (fun s m6 => lkDeclIndCtorsLoop Γc rt all cnVec Q
                                (lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q
                                  (lkDeclIndTypesLoop Γc rt st all bf Q k' (idx + 1#64)))
                                s.1 s.2 m6)
                              emp (fun _LC hLC => hLC (nc0, cs0) _ trivial
                                (by simpa [sep_emp] using hC0))
                              fun _LC ⟨kc, cs⟩ m6 _ hIC ihC => ?_
                            rw [sep_emp] at hIC; dsimp only [Blocks.get] at hIC ⊢
                            cases kc with
                            | zero =>
                              rcases hIC with ⟨hnil, hAfterC⟩; clear ihC
                              refine wp_join_state1 (α := Unit) (t := .bool) (fun _ => false)
                                (fun _ m7 => lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q
                                  (lkDeclIndTypesLoop Γc rt st all bf Q k' (idx + 1#64)) m7)
                                (fun _Jb _ m7 hB => ?_) (fun Jb hJb => ?_)
                              · dsimp only [Blocks.get, lkDeclIndAfterCtors] at hB ⊢
                                sym =>
                                  fsteps; gmrd hB cd; gmrd hB csz; gcstep1 hsub hB cnList
                                  ftactic =>
                                    by_cases hcl : cnList = 0#64
                                    · rw [ite_eq_left hcl] at hB; subst hcl; clear ih
                                      sym => fsteps; ftactic =>
                                        cstep0 hsub hB; cdec hsub hB; sym => fsteps
                                    rw [ite_eq_right hcl] at hB
                                    sym =>
                                      fsteps; gmrd hB lps; gcstep0 hsub hB; gcstep0 hsub hB
                                      gmrd hB lps2; gcstep0 hsub hB; gcstep1 hsub hB cval
                                      ftactic =>
                                        by_cases hcv : cval = 0#64
                                        · rw [ite_eq_left hcv] at hB; subst hcv; clear ih
                                          sym => fsteps; ftactic =>
                                            cdec hsub hB; cstep0 hsub hB; cdec hsub hB
                                            sym => fsteps
                                        rw [ite_eq_right hcv] at hB
                                        sym =>
                                          fsteps; gmrd hB pP; gmrd hB hp; gmrd hB eP; gmrd hB he
                                          gmrd hB np; gcstep1 hsub hB npB; gmrd hB niP; gmrd hB ni
                                          gcstep1 hsub hB niB; gcstep0 hsub hB
                                          gcstep1 hsub hB ival0
                                          ftactic =>
                                            by_cases hiv0 : ival0 = 0#64
                                            · rw [ite_eq_left hiv0] at hB; subst hiv0; clear ih
                                              sym => fsteps; ftactic =>
                                                cdec hsub hB; cdec hsub hB; cstep0 hsub hB
                                                cdec hsub hB; sym => fsteps
                                            rw [ite_eq_right hiv0] at hB
                                            sym =>
                                              fsteps; gmrd hB nn; gcstep1 hsub hB nnB
                                              gcstep1 hsub hB ival
                                              ftactic =>
                                                by_cases hiv : ival = 0#64
                                                · rw [ite_eq_left hiv] at hB; subst hiv; clear ih
                                                  sym => fsteps; ftactic =>
                                                    cdec hsub hB; cdec hsub hB; cdec hsub hB
                                                    cstep0 hsub hB; cdec hsub hB; sym => fsteps
                                                rw [ite_eq_right hiv] at hB
                                                sym => fsteps; ftactic =>
                                                  cstep1 hsub hB ci
                                                  by_cases hci : ci = 0#64
                                                  · rw [ite_eq_left hci] at hB; subst hci; clear ih
                                                    sym => fsteps; ftactic =>
                                                      cdec hsub hB; cdec hsub hB; cdec hsub hB
                                                      cdec hsub hB; cstep0 hsub hB; cdec hsub hB
                                                      sym => fsteps
                                                  rw [ite_eq_right hci] at hB
                                                  sym => fsteps; ftactic =>
                                                    cstepV hsub hB okT errT
                                                    cases okT
                                                    · simp only [↓reduceIte] at hB; clear ih
                                                      sym => fsteps; ftactic =>
                                                        cdec hsub hB; cdec hsub hB; cdec hsub hB
                                                        cdec hsub hB; cdec hsub hB; cstep0 hsub hB
                                                        cdec hsub hB; sym => fsteps
                                                    simp only [Bool.true_eq_false, ↓reduceIte] at hB
                                                    sym => fsteps; ftactic =>
                                                      cdec hsub hB; cdec hsub hB; cdec hsub hB
                                                      cdec hsub hB; cdec hsub hB; cstep0 hsub hB
                                                      exact ih (k', idx + 1#64) _
                                                        (Nat.lt_succ_self k') trivial
                                                        (by rw [sep_emp]; exact hB)
                              · rcases hnil with rfl | hsc
                                · have := hJb () _ hAfterC; clear hJb ih; sym => fsteps
                                · have hand := bv64_and1_ne_of_scalar5 hsc
                                  have := hJb () _ hAfterC; clear hJb ih; sym => fsteps
                            | succ kc' =>
                              rcases hIC with ⟨hcsNe, hcsNs, hIC⟩
                              have hand0 := bv64_and1_eq_of_not_scalar5 hcsNs
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_state1 (α := Unit) (t := .bool) (fun _ => true)
                                  (fun _ m7 =>
                                    (cCall1 Γc "lk_list_head" t1 i64 (cs, ()) fun hd =>
                                    cCall1 Γc "lk_ctor_decl_name" t1 i64 (hd, ()) fun cnm =>
                                    cCall1 Γc "lk_ind_objvec_push_borrowed" t3 i32
                                      (rt, cnVec, cnm, ()) fun okP m8 =>
                                      if okP = 0#32 then
                                        cDelVec Γc rt cnVec
                                          (cDec Γc rt all fun m9 => Q (false, 1#32, ()) m9) m8
                                      else
                                        cCall1 Γc "lk_list_tail" t1 i64 (cs, ())
                                          (fun nxt => lkDeclIndCtorsLoop Γc rt all cnVec Q
                                            (lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q
                                              (lkDeclIndTypesLoop Γc rt st all bf Q k'
                                                (idx + 1#64)))
                                            kc' nxt) m8) m7)
                                  (fun _Jc _ m7 hC => ?_) (fun Jc hJc => ?_)
                                · dsimp only [Blocks.get] at hC ⊢
                                  sym => fsteps; ftactic =>
                                    cstep1 hsub hC hd; cstep1 hsub hC cnm
                                    refine wp_join_state (ts := [.bool, i32])
                                      (α := Bool × BitVec 32) (fun s => (s.1, s.2, ()))
                                      (fun s m8 =>
                                        if s.1 = false then
                                          cDelVec Γc rt cnVec
                                            (cDec Γc rt all fun m9 => Q (false, s.2, ()) m9) m8
                                        else
                                          cCall1 Γc "lk_list_tail" t1 i64 (cs, ())
                                            (fun nxt => lkDeclIndCtorsLoop Γc rt all cnVec Q
                                              (lkDeclIndAfterCtors Γc rt st all cnVec nm ty idx bf Q
                                                (lkDeclIndTypesLoop Γc rt st all bf Q k'
                                                  (idx + 1#64)))
                                              kc' nxt) m8)
                                      (fun _Jp ⟨okPb, errPb⟩ m8 hP => ?_) (fun Jp hJp => ?_)
                                    · dsimp only [Blocks.get] at hP ⊢
                                      cases okPb
                                      · simp only [↓reduceIte] at hP; clear ih ihC
                                        sym => fsteps; ftactic =>
                                          cstep0 hsub hP; cdec hsub hP; sym => fsteps
                                      simp only [Bool.true_eq_false, ↓reduceIte] at hP
                                      sym => fsteps; ftactic =>
                                        cstep1 hsub hP nxt
                                        exact ihC (kc', nxt) _ (Nat.lt_succ_self kc') trivial
                                          (by rw [sep_emp]; exact hP)
                                    · cstep1 hsub hC okP
                                      by_cases hok : okP = 0#32
                                      · rw [ite_eq_left hok] at hC; subst hok
                                        have := hJp (false, 1#32) _
                                          (by simpa only [↓reduceIte] using hC)
                                        clear hJp ih ihC; sym => fsteps
                                      · rw [ite_eq_right hok] at hC
                                        have := hJp (true, 0#32) _
                                          (by simpa only [Bool.true_eq_false, ↓reduceIte] using hC)
                                        clear hJp ih ihC; sym => fsteps
                                · have := hJc () _ hIC; clear hJc ih ihC; sym => fsteps
                        · cstep1 hsub hI cnVec
                          by_cases hv : cnVec = 0#64
                          · rw [ite_eq_left hv] at hI; subst hv
                            have := hJv (false, 0#64, 1#32) _ (by simpa only [↓reduceIte] using hI)
                            clear hJv ih; sym => fsteps
                          · rw [ite_eq_right hv] at hI
                            have := hJv (true, cnVec, 0#32) _
                              (by simpa only [Bool.true_eq_false, ↓reduceIte] using hI)
                            clear hJv ih; sym => fsteps
          · cases rec
            · simp only [Bool.false_eq_true, ↓reduceIte] at hM
              have := hJ 0#32 _ hM; clear hJ; sym => fsteps
            · simp only [↓reduceIte] at hM
              have := hJ 1#32 _ hM; clear hJ; sym => fsteps
        · have := hJm () _ hA; clear hJm; sym => fsteps
    · by_cases hall : all = 0#64
      · rw [ite_eq_left hall] at hs; subst hall
        have := hJa (false, 0#64, 1#32) _ (by simpa only [↓reduceIte] using hs)
        clear hJa; sym => fsteps
      · rw [ite_eq_right hall] at hs
        have := hJa (true, all, 0#32) _
          (by simpa only [Bool.true_eq_false, ↓reduceIte] using hs)
        clear hJa; sym => fsteps

/-- Pi-arity counting loop of `add_inductive_fn::declare_constructors`. -/
@[expose] def lkDeclCtorsArityLoop (Γc : Env) (K : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cur, arity, m => cTag Γc cur (fun tg m1 => tg ≠ 7#32 ∧ K arity m1) m
  | n + 1, cur, arity, m =>
    cTag Γc cur (fun tg m1 =>
      tg = 7#32 ∧ cGet Γc cur 2#32 (fun body =>
        lkDeclCtorsArityLoop Γc K n body (arity + 1#64)) m1) m

/-- Post-arity-count body of `add_inductive_fn::declare_constructors`. -/
@[expose] def lkDeclCtorsAfterArity (Γc : Env) (rt st indNm cs cidx nm ty arity : BitVec 64)
    (Q : Post tExpV) (Knext : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (st + 80#64) fun np m1 =>
    if arity.ult np = true then Q (false, 8#32, ()) m1
    else
      (mRd64 (st + 80#64) fun np1 =>
      let nfields := arity - np1
      mRd64 (st + 8#64) fun pool =>
      mRd64 (st + 16#64) fun env =>
      cCall1 Γc "lk_env_contains" t3 i32 (pool, env, nm, ()) fun cont m2 =>
        if cont ≠ 0#32 then Q (false, 4#32, ()) m2
        else
          (mRd64 (st + 72#64) fun lps =>
          cInc Γc lps <| cInc Γc nm <| mRd64 (st + 72#64) fun lps2 => cInc Γc ty <|
          cCall1 Γc "lk_cval_mk" t4 i64 (rt, nm, lps2, ty, ()) fun cval m3 =>
            if cval = 0#64 then Q (false, 1#32, ()) m3
            else
              (cInc Γc indNm <|
              cCall1 Γc "lk_box" t1 i64 (cidx, ()) fun cidxB =>
              mRd64 (st + 80#64) fun np2 =>
              cCall1 Γc "lk_box" t1 i64 (np2, ()) fun npB =>
              cCall1 Γc "lk_box" t1 i64 (nfields, ()) fun nfB =>
              cCall1 Γc "lk_ctor_val_mk" t6 i64 (rt, cval, indNm, cidxB, npB, nfB, ())
                fun ctorv m4 =>
                if ctorv = 0#64 then cDec Γc rt 1#64 (fun m5 => Q (false, 1#32, ()) m5) m4
                else
                  (mRd32 (st + 88#64) fun isU =>
                  cCall1 Γc "lk_ctor_val_set_unsafe" [i64, i32] i64 (ctorv, isU, ())
                    fun ctorvRaw =>
                  cCall1 Γc "lk_cinfo_mk_ctor" t2 i64 (rt, ctorvRaw, ()) fun ci m5 =>
                    if ci = 0#64 then
                      cDecN Γc rt 2 (fun m6 => Q (false, 1#32, ()) m6) m5
                    else
                      cCall Γc "lean__add_inductive_fn__add_const_tracked" t4 tExpV
                        (rt, st, ci, nm, ()) (fun (okT, errT, ()) m6 =>
                          if okT = false then
                            cDec Γc rt ci (cDecN Γc rt 2 (fun m7 => Q (false, errT, ()) m7)) m6
                          else
                            cCall1 Γc "lk_list_tail" t1 i64 (cs, ())
                              (fun nxt => cDec Γc rt ci (cDecN Γc rt 2 (Knext nxt))) m6)
                        m5) m4) m3) m2) m1

/-- Inner constructor loop of `add_inductive_fn::declare_constructors`. -/
@[expose] def lkDeclCtorsInnerLoop (Γc : Env) (rt st indNm : BitVec 64)
    (Q : Post tExpV) (K : Mem 64 → Prop) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, cs, _, m => (cs = 0#64 ∨ isTaggedScalar cs = true) ∧ K m
  | n + 1, cs, cidx, m =>
    cs ≠ 0#64 ∧ isTaggedScalar cs = false ∧
    (cCall1 Γc "lk_list_head" t1 i64 (cs, ()) fun cnstr =>
    cCall1 Γc "lk_ctor_decl_name" t1 i64 (cnstr, ()) fun nm =>
    cCall1 Γc "lk_ctor_decl_type" t1 i64 (cnstr, ()) fun ty =>
    mFuel fun na => lkDeclCtorsArityLoop Γc
      (fun arity => lkDeclCtorsAfterArity Γc rt st indNm cs cidx nm ty arity Q
        (fun nxt => lkDeclCtorsInnerLoop Γc rt st indNm Q K n nxt (cidx + 1#64)))
      na ty 0#64) m

/-- Outer loop of `add_inductive_fn::declare_constructors`. -/
@[expose] def lkDeclCtorsOuterLoop (Γc : Env) (rt st : BitVec 64) (Q : Post tExpV) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, idx, m =>
    mGuard64 (st + 176#64) (fun sz => idx.ult sz = false) (fun m1 => Q (true, 0#32, ()) m1) m
  | n + 1, idx, m =>
    mGuard64 (st + 176#64) (fun sz => idx.ult sz = true)
      (mRd64 (st + 168#64) fun itData =>
      mRd64 (itData + idx * 8#64) fun it =>
      cCall1 Γc "lk_indtype_name" t1 i64 (it, ()) fun indNm =>
      cCall1 Γc "lk_indtype_ctors" t1 i64 (it, ()) fun cs0 =>
      mFuel fun nc => lkDeclCtorsInnerLoop Γc rt st indNm Q
        (lkDeclCtorsOuterLoop Γc rt st Q n (idx + 1#64)) nc cs0 0#64) m

/-- Exact WP contract for `lean::add_inductive_fn::declare_constructors` (`Inductive.lean:1704`). -/
@[expose] def lkAddIndDeclareCtorsSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, st, ()) m Q _ =>
    ∃ n : Nat, lkDeclCtorsOuterLoop Γc rt st Q n 0#64 m

theorem lean__add_inductive_fn__declare_constructors_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndDeclareCtorsSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__declare_constructors.body xs m Q X := by
  dsimp [lean__add_inductive_fn__declare_constructors]; rintro ⟨rt, st, ⟨⟩⟩ m Q X ⟨n0, hL0⟩
  unfold Func.wp lean__add_inductive_fn__declare_constructors_body
  refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
    (fun s m1 => lkDeclCtorsOuterLoop Γc rt st Q s.1 s.2 m1)
    emp (fun _L hL => hL (n0, 0#64) _ trivial (by simpa [sep_emp] using hL0))
    fun _L ⟨k, idx⟩ m1 _ hI ih => ?_
  rw [sep_emp] at hI; dsimp only [Blocks.get] at hI ⊢
  cases k with
  | zero => clear ih; dsimp only [lkDeclCtorsOuterLoop] at hI; sym => gmguard hI
  | succ k' =>
    dsimp only [lkDeclCtorsOuterLoop] at hI
    sym =>
      gmguard hI; gmrd hI itData; gmrd hI it; gcstep1 hsub hI indNm; gcstep1 hsub hI cs0
      ftactic =>
        rcases hI with ⟨nc0, hC0⟩
        refine wp_while_record (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
          (fun s => (s.2.2, s.2.1, ())) (fun s => s.1) (fun _ => True)
          (fun s m2 => lkDeclCtorsInnerLoop Γc rt st indNm Q
            (lkDeclCtorsOuterLoop Γc rt st Q k' (idx + 1#64)) s.1 s.2.1 s.2.2 m2)
          emp (fun _LC hLC => hLC (nc0, cs0, 0#64) _ trivial (by simpa [sep_emp] using hC0))
          fun _LC ⟨kc, cs, cidx⟩ m2 _ hIC ihC => ?_
        rw [sep_emp] at hIC; dsimp only [Blocks.get] at hIC ⊢
        cases kc with
        | zero =>
          rcases hIC with ⟨hnil, hNext⟩; clear ihC
          have hgo := ih (k', idx + 1#64) m2 (Nat.lt_succ_self k') trivial
            (by rw [sep_emp]; exact hNext)
          clear ih; rcases hnil with rfl | hsc
          · sym => fsteps
          · have hand := bv64_and1_ne_of_scalar5 hsc; sym => fsteps
        | succ kc' =>
          rcases hIC with ⟨hcsNe, hcsNs, hIC⟩
          have hand0 := bv64_and1_eq_of_not_scalar5 hcsNs
          sym => fsteps; ftactic =>
            cstep1 hsub hIC cnstr; cstep1 hsub hIC nm; cstep1 hsub hIC ty
            rcases hIC with ⟨na0, hA0⟩
            refine wp_while_record (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
              (fun s => (s.2.2, s.2.1, ())) (fun s => s.1) (fun _ => True)
              (fun s m3 => lkDeclCtorsArityLoop Γc
                (fun arity => lkDeclCtorsAfterArity Γc rt st indNm cs cidx nm ty arity Q
                  (fun nxt => lkDeclCtorsInnerLoop Γc rt st indNm Q
                    (lkDeclCtorsOuterLoop Γc rt st Q k' (idx + 1#64)) kc' nxt (cidx + 1#64)))
                s.1 s.2.1 s.2.2 m3)
              emp (fun _LA hLA => hLA (na0, ty, 0#64) _ trivial (by simpa [sep_emp] using hA0))
              fun _LA ⟨ka, cur, arity⟩ m3 _ hIA ihA => ?_
            rw [sep_emp] at hIA; dsimp only [Blocks.get] at hIA ⊢
            cases ka with
            | zero =>
              clear ihA; cstep1 hsub hIA tg; rcases hIA with ⟨htg, hIA⟩
              dsimp only [lkDeclCtorsAfterArity] at hIA
              sym =>
                fsteps_nogrp; gmrd hIA np
                ftactic =>
                  by_cases har : arity.ult np = true
                  · rw [ite_eq_left har] at hIA; clear ih ihC; sym => fsteps
                  rw [ite_eq_right har] at hIA
                  have harF : arity.ult np = false := Bool.eq_false_iff.mpr har
                  sym =>
                    fsteps_nogrp; gmrd hIA np1; gmrd hIA pool; gmrd hIA env; gcstep1 hsub hIA cont
                    ftactic =>
                      by_cases hcont : cont ≠ 0#32
                      · rw [ite_eq_left hcont] at hIA; clear ih ihC; sym => fsteps
                      rw [ite_eq_right hcont] at hIA; cnot hcont
                      sym =>
                        fsteps; gmrd hIA lps; gcstep0 hsub hIA; gcstep0 hsub hIA
                        gmrd hIA lps2; gcstep0 hsub hIA; gcstep1 hsub hIA cval
                        ftactic =>
                          by_cases hcv : cval = 0#64
                          · rw [ite_eq_left hcv] at hIA; subst hcv; clear ih ihC; sym => fsteps
                          rw [ite_eq_right hcv] at hIA
                          sym =>
                            fsteps; gcstep0 hsub hIA; gcstep1 hsub hIA cidxB
                            gmrd hIA np2; gcstep1 hsub hIA npB; gcstep1 hsub hIA nfB
                            gcstep1 hsub hIA ctorv
                            ftactic =>
                              by_cases hctv : ctorv = 0#64
                              · rw [ite_eq_left hctv] at hIA; subst hctv; clear ih ihC
                                sym => fsteps; ftactic => cdec hsub hIA; sym => fsteps
                              rw [ite_eq_right hctv] at hIA
                              sym =>
                                fsteps; gmrd hIA isU; gcstep1 hsub hIA ctorvRaw
                                gcstep1 hsub hIA ci
                                ftactic =>
                                  by_cases hci : ci = 0#64
                                  · rw [ite_eq_left hci] at hIA; subst hci; clear ih ihC
                                    sym => fsteps; ftactic =>
                                      cdec hsub hIA; cdec hsub hIA; exact hIA
                                  rw [ite_eq_right hci] at hIA; sym => fsteps; ftactic =>
                                    cstepV hsub hIA okT errT
                                    cases okT
                                    · simp only [↓reduceIte] at hIA; clear ih ihC
                                      sym => fsteps; ftactic =>
                                        cdec hsub hIA; cdec hsub hIA; cdec hsub hIA; sym => fsteps
                                    simp only [Bool.true_eq_false, ↓reduceIte] at hIA
                                    sym => fsteps; ftactic =>
                                      cstep1 hsub hIA nxt; cdec hsub hIA; cdec hsub hIA
                                      cdec hsub hIA
                                      exact ihC (kc', nxt, cidx + 1#64) _ (Nat.lt_succ_self kc')
                                        trivial (by rw [sep_emp]; exact hIA)
            | succ ka' =>
              cstep1 hsub hIA tg; rcases hIA with ⟨rfl, hIA⟩; sym => fsteps; ftactic =>
                cstep1 hsub hIA body
                exact ihA (ka', body, arity + 1#64) _ (Nat.lt_succ_self ka') trivial
                  (by rw [sep_emp]; exact hIA)

/-! ## 6. `check_inductive_types` (`Inductive.lean:1450-1541`) -/

/-- Helper: error exit from `check_inductive_types` freeing `sortE`/`type`/`chk`/`recNm`/`lvls`. -/
abbrev cChkErr3 (Γc : Env) (rt ty chk recNm : BitVec 64) (err : BitVec 32)
    (Q : Post tExpV) : Mem 64 → Prop :=
  cDec Γc rt ty <| cDec Γc rt chk <| cDec Γc rt recNm <| cDec Γc rt 1#64 fun m =>
    Q (false, err, ()) m

/-- Post-`whnf`/`nw` continuation inside the Pi telescope loop of `check_inductive_types`. -/
@[expose] def lkCheckIndPiStepTail (Γc : Env) (rt st chk recNm tyNext iNext : BitVec 64)
    (Q : Post tExpV) (Kloop : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall Γc "lean__add_inductive_fn__whnf" t3 tExpE (rt, st, tyNext, ()) fun (okW, nw, errW, ()) m =>
    if okW = false then cChkErr3 Γc rt tyNext chk recNm errW Q m
    else cDec Γc rt tyNext (Kloop nw iNext) m

/-- Pi-telescope loop (`while (type.is_pi())`) of `add_inductive_fn::check_inductive_types`. -/
@[expose] def lkCheckIndPiLoop (Γc : Env) (rt st dIdx chk recNm : BitVec 64)
    (Q : Post tExpV) (Kafter : BitVec 64 → BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, ty, i, m => cTag Γc ty (fun tg m1 => tg ≠ 7#32 ∧ Kafter ty i m1) m
  | n + 1, ty, i, m =>
    cTag Γc ty (fun tg m1 =>
      tg = 7#32 ∧
      (mRd64 (st + 80#64) fun np m2 =>
        if i.ult np = true then
          if dIdx = 0#64 then
            cCall1 Γc "lk_ind_mk_local_decl_for" t2 i64 (st, ty, ()) (fun param m3 =>
              if param = 0#64 then cChkErr3 Γc rt ty chk recNm 1#32 Q m3
              else
                cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, st + 192#64, param, ())
                  (fun okP m4 =>
                    if okP = 0#32 then
                      cDec Γc rt 1#64 (cChkErr3 Γc rt ty chk recNm 1#32 Q) m4
                    else
                      cGet Γc ty 2#32 (fun body =>
                      cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, param, ()) fun inst m5 =>
                        if inst = 0#64 then
                          cDec Γc rt 1#64 (cChkErr3 Γc rt ty chk recNm 1#32 Q) m5
                        else
                          cDec Γc rt ty (cDec Γc rt 1#64
                            (lkCheckIndPiStepTail Γc rt st chk recNm inst (i + 1#64) Q
                              (lkCheckIndPiLoop Γc rt st dIdx chk recNm Q Kafter n))) m5) m4) m3) m2
          else
            (cGet Γc ty 1#32 fun dom =>
            mRd64 (st + 192#64) fun pData =>
            mRd64 (pData + i * 8#64) fun pi =>
            cGet Γc pi 0#32 fun pFv =>
            cCall1 Γc "lk_lctx_get_type" t2 i64 (st + 48#64, pFv, ()) fun pTy =>
            cCall Γc "lean__add_inductive_fn__is_def_eq" t4 tExpB (rt, st, dom, pTy, ())
              fun (okD, deq, errD, ()) m3 =>
              if okD = false then cChkErr3 Γc rt ty chk recNm errD Q m3
              else if deq = false then cChkErr3 Γc rt ty chk recNm 8#32 Q m3
              else
                (cGet Γc ty 2#32 fun body =>
                mRd64 (st + 192#64) fun pData2 =>
                mRd64 (pData2 + i * 8#64) fun pi2 =>
                cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, pi2, ()) fun inst m4 =>
                  if inst = 0#64 then cChkErr3 Γc rt ty chk recNm 1#32 Q m4
                  else
                    cDec Γc rt ty
                      (lkCheckIndPiStepTail Γc rt st chk recNm inst (i + 1#64) Q
                        (lkCheckIndPiLoop Γc rt st dIdx chk recNm Q Kafter n)) m4) m3) m2
        else
          cCall1 Γc "lk_ind_mk_local_decl_for" t2 i64 (st, ty, ()) (fun loc m3 =>
            if loc = 0#64 then cChkErr3 Γc rt ty chk recNm 1#32 Q m3
            else
              cGet Γc ty 2#32 (fun body =>
              cCall1 Γc "lk_expr_instantiate1" t3 i64 (rt, body, loc, ()) fun inst m4 =>
                if inst = 0#64 then
                  cDec Γc rt loc (cChkErr3 Γc rt ty chk recNm 1#32 Q) m4
                else
                  cDec Γc rt ty
                    (mRd64 (st + 144#64) fun niP =>
                    mRd64 (st + 144#64) fun niP2 =>
                    mRd64 (niP2 + dIdx * 8#64) fun curNi =>
                    mWr64 (niP + dIdx * 8#64) (curNi + 1#64)
                      (cDec Γc rt loc
                        (lkCheckIndPiStepTail Γc rt st chk recNm inst i Q
                          (lkCheckIndPiLoop Γc rt st dIdx chk recNm Q Kafter n)))) m4) m3) m2) m1) m

/-- Post-`d_idx` sort/level/flag checks + `ind_cnsts` push of `check_inductive_types`. -/
@[expose] def lkCheckIndAfterSortFlags (Γc : Env) (rt st nm sortE ty chk recNm : BitVec 64)
    (Q : Post tExpV) (Knext : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (st + 104#64) fun lvls =>
  cInc Γc lvls <| cInc Γc nm <| mRd64 (st + 104#64) fun lvls2 =>
  cCall1 Γc "lk_expr_mk_const" t3 i64 (rt, nm, lvls2, ()) fun ic m1 =>
    if ic = 0#64 then cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 1#32 Q) m1
    else
      cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, st + 216#64, ic, ()) (fun okP m2 =>
        if okP = 0#32 then
          cDec Γc rt 1#64 (cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 1#32 Q)) m2
        else
          cDec Γc rt 1#64 (cDec Γc rt sortE (cDec Γc rt ty (cDec Γc rt chk
            (cDec Γc rt recNm Knext)))) m2) m1

/-- Post-`it_le` sort/level/flag checks of `add_inductive_fn::check_inductive_types`. -/
@[expose] def lkCheckIndAfterLe (Γc : Env) (rt st nm dIdx sortE lvl ty chk recNm : BitVec 64)
    (itImp itLe : BitVec 32) (Q : Post tExpV) (Knext : Mem 64 → Prop) (m : Mem 64) : Prop :=
  let kDone := lkCheckIndAfterSortFlags Γc rt st nm sortE ty chk recNm Q Knext
  if dIdx = 0#64 then
    (cInc Γc lvl <| mRd64 (st + 112#64) fun oR => cDec Γc rt oR <| mWr64 (st + 112#64) lvl <|
    mRd64 (st + 112#64) fun r1 =>
    cCall1 Γc "lk_level_is_never_zero" t2 i32 (rt, r1, ()) fun nz m4 =>
      if nz = 2#32 then cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 1#32 Q) m4
      else
        (mWr32 (st + 120#64) nz <| mWr32 (st + 268#64) itLe <| mWr32 (st + 264#64) itImp <|
        mRd32 (st + 264#64) fun imp2 m5 =>
          if imp2 ≠ 0#32 then
            (mRd64 (st + 112#64) fun r2 =>
            cCall1 Γc "lk_level_normalizes_to_zero" t2 i32 (rt, r2, ()) fun z m6 =>
              if z = 2#32 then cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 1#32 Q) m6
              else if z = 0#32 then cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 18#32 Q) m6
              else kDone m6) m5
          else kDone m5) m4) m
  else
    (mRd64 (st + 8#64) fun pool => mRd64 (st + 112#64) fun resLvl =>
    cCall1 Γc "lk_level_is_equivalent" t4 i32 (rt, pool, lvl, resLvl, ()) fun eq m4 =>
      if eq = 2#32 then cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 1#32 Q) m4
      else if eq = 0#32 then cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 10#32 Q) m4
      else
        (mRd32 (st + 264#64) fun sImp m5 =>
          if itImp ≠ sImp then
            cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 18#32 Q) m5
          else
            mRd32 (st + 268#64) (fun sLe m6 =>
              if itLe ≠ sLe then
                cDec Γc rt sortE (cChkErr3 Γc rt ty chk recNm 18#32 Q) m6
              else kDone m6) m5) m4) m

/-- Post-`it_impred` tail of `add_inductive_fn::check_inductive_types`. -/
@[expose] def lkCheckIndAfterImp (Γc : Env)
    (rt st indType nm dIdx sortE lvl ty chk recNm : BitVec 64)
    (itImp : BitVec 32) (Q : Post tExpV) (Knext : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 Γc "lk_indtype_has_large_elim" t1 i32 (indType, ()) fun rawLe =>
    lkCheckIndAfterLe Γc rt st nm dIdx sortE lvl ty chk recNm itImp
      (if rawLe ≠ 0#32 then 1#32 else 0#32) Q Knext

/-- Post-Pi body of `add_inductive_fn::check_inductive_types`. -/
@[expose] def lkCheckIndAfterPi (Γc : Env) (rt st indType nm dIdx chk recNm ty i : BitVec 64)
    (Q : Post tExpV) (Knext : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (st + 80#64) fun np m1 =>
    if i ≠ np then cChkErr3 Γc rt ty chk recNm 8#32 Q m1
    else
      cCall Γc "lean__add_inductive_fn__ensure_sort" t3 tExpE (rt, st, ty, ())
        (fun (okS, sortE, errS, ()) m2 =>
          if okS = false then cChkErr3 Γc rt ty chk recNm errS Q m2
          else
            (cGet Γc sortE 0#32 fun lvl =>
            cCall1 Γc "lk_indtype_is_impredicative" t1 i32 (indType, ()) fun rawImp =>
              lkCheckIndAfterImp Γc rt st indType nm dIdx sortE lvl ty chk recNm
                (if rawImp ≠ 0#32 then 1#32 else 0#32) Q Knext) m2) m1

/-- Outer loop (`while (d_idx < m_s.ind_types.size)`) of `check_inductive_types`. -/
@[expose] def lkCheckIndTypesLoop (Γc : Env) (rt st : BitVec 64) (Q : Post tExpV) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, dIdx, m =>
    mGuard64 (st + 176#64) (fun sz => dIdx.ult sz = false)
      (cDec Γc rt 1#64 fun m1 => Q (true, 0#32, ()) m1) m
  | n + 1, dIdx, m =>
    mGuard64 (st + 176#64) (fun sz => dIdx.ult sz = true)
      (mRd64 (st + 168#64) fun itData =>
      mRd64 (itData + dIdx * 8#64) fun indType =>
      cCall1 Γc "lk_indtype_name" t1 i64 (indType, ()) fun nm =>
      cCall1 Γc "lk_indtype_type" t1 i64 (indType, ()) fun origTy =>
      mRd64 (st + 8#64) fun pool =>
      mRd64 (st + 16#64) fun env =>
      cCall1 Γc "lk_env_contains" t3 i32 (pool, env, nm, ()) fun cont1 m1 =>
        if cont1 ≠ 0#32 then cDec Γc rt 1#64 (fun m2 => Q (false, 4#32, ()) m2) m1
        else
          cCall1 Γc "lk_mk_rec_name" t2 i64 (rt, nm, ()) (fun recNm m2 =>
            if recNm = 0#64 then cDec Γc rt 1#64 (fun m3 => Q (false, 1#32, ()) m3) m2
            else
              (mRd64 (st + 8#64) fun pool2 =>
              mRd64 (st + 16#64) fun env2 =>
              cCall1 Γc "lk_env_contains" t3 i32 (pool2, env2, recNm, ()) fun cont2 m3 =>
                if cont2 ≠ 0#32 then
                  cDec Γc rt recNm (cDec Γc rt 1#64 fun m4 => Q (false, 4#32, ()) m4) m3
                else
                  cCall1 Γc "lk_expr_check_structural" t2 i32 (rt, origTy, ()) (fun rs m4 =>
                    if rs ≠ 0#32 then
                      cDec Γc rt recNm (cDec Γc rt 1#64 fun m5 =>
                        Q (false, lkIndMapStructRc rs, ()) m5) m4
                    else
                      cCall1 Γc "lk_ind_check_no_mvar_fvar" t1 i32 (origTy, ()) (fun mv m5 =>
                        if mv ≠ 0#32 then
                          cDec Γc rt recNm (cDec Γc rt 1#64 fun m6 => Q (false, mv, ()) m6) m5
                        else
                          (mRd64 (st + 72#64) fun lps =>
                          cCall Γc "lean__add_inductive_fn__tc_check" t4 tExpE
                            (rt, st, origTy, lps, ()) fun (okC, chk, errC, ()) m6 =>
                            if okC = false then
                              cDec Γc rt recNm
                                (cDec Γc rt 1#64 fun m7 => Q (false, errC, ()) m7) m6
                            else
                              (mRd64 (st + 144#64) fun niP =>
                              mWr64 (niP + dIdx * 8#64) 0#64 <|
                              cCall Γc "lean__add_inductive_fn__whnf" t3 tExpE
                                (rt, st, origTy, ()) fun (okW, ty0, errW, ()) m7 =>
                                if okW = false then
                                  cDec Γc rt chk (cDec Γc rt recNm
                                    (cDec Γc rt 1#64 fun m8 => Q (false, errW, ()) m8)) m7
                                else
                                  mFuel (fun np => lkCheckIndPiLoop Γc rt st dIdx chk recNm Q
                                    (fun ty i => lkCheckIndAfterPi Γc rt st indType nm dIdx chk
                                      recNm ty i Q (lkCheckIndTypesLoop Γc rt st Q n (dIdx + 1#64)))
                                    np ty0 0#64) m7) m6) m5) m4) m3) m2) m1) m

/-- Exact WP contract for `lean::add_inductive_fn::check_inductive_types`. -/
@[expose] def lkAddIndCheckTypesSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, st, ()) m Q _ =>
    mRd64 (st + 72#64) (fun lps =>
    cCall1 Γc "lk_level_lparams_to_levels" t2 i64 (rt, lps, ()) fun lvls m1 =>
      if lvls = 0#64 then Q (false, 1#32, ()) m1
      else
        (mRd64 (st + 104#64) fun oldLvls =>
        cDec Γc rt oldLvls <|
        mWr64 (st + 104#64) lvls <|
        mFuel fun n => lkCheckIndTypesLoop Γc rt st Q n 0#64) m1) m

theorem lean__add_inductive_fn__check_inductive_types_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndCheckTypesSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__check_inductive_types.body xs m Q X := by
  dsimp [lean__add_inductive_fn__check_inductive_types]; rintro ⟨rt, st, ⟨⟩⟩ m Q X hs
  unfold Func.wp lean__add_inductive_fn__check_inductive_types_body
  dsimp only [lkAddIndCheckTypesSpec] at hs
  mrd hs lps; cs1 hsub hs lvls
  by_cases hl : lvls = 0#64
  · rw [ite_eq_left hl] at hs; subst hl; fg_close
  rw [ite_eq_right hl] at hs; fga
  mrd hs oldLvls; cdc hsub hs; mwr hs
  rcases hs with ⟨n0, hL0⟩; fsteps_straight
  refine wp_while_record (ts := [i64]) (α := Nat × BitVec 64)
    (fun s => (s.2, ())) (fun s => s.1) (fun _ => True)
    (fun s m1 => lkCheckIndTypesLoop Γc rt st Q s.1 s.2 m1)
    emp (fun _L hL => hL (n0, 0#64) _ trivial (by simpa [sep_emp] using hL0))
    fun _L ⟨k, dIdx⟩ m1 _ hI ih => ?_
  rw [sep_emp] at hI
  cases k with
  | zero =>
    clear ih; dsimp only [lkCheckIndTypesLoop] at hI
    mguard hI; cdc hsub hI; cret
  | succ k' =>
    dsimp only [lkCheckIndTypesLoop] at hI
    mguard hI; mrd hI itData; mrd hI indType; cs1 hsub hI nm
    cs1 hsub hI origTy; mrd hI pool; mrd hI env; cs1 hsub hI cont1
    by_cases hc1 : cont1 ≠ 0#32
    · rw [ite_eq_left hc1] at hI; clear ih; fg; cdc hsub hI; cret
    rw [ite_eq_right hc1] at hI; cnot hc1; fg; cs1 hsub hI recNm
    by_cases hrn : recNm = 0#64
    · rw [ite_eq_left hrn] at hI; subst hrn; clear ih; fga; cdc hsub hI; cret
    rw [ite_eq_right hrn] at hI; fga
    mrd hI pool2; mrd hI env2; cs1 hsub hI cont2
    by_cases hc2 : cont2 ≠ 0#32
    · rw [ite_eq_left hc2] at hI; clear ih; fg; cdc hsub hI; cdc hsub hI; cret
    rw [ite_eq_right hc2] at hI; cnot hc2; fg; cs1 hsub hI rs
    by_cases hrs : rs ≠ 0#32
    · rw [ite_eq_left hrs] at hI; clear ih; unfold lkIndMapStructRc at hI
      by_cases h15 : rs = 15#32
      · rw [ite_eq_left h15] at hI; subst h15; fga; cdc hsub hI; cdc hsub hI; cret
      rw [ite_eq_right h15] at hI
      by_cases h45 : rs = 4#32 ∨ rs = 5#32
      · rw [ite_eq_left h45] at hI
        rcases h45 with rfl | rfl <;> (fga; cdc hsub hI; cdc hsub hI; cret)
      rw [ite_eq_right h45] at hI
      have h4n : rs ≠ 4#32 := fun h => h45 (Or.inl h)
      have h5n : rs ≠ 5#32 := fun h => h45 (Or.inr h)
      fga; cdc hsub hI; cdc hsub hI; cret
    rw [ite_eq_right hrs] at hI; cnot hrs; fga; cs1 hsub hI mv
    by_cases hmv : mv ≠ 0#32
    · rw [ite_eq_left hmv] at hI; clear ih; fga; cdc hsub hI; cdc hsub hI; cret
    rw [ite_eq_right hmv] at hI; cnot hmv; fga
    mrd hI lps; cstepE hsub hI okC chk errC
    cases okC
    · simp only [↓reduceIte] at hI; clear ih; fga; cdc hsub hI; cdc hsub hI; cret
    simp only [Bool.true_eq_false, ↓reduceIte] at hI; fga
    mrd hI niP; mwr hI; cstepE hsub hI okW ty0 errW
    cases okW
    · simp only [↓reduceIte] at hI; clear ih; fga; cdc hsub hI; cdc hsub hI; cdc hsub hI; cret
    simp only [Bool.true_eq_false, ↓reduceIte] at hI
    rcases hI with ⟨np0, hP0⟩; fgn
    refine wp_join_state (ts := [.bool, i64, i32]) (α := Unit)
      (fun _ => (false, 0#64, 0#32, ()))
      (fun _ m2 => lkCheckIndPiLoop Γc rt st dIdx chk recNm Q
        (fun ty i => lkCheckIndAfterPi Γc rt st indType nm dIdx chk recNm ty i Q
          (lkCheckIndTypesLoop Γc rt st Q k' (dIdx + 1#64)))
        np0 ty0 0#64 m2)
      (fun _Jm _ m2 hP0' => ?_)
      (fun Jm hJm => by have := hJm () _ hP0; clear hJm ih; fga; exact this)
    fsteps_straight
    refine wp_while_record (ts := [i64, i64]) (α := Nat × BitVec 64 × BitVec 64)
      (fun s => (s.2.2, s.2.1, ())) (fun s => s.1) (fun _ => True)
      (fun s m3 => lkCheckIndPiLoop Γc rt st dIdx chk recNm Q
        (fun ty i => lkCheckIndAfterPi Γc rt st indType nm dIdx chk recNm ty i Q
          (lkCheckIndTypesLoop Γc rt st Q k' (dIdx + 1#64)))
        s.1 s.2.1 s.2.2 m3)
      emp (fun _LP hLP => hLP (np0, ty0, 0#64) _ trivial (by simpa [sep_emp] using hP0'))
      fun _LP ⟨kp, ty, i⟩ m3 _ hIP ihP => ?_
    rw [sep_emp] at hIP; rw [Blocks.get]
    cases kp with
    | zero =>
      clear ihP; cs1 hsub hIP tg; rcases hIP with ⟨htg, hIP⟩
      dsimp only [lkCheckIndAfterPi] at hIP; fgn; mrd hIP np
      by_cases hi : i ≠ np
      · rw [ite_eq_left hi] at hIP; clear ih
        fg; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
      rw [ite_eq_right hi] at hIP; cnot hi; fg; cstepE hsub hIP okS sortE errS
      cases okS
      · simp only [↓reduceIte] at hIP; clear ih
        fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
      simp only [Bool.true_eq_false, ↓reduceIte] at hIP; fga; cs1 hsub hIP lvl
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun itImp m3 => lkCheckIndAfterImp Γc rt st indType nm dIdx sortE lvl ty chk recNm itImp Q
          (lkCheckIndTypesLoop Γc rt st Q k' (dIdx + 1#64)) m3)
        (fun _J1 itImp m3 h1 => ?_) (fun J1 hJ1 => ?_)
      · dsimp only [lkCheckIndAfterImp] at h1; rw [Blocks.get]
        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
          (fun itLe m4 => lkCheckIndAfterLe Γc rt st nm dIdx sortE lvl ty chk recNm itImp itLe Q
            (lkCheckIndTypesLoop Γc rt st Q k' (dIdx + 1#64)) m4)
          (fun _J2 itLe m4 h2 => ?_) (fun J2 hJ2 => ?_)
        · dsimp only [lkCheckIndAfterLe] at h2; rw [Blocks.get]
          refine wp_join_state0 (α := Unit)
            (fun _ m5 => lkCheckIndAfterSortFlags Γc rt st nm sortE ty chk recNm Q
              (lkCheckIndTypesLoop Γc rt st Q k' (dIdx + 1#64)) m5)
            (fun _Jd _ m5 hD => ?_) (fun Jd hJd => ?_)
          · dsimp only [lkCheckIndAfterSortFlags] at hD
            mrd hD lvls; cs0 hsub hD; cs0 hsub hD; mrd hD lvls2; cs1 hsub hD ic
            by_cases hic : ic = 0#64
            · rw [ite_eq_left hic] at hD; subst hic; clear ih
              fga; cdc hsub hD; cdc hsub hD; cdc hsub hD; cdc hsub hD; cdc hsub hD; cret
            rw [ite_eq_right hic] at hD; fga; cs1 hsub hD okP
            by_cases hok : okP = 0#32
            · rw [ite_eq_left hok] at hD; subst hok; clear ih
              fg; cdc hsub hD; cdc hsub hD; cdc hsub hD; cdc hsub hD; cdc hsub hD
              cdc hsub hD; cret
            rw [ite_eq_right hok] at hD; fg
            cdc hsub hD; cdc hsub hD; cdc hsub hD; cdc hsub hD; cdc hsub hD
            fsteps_straight
            exact ih (k', dIdx + 1#64) _ (Nat.lt_succ_self k') trivial (by rw [sep_emp]; exact hD)
          · by_cases hd0 : dIdx = 0#64
            · rw [ite_eq_left hd0] at h2; subst hd0; fgn
              cs0 hsub h2; mrd h2 oR; cdc hsub h2; mwr h2; mrd h2 r1; cs1 hsub h2 nz
              by_cases hnz : nz = 2#32
              · rw [ite_eq_left hnz] at h2; subst hnz; clear ih hJd
                fg; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
              rw [ite_eq_right hnz] at h2; fgn; mwr h2; mwr h2; mwr h2; fsteps_straight
              refine wp_join_state0 (α := Unit)
                (fun _ m5 => lkCheckIndAfterSortFlags Γc rt st nm sortE ty chk recNm Q
                  (lkCheckIndTypesLoop Γc rt st Q k' (0#64 + 1#64)) m5)
                (fun _ _ m5 h => hJd () m5 h) (fun Jimp hJimp => ?_)
              mrd h2 imp2
              by_cases himp : imp2 ≠ 0#32
              · rw [ite_eq_left himp] at h2; fgn; mrd h2 r2; cs1 hsub h2 z
                by_cases hz2 : z = 2#32
                · rw [ite_eq_left hz2] at h2; subst hz2; clear ih hJd hJimp
                  fg; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
                rw [ite_eq_right hz2] at h2
                by_cases hz0 : z = 0#32
                · rw [ite_eq_left hz0] at h2; subst hz0; clear ih hJd hJimp
                  fga; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
                rw [ite_eq_right hz0] at h2
                have := hJimp () _ h2; clear hJimp hJd ih; fg_close
              · rw [ite_eq_right himp] at h2; cnot himp
                have := hJimp () _ h2; clear hJimp hJd ih; fg_close
            · rw [ite_eq_right hd0] at h2; fgn
              mrd h2 pool; mrd h2 resLvl; cs1 hsub h2 eq
              by_cases heq2 : eq = 2#32
              · rw [ite_eq_left heq2] at h2; subst heq2; clear ih hJd
                fg; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
              rw [ite_eq_right heq2] at h2
              by_cases heq0 : eq = 0#32
              · rw [ite_eq_left heq0] at h2; subst heq0; clear ih hJd
                fga; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
              rw [ite_eq_right heq0] at h2; fga; mrd h2 sImp
              by_cases hni : itImp ≠ sImp
              · rw [ite_eq_left hni] at h2; clear ih hJd
                fg; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
              · rw [ite_eq_right hni] at h2; cnot hni; fg; mrd h2 sLe
                by_cases hnl : itLe ≠ sLe
                · rw [ite_eq_left hnl] at h2; clear ih hJd
                  fg; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cdc hsub h2; cret
                · rw [ite_eq_right hnl] at h2; cnot hnl
                  have := hJd () _ h2; clear hJd ih; fg_close
        · cs1 hsub h1 rawLe
          by_cases hle : rawLe ≠ 0#32
          · rw [ite_eq_left hle] at h1; have := hJ2 1#32 _ h1; clear hJ2 ih; fg_close
          · rw [ite_eq_right hle] at h1; cnot hle; have := hJ2 0#32 _ h1; clear hJ2 ih; fg_close
      · cs1 hsub hIP rawImp
        by_cases himp : rawImp ≠ 0#32
        · rw [ite_eq_left himp] at hIP; have := hJ1 1#32 _ hIP; clear hJ1 ih; fg_close
        · rw [ite_eq_right himp] at hIP; cnot himp; have := hJ1 0#32 _ hIP; clear hJ1 ih; fg_close
    | succ kp' =>
      cs1 hsub hIP tg; rcases hIP with ⟨rfl, hIP⟩; fgn
      refine wp_join_state (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.2, s.1, ()))
        (fun s m3 => lkCheckIndPiStepTail Γc rt st chk recNm s.1 s.2 Q
          (lkCheckIndPiLoop Γc rt st dIdx chk recNm Q
            (fun ty i => lkCheckIndAfterPi Γc rt st indType nm dIdx chk recNm ty i Q
              (lkCheckIndTypesLoop Γc rt st Q k' (dIdx + 1#64)))
            kp') m3)
        (fun _Jt ⟨tyN, iN⟩ m3 hT => ?_) (fun Jt hJt => ?_)
      · dsimp only [lkCheckIndPiStepTail] at hT; rw [Blocks.get]
        cstepE hsub hT okW2 nw errW2
        cases okW2
        · simp only [↓reduceIte] at hT; clear ih ihP
          fga; cdc hsub hT; cdc hsub hT; cdc hsub hT; cdc hsub hT; cret
        simp only [Bool.true_eq_false, ↓reduceIte] at hT; fga; cdc hsub hT; fsteps_straight
        exact ihP (kp', nw, iN) _ (Nat.lt_succ_self kp') trivial (by rw [sep_emp]; exact hT)
      · mrd hIP np
        by_cases hlt : i.ult np = true
        · rw [ite_eq_left hlt] at hIP
          have hlt' : i.toNat < np.toNat := by simpa [BitVec.ult] using hlt
          by_cases hd0 : dIdx = 0#64
          · rw [ite_eq_left hd0] at hIP; subst hd0; fga; cs1 hsub hIP param
            by_cases hp0 : param = 0#64
            · rw [ite_eq_left hp0] at hIP; subst hp0; clear ih ihP hJt
              fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
            rw [ite_eq_right hp0] at hIP; fga; cs1 hsub hIP okP
            by_cases hok : okP = 0#32
            · rw [ite_eq_left hok] at hIP; subst hok; clear ih ihP hJt
              fg; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
            rw [ite_eq_right hok] at hIP; fg; cs1 hsub hIP body; cs1 hsub hIP inst
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at hIP; subst hi0; clear ih ihP hJt
              fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
            rw [ite_eq_right hi0] at hIP; fga; cdc hsub hIP; cdc hsub hIP
            have := hJt (inst, i + 1#64) _ hIP; clear hJt ih ihP; fg_close
          · rw [ite_eq_right hd0] at hIP; fg; fg
            cs1 hsub hIP dom; mrd hIP pData; mrd hIP pi; cs1 hsub hIP pFv; cs1 hsub hIP pTy
            cstepB hsub hIP okD deq errD
            cases okD
            · simp only [↓reduceIte] at hIP; clear ih ihP hJt
              fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
            simp only [Bool.true_eq_false, ↓reduceIte] at hIP; fg
            cases deq
            · simp only [↓reduceIte] at hIP; clear ih ihP hJt
              fg; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
            simp only [Bool.true_eq_false, ↓reduceIte] at hIP; fg
            cs1 hsub hIP body; mrd hIP pData2; mrd hIP pi2; cs1 hsub hIP inst
            by_cases hi0 : inst = 0#64
            · rw [ite_eq_left hi0] at hIP; subst hi0; clear ih ihP hJt
              fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
            rw [ite_eq_right hi0] at hIP; fga; cdc hsub hIP
            have := hJt (inst, i + 1#64) _ hIP; clear hJt ih ihP; fg_close
        · rw [ite_eq_right hlt] at hIP
          have hltF' : ¬ i.toNat < np.toNat := by simpa [BitVec.ult] using hlt
          fga; cs1 hsub hIP loc
          by_cases hl0 : loc = 0#64
          · rw [ite_eq_left hl0] at hIP; subst hl0; clear ih ihP hJt
            fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
          rw [ite_eq_right hl0] at hIP; fga; cs1 hsub hIP body; cs1 hsub hIP inst
          by_cases hi0 : inst = 0#64
          · rw [ite_eq_left hi0] at hIP; subst hi0; clear ih ihP hJt
            fga; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cdc hsub hIP; cret
          rw [ite_eq_right hi0] at hIP; fga
          cdc hsub hIP; mrd hIP niP; mrd hIP niP2; mrd hIP curNi; mwr hIP; cdc hsub hIP
          have := hJt (inst, i) _ hIP; clear hJt ih ihP; fg_close

end

private theorem lkIndWp5_std3_bundle : True := by
  let _ := @envFold_ok
  let _ := @lk_ind_state_new_wp
  let _ := @lean__add_inductive_fn__is_valid_ind_app_i_wp
  let _ := @lean__add_inductive_fn__get_I_indices_wp
  let _ := @lean__add_inductive_fn__is_rec_argument_wp
  let _ := @lean__add_inductive_fn__declare_inductive_types_as_axioms_wp
  let _ := @lean__add_inductive_fn__declare_inductive_types_wp
  let _ := @lean__add_inductive_fn__declare_constructors_wp
  let _ := @lean__add_inductive_fn__check_inductive_types_wp
  trivial

#assert_std3 lkIndWp5_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp5
