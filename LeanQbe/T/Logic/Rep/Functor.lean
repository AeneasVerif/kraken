/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Tup
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.Logic.MemLemmas

/-!
# Higher-Order Functor, Comparator, and Fold Specifications (`Logic.Rep.Functor`)

Zero-meta representation-polymorphic specifications for C++0 higher-order templates, stateful
callbacks, composed functors, comparators, and variadic comma-folds:
* `FunctorSpec γ α β σ`: unifies stateless functors (`ofPure`), pointer-capturing `const` functors
  (`ofConst` with external heap `extState`, `fixedPtrFunRep`), mutating `.sroa`/by-ref functors
  (`ofMutPure`), and higher-order composed functors (`comp`, `adaptFun`).
* `StrictTotalOrder` & `CmpSpec γ α`: strict weak ordering comparator bundles (`bvOrder`,
  `lexOrder`, `pullbackOrder`, `u32Lt`, `u64Lt`, `cmpSpec`).
* `FnPtrRep`, `ErasedCallableRep`, & `CallableRep`: unified callable representations covering both
  direct `FunctorSpec`s and `CallTable` indirect callables (`Env.HasTable`/`Env.HasUniformTable`).
* Multi-ABI `LeanQbe.T.Spec` bridges matching `ClassRaiiLower`: `constVoidSpec`,
  `mutSroaVoidSpec`, `mutRefVoidSpec`, `constValSpec`, `mutSroaValSpec`, and `mutRefValSpec`
  (across `.regHandle`, `.sroa`, and `.memOnly` via `Rep.outSlot` and `Rep.retPost`).
* `FoldRel`, `MapRel`, `AccFoldRel`, `PackFoldRel` (over `RepPack`), and polymorphic template
  contracts (`forEachConstSpec`, `forEachMutSroaSpec`, `forEachRefSpec`, `mapSpanConstSpec`,
  `foldSpanSpec`, `applyAllRefSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Core Exposed Structures, Combinators & Multi-ABI Higher-Order Contracts -/

@[expose] public section

/-- Higher-order callable specification: functor `c : γ` (`rFun`), argument `a : α` (`rArg`),
return `b : β` (`rRet`), and ambient external heap state `s : σ` (`extState`). -/
structure FunctorSpec (γ α β σ : Type) where
  rFun     : Rep γ
  rArg     : Rep α
  rRet     : Rep β
  extState : σ → Mem 64 → Prop
  hasPre   : Bool := false
  pre      : γ → α → σ → Prop := fun _ _ _ => True
  pre_true : hasPre = false → ∀ c a s, pre c a s := by intro _ _ _ _; trivial
  step     : γ → α → σ → γ → β → σ → Prop

/-- True when every transition of `F` leaves the functor value `c : γ` unchanged (`const`). -/
def FunctorSpec.IsConst {γ α β σ : Type} (F : FunctorSpec γ α β σ) : Prop :=
  ∀ c a s c' b s', F.step c a s c' b s' → c' = c

/-- Existentially erase the return value of `F.step` for sequence precondition tracking. -/
def FunctorSpec.AnyStep {γ α β σ : Type} (F : FunctorSpec γ α β σ) :
    γ → α → σ → γ → σ → Prop :=
  fun c a s c' s' => ∃ b, F.step c a s c' b s'

/-- Void-callback step projection `(c, a, s) ↦ (c', s')` for `Unit`-returning functors. -/
def FunctorSpec.VoidStep {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    γ → α → σ → γ → σ → Prop :=
  fun c a s c' s' => F.step c a s c' () s'

/-- Sequential fold relation threading `(c, s)` left-to-right across `xs : List α`. -/
inductive FoldRel {γ α σ : Type} (step : γ → α → σ → γ → σ → Prop) :
    List α → γ → σ → γ → σ → Prop
  | nil {c : γ} {s : σ} : FoldRel step [] c s c s
  | cons {c c₁ c₂ : γ} {x : α} {xs : List α} {s s₁ s₂ : σ} :
      step c x s c₁ s₁ → FoldRel step xs c₁ s₁ c₂ s₂ →
      FoldRel step (x :: xs) c s c₂ s₂

/-- Relational map threading `(c, s)` across `xs : List α` to produce `ys : List β`. -/
inductive MapRel {γ α β σ : Type} (step : γ → α → σ → γ → β → σ → Prop) :
    List α → List β → γ → σ → γ → σ → Prop
  | nil {c : γ} {s : σ} : MapRel step [] [] c s c s
  | cons {c c₁ c₂ : γ} {x : α} {xs : List α} {y : β} {ys : List β} {s s₁ s₂ : σ} :
      step c x s c₁ y s₁ → MapRel step xs ys c₁ s₁ c₂ s₂ →
      MapRel step (x :: xs) (y :: ys) c s c₂ s₂

/-- Relational left-fold threading `(b, s)` left-to-right across `xs : List α`. -/
inductive AccFoldRel {γ α β σ : Type}
    (step : γ → β × α → σ → γ → β → σ → Prop) :
    List α → γ → β → σ → β → σ → Prop
  | nil {c : γ} {b : β} {s : σ} : AccFoldRel step [] c b s b s
  | cons {c : γ} {x : α} {xs : List α} {b₀ b₁ b₂ : β} {s₀ s₁ s₂ : σ} :
      step c (b₀, x) s₀ c b₁ s₁ →
      AccFoldRel step xs c b₁ s₁ b₂ s₂ →
      AccFoldRel step (x :: xs) c b₀ s₀ b₂ s₂

/-- Sequence-wide precondition for running `F` across `xs` (reduces definitionally to `True`
when `F.hasPre = false`). -/
def FunctorSpec.seqPre {γ α β σ : Type} (F : FunctorSpec γ α β σ)
    (xs : List α) (c₀ : γ) (s₀ : σ) : Prop :=
  if F.hasPre then
    ∀ (k : Nat) (hk : k < xs.length) (c : γ) (s : σ),
      FoldRel F.AnyStep (xs.take k) c₀ s₀ c s → F.pre c (xs[k]'hk) s
  else
    True

/-- Build a total `const` functor (`c' = c`, e.g. `Adder`, `DefaultLess`, `AddConst`). -/
def FunctorSpec.ofConst {γ α β σ : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β)
    (extState : σ → Mem 64 → Prop)
    (step : γ → α → σ → β → σ → Prop) : FunctorSpec γ α β σ where
  rFun := rFun
  rArg := rArg
  rRet := rRet
  extState := extState
  step := fun c a s c' b s' => c' = c ∧ step c a s b s'

/-- Build a `const` functor with an explicit per-call precondition `pre`. -/
def FunctorSpec.ofConstPre {γ α β σ : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β)
    (extState : σ → Mem 64 → Prop)
    (pre : γ → α → σ → Prop)
    (step : γ → α → σ → β → σ → Prop) : FunctorSpec γ α β σ where
  rFun := rFun
  rArg := rArg
  rRet := rRet
  extState := extState
  hasPre := true
  pre := pre
  pre_true := fun h => nomatch h
  step := fun c a s c' b s' => c' = c ∧ step c a s b s'

/-- Build a pure stateless or value-capturing functor (`σ = Unit`, `extState = emp`). -/
def FunctorSpec.ofPure {γ α β : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β)
    (fn : γ → α → β) : FunctorSpec γ α β Unit :=
  FunctorSpec.ofConst rFun rArg rRet (fun _ => emp) (fun c a _ b _ => b = fn c a)

/-- Build a pure stateful functor mutating its own state `c ↦ (fn c a).1` (`Stats`, `AccFunctor`).
-/
def FunctorSpec.ofMutPure {γ α β : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β)
    (fn : γ → α → γ × β) : FunctorSpec γ α β Unit where
  rFun := rFun
  rArg := rArg
  rRet := rRet
  extState := fun _ => emp
  step := fun c a _ c' b _ => (c', b) = fn c a

/-- Higher-order composition `G ∘ F` (`Compose<F, G>` / `pipe_val`) over `F.rFun.prod G.rFun` and
disjoint external heap `F.extState s.1 ⋆ G.extState s.2`. -/
def FunctorSpec.comp {γ₁ γ₂ α β δ σ₁ σ₂ : Type}
    (F : FunctorSpec γ₁ α β σ₁) (G : FunctorSpec γ₂ β δ σ₂) :
    FunctorSpec (γ₁ × γ₂) α δ (σ₁ × σ₂) where
  rFun := F.rFun.prod G.rFun
  rArg := F.rArg
  rRet := G.rRet
  extState := fun s => F.extState s.1 ⋆ G.extState s.2
  hasPre := F.hasPre || G.hasPre
  pre := fun fg a s =>
    F.pre fg.1 a s.1 ∧
      ∀ c₁' b s₁', F.step fg.1 a s.1 c₁' b s₁' → G.pre fg.2 b s.2
  pre_true := fun h fg a s =>
    ⟨F.pre_true (Bool.or_eq_false_iff.mp h).1 fg.1 a s.1,
      fun _ b _ _ => G.pre_true (Bool.or_eq_false_iff.mp h).2 fg.2 b s.2⟩
  step := fun fg a s fg' d s' =>
    ∃ b, F.step fg.1 a s.1 fg'.1 b s'.1 ∧ G.step fg.2 b s.2 fg'.2 d s'.2

/-- Rebind the functor representation `rFun'` along a model projection `proj : γ' → γ` (connecting
combinators like `F.comp G` to monomorphized `c0_rep_of_record!` records). -/
def FunctorSpec.adaptFun {γ γ' α β σ : Type} (F : FunctorSpec γ α β σ)
    (rFun' : Rep γ') (proj : γ' → γ) : FunctorSpec γ' α β σ where
  rFun := rFun'
  rArg := F.rArg
  rRet := F.rRet
  extState := F.extState
  hasPre := F.hasPre
  pre := fun c a s => F.pre (proj c) a s
  pre_true := fun h c a s => F.pre_true h (proj c) a s
  step := fun c a s c' b s' => F.step (proj c) a s (proj c') b s'

/-- Fixed-pointer 8-byte `.regHandle i64` representation for pointer-capturing `const` functors
bound to target cell `pTarget`. -/
@[reducible] def fixedPtrFunRep (pTarget : BitVec 64) : Rep Unit where
  size := 8
  align := 8
  abi := .regHandle i64
  atPtr := fun p _ => cell64 p pTarget
  argPred := fun vs _ => pureSep (vs.1 = pTarget)
  size_pos := by decide
  align_pos := by decide
  align_dvd_size := Nat.dvd_refl 8
  memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h

/-- Function-pointer handle `Rep Nat` (`1`-based `i32` tag into `tbl.targets`; `0#32` = null). -/
def FnPtrRep (tbl : CallTable) : Rep Nat where
  size := 4
  align := 4
  abi := .regHandle i32
  atPtr := fun p idx m =>
    idx < tbl.targets.length ∧ idx + 1 < 2 ^ 32 ∧ cell (t := i32) p (BitVec.ofNat 32 (idx + 1)) m
  argPred := fun vs idx =>
    pureSep (vs.1 ≠ 0#32 ∧ vs.1.toNat - 1 = idx ∧ idx < tbl.targets.length)
  size_pos := by decide
  align_pos := by decide
  align_dvd_size := Nat.dvd_refl 4
  memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h

/-- Type-erased callable `(tag, envPtr)` `Rep` (`.sroa [i32, i64]`, `16`B LP64 layout). -/
def ErasedCallableRep (tbl : CallTable) : Rep (Nat × BitVec 64) where
  size := 16
  align := 8
  abi := .sroa [i32, i64]
  atPtr := fun p v =>
    pureSep (v.1 < tbl.targets.length ∧ v.1 + 1 < 2 ^ 32) ⋆
      cell (t := i32) p (BitVec.ofNat 32 (v.1 + 1)) ⋆
      region (p + 4#64) 4 ⋆
      cell64 (p + 8#64) v.2
  argPred := fun vs v =>
    pureSep (vs.1 ≠ 0#32 ∧ vs.1.toNat - 1 = v.1 ∧ v.1 < tbl.targets.length ∧ vs.2.1 = v.2)
  size_pos := by decide
  align_pos := by decide
  align_dvd_size := ⟨2, rfl⟩
  memOnly_argPred := fun h _ _ => nomatch_sroa_memOnly h

/-- Unified callable representation covering static/monomorphized `FunctorSpec`s (`.direct`)
and closed-world `CallTable` indirect callables (`.indirect`). -/
inductive CallableRep (α β σ : Type) : Type 1
  | direct (γ : Type) (F : FunctorSpec γ α β σ) : CallableRep α β σ
  | indirect (tbl : CallTable) (rArg : Rep α) (rRet : Rep β)
      (extState : σ → Mem 64 → Prop) (step : Nat → α → σ → β → σ → Prop) :
      CallableRep α β σ

/-- Logical state type of a `CallableRep` (`γ` for `.direct`, `Nat` table index for `.indirect`).
-/
@[reducible] def CallableRep.StateTy {α β σ : Type} : CallableRep α β σ → Type
  | .direct γ _ => γ
  | .indirect _ _ _ _ _ => Nat

/-- Callable object representation (`F.rFun` for `.direct`, `FnPtrRep tbl` for `.indirect`). -/
def CallableRep.rCallable {α β σ : Type} : (C : CallableRep α β σ) → Rep C.StateTy
  | .direct _ F => F.rFun
  | .indirect tbl _ _ _ _ => FnPtrRep tbl

/-- Argument representation of a `CallableRep`. -/
def CallableRep.rArg {α β σ : Type} : CallableRep α β σ → Rep α
  | .direct _ F => F.rArg
  | .indirect _ rArg _ _ _ => rArg

/-- Return representation of a `CallableRep`. -/
def CallableRep.rRet {α β σ : Type} : CallableRep α β σ → Rep β
  | .direct _ F => F.rRet
  | .indirect _ _ rRet _ _ => rRet

/-- External state predicate of a `CallableRep`. -/
def CallableRep.extState {α β σ : Type} : CallableRep α β σ → σ → Mem 64 → Prop
  | .direct _ F => F.extState
  | .indirect _ _ _ ext _ => ext

/-- Lift any `CallableRep α β σ` uniformly to a `FunctorSpec C.StateTy α β σ`. -/
def CallableRep.toFunctorSpec {α β σ : Type} :
    (C : CallableRep α β σ) → FunctorSpec C.StateTy α β σ
  | .direct _ F => F
  | .indirect tbl rArg rRet extState step =>
    FunctorSpec.ofConst (FnPtrRep tbl) rArg rRet extState step

/-- Strict weak ordering comparator bundle (`DefaultLess<T>`, custom `Cmp` for `Sort<T, Cmp>`). -/
structure CmpSpec (γ α : Type) where
  rCmp        : Rep γ
  rElem       : Rep α
  lt          : γ → α → α → Bool
  irrefl      : ∀ c a, lt c a a = false
  asym        : ∀ c a b, lt c a b = true → lt c b a = false
  trans       : ∀ c a b d, lt c a b = true → lt c b d = true → lt c a d = true
  trans_equiv : ∀ c a b d,
    lt c a b = false → lt c b a = false →
    lt c b d = false → lt c d b = false →
    lt c a d = false ∧ lt c d a = false

/-- Contract for a `const` binary comparator `bool operator()(T a, T b) const` across all ABIs. -/
def CmpSpec.cmpSpec {γ α : Type} (C : CmpSpec γ α) :
    Spec (C.rCmp.abi.valTys ++ (C.rElem.abi.valTys ++ C.rElem.abi.valTys)) [.bool] :=
  fun args m Q _ =>
    let (cArgs, abArgs) := Tup.split args
    let (aArgs, bArgs) := Tup.split abArgs
    ∃ (c : γ) (a b : α) (R_fr : Mem 64 → Prop),
      (C.rCmp.argPred cArgs c ⋆ C.rElem.argPred aArgs a ⋆ C.rElem.argPred bArgs b ⋆ R_fr) m ∧
      ∀ ok m',
        ok = C.lt c a b →
        (C.rCmp.argPred cArgs c ⋆ C.rElem.argPred aArgs a ⋆ C.rElem.argPred bArgs b ⋆ R_fr) m' →
        Q (ok, ()) m'

/-- Contract for `void operator()(T a) const` (`__op_call__cval` / const `.sroa` / `.memOnly`). -/
def FunctorSpec.constVoidSpec {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    Spec (F.rFun.abi.valTys ++ F.rArg.abi.valTys) [] :=
  fun args m Q _ =>
    let (fArgs, aArgs) := Tup.split args
    ∃ (c : γ) (a : α) (s : σ) (R_fr : Mem 64 → Prop),
      F.pre c a s ∧
      (F.rFun.argPred fArgs c ⋆ F.rArg.argPred aArgs a ⋆ F.extState s ⋆ R_fr) m ∧
      ∀ s' m',
        F.step c a s c () s' →
        (F.rFun.argPred fArgs c ⋆ F.rArg.argPred aArgs a ⋆ F.extState s' ⋆ R_fr) m' →
        Q () m'

/-- Contract for mutating value/SROA `void operator()(T a)` (`__op_call__{val,sroa}` returning
updated functor registers `F.rFun.abi.valTys`). -/
def FunctorSpec.mutSroaVoidSpec {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    Spec (F.rFun.abi.valTys ++ F.rArg.abi.valTys) F.rFun.abi.valTys :=
  fun args m Q _ =>
    let (fArgs, aArgs) := Tup.split args
    ∃ (c : γ) (a : α) (s : σ) (R_fr : Mem 64 → Prop),
      F.pre c a s ∧
      (F.rFun.argPred fArgs c ⋆ F.rArg.argPred aArgs a ⋆ F.extState s ⋆ R_fr) m ∧
      ∀ fArgs' c' s' m',
        F.step c a s c' () s' →
        (F.rFun.argPred fArgs' c' ⋆ F.rArg.argPred aArgs a ⋆ F.extState s' ⋆ R_fr) m' →
        Q fArgs' m'

/-- Contract for by-reference `void operator()(T a)` (`F & f` / `__op_call__mem` updating `atPtr`).
-/
def FunctorSpec.mutRefVoidSpec {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    Spec (i64 :: F.rArg.abi.valTys) [] :=
  fun args m Q _ =>
    let pFun := args.1
    let aArgs := args.2
    ∃ (c : γ) (a : α) (s : σ) (R_fr : Mem 64 → Prop),
      F.pre c a s ∧
      (F.rFun.atPtr pFun c ⋆ F.rArg.argPred aArgs a ⋆ F.extState s ⋆ R_fr) m ∧
      ∀ c' s' m',
        F.step c a s c' () s' →
        (F.rFun.atPtr pFun c' ⋆ F.rArg.argPred aArgs a ⋆ F.extState s' ⋆ R_fr) m' →
        Q () m'

/-- Contract for value-returning `R operator()(T a) const` across `.regHandle`, `.sroa`, and
`.memOnly` returns (`Rep.outSlot` + `Rep.retPost`). -/
def FunctorSpec.constValSpec {γ α β σ : Type} (F : FunctorSpec γ α β σ) :
    Spec (F.rFun.abi.valTys ++ (F.rArg.abi.valTys ++ F.rRet.abi.outParamTys))
      F.rRet.abi.retTys :=
  fun args m Q _ =>
    let (fArgs, rest) := Tup.split args
    let (aArgs, outs) := Tup.split rest
    ∃ (c : γ) (a : α) (s : σ) (R_fr : Mem 64 → Prop),
      F.pre c a s ∧
      (F.rFun.argPred fArgs c ⋆ F.rArg.argPred aArgs a ⋆ F.rRet.outSlot outs ⋆
        F.extState s ⋆ R_fr) m ∧
      ∀ r m',
        F.rRet.retPost (F.rRet.outPtrOf outs)
          (fun b mp => ∃ s', (pureSep (F.step c a s c b s') ⋆
            F.rFun.argPred fArgs c ⋆ F.rArg.argPred aArgs a ⋆ F.extState s' ⋆ R_fr) mp) r m' →
        Q r m'

/-- Contract for mutating SROA `R operator()(T a)` returning updated functor registers
`F.rFun.abi.valTys` paired with `F.rRet` return (`Rep.outSlot` + `Rep.retPost`). -/
def FunctorSpec.mutSroaValSpec {γ α β σ : Type} (F : FunctorSpec γ α β σ) :
    Spec (F.rFun.abi.valTys ++ (F.rArg.abi.valTys ++ F.rRet.abi.outParamTys))
      (F.rFun.abi.valTys ++ F.rRet.abi.retTys) :=
  fun args m Q _ =>
    let (fArgs, rest) := Tup.split args
    let (aArgs, outs) := Tup.split rest
    ∃ (c : γ) (a : α) (s : σ) (R_fr : Mem 64 → Prop),
      F.pre c a s ∧
      (F.rFun.argPred fArgs c ⋆ F.rArg.argPred aArgs a ⋆ F.rRet.outSlot outs ⋆
        F.extState s ⋆ R_fr) m ∧
      ∀ r m',
        let (fArgs', bRegs) := Tup.split (as := F.rFun.abi.valTys) r
        (∃ c', F.rRet.retPost (F.rRet.outPtrOf outs)
          (fun b mp => ∃ s', (pureSep (F.step c a s c' b s') ⋆
            F.rFun.argPred fArgs' c' ⋆ F.rArg.argPred aArgs a ⋆
            F.extState s' ⋆ R_fr) mp) bRegs m') →
        Q r m'

/-- Contract for by-reference mutating `R operator()(T a)` (`F & f`) across `.regHandle`,
`.sroa`, and `.memOnly` returns (`Rep.outSlot` + `Rep.retPost`). -/
def FunctorSpec.mutRefValSpec {γ α β σ : Type} (F : FunctorSpec γ α β σ) :
    Spec (i64 :: (F.rArg.abi.valTys ++ F.rRet.abi.outParamTys)) F.rRet.abi.retTys :=
  fun args m Q _ =>
    let pFun := args.1
    let (aArgs, outs) := Tup.split args.2
    ∃ (c : γ) (a : α) (s : σ) (R_fr : Mem 64 → Prop),
      F.pre c a s ∧
      (F.rFun.atPtr pFun c ⋆ F.rArg.argPred aArgs a ⋆ F.rRet.outSlot outs ⋆
        F.extState s ⋆ R_fr) m ∧
      ∀ r m',
        F.rRet.retPost (F.rRet.outPtrOf outs)
          (fun b mp => ∃ c' s', (pureSep (F.step c a s c' b s') ⋆
            F.rFun.atPtr pFun c' ⋆ F.rArg.argPred aArgs a ⋆ F.extState s' ⋆ R_fr) mp) r m' →
        Q r m'

/-- Polymorphic contract for `for_each_fn<T, F>(span<const T> xs, F f)` (`const` functor `F`). -/
def forEachConstSpec {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    Spec (i64 :: i64 :: F.rFun.abi.valTys) [] :=
  fun args m Q _ =>
    let pData := args.1
    let len := args.2.1
    let fArgs := args.2.2
    ∃ (xs : List α) (c : γ) (s₀ : σ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧
      F.rArg.Fits pData xs.length ∧
      F.seqPre xs c s₀ ∧
      (arrayBy F.rArg pData xs ⋆ F.rFun.argPred fArgs c ⋆ F.extState s₀ ⋆ R_fr) m ∧
      ∀ s' m',
        FoldRel F.VoidStep xs c s₀ c s' →
        (arrayBy F.rArg pData xs ⋆ F.rFun.argPred fArgs c ⋆ F.extState s' ⋆ R_fr) m' →
        Q () m'

/-- Polymorphic contract for value/SROA-returning `for_each_mut<T, F>(span<const T> xs, F f)`
returning updated functor registers `F.rFun.abi.valTys`. -/
def forEachMutSroaSpec {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    Spec (i64 :: i64 :: F.rFun.abi.valTys) F.rFun.abi.valTys :=
  fun args m Q _ =>
    let pData := args.1
    let len := args.2.1
    let fArgs := args.2.2
    ∃ (xs : List α) (c₀ : γ) (s₀ : σ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧
      F.rArg.Fits pData xs.length ∧
      F.seqPre xs c₀ s₀ ∧
      (arrayBy F.rArg pData xs ⋆ F.rFun.argPred fArgs c₀ ⋆ F.extState s₀ ⋆ R_fr) m ∧
      ∀ fArgs' c' s' m',
        FoldRel F.VoidStep xs c₀ s₀ c' s' →
        (arrayBy F.rArg pData xs ⋆ F.rFun.argPred fArgs' c' ⋆ F.extState s' ⋆ R_fr) m' →
        Q fArgs' m'

/-- Polymorphic contract for `for_each_ref<T, F>(span<const T> xs, F & f)` (mutating `F` at `pFun`).
-/
def forEachRefSpec {γ α σ : Type} (F : FunctorSpec γ α Unit σ) :
    Spec [i64, i64, i64] [] :=
  fun (pData, len, pFun, ()) m Q _ =>
    ∃ (xs : List α) (c₀ : γ) (s₀ : σ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧
      F.rArg.Fits pData xs.length ∧
      F.seqPre xs c₀ s₀ ∧
      (arrayBy F.rArg pData xs ⋆ F.rFun.atPtr pFun c₀ ⋆ F.extState s₀ ⋆ R_fr) m ∧
      ∀ c' s' m',
        FoldRel F.VoidStep xs c₀ s₀ c' s' →
        (arrayBy F.rArg pData xs ⋆ F.rFun.atPtr pFun c' ⋆ F.extState s' ⋆ R_fr) m' →
        Q () m'

/-- Polymorphic contract for `map_span<T, U, F>(span<const T> xs, U * dst, F f)` writing mapped
elements into `region pDst (ROut.size * xs.length)` across all `Rep α` and `BytesRep β`. -/
def mapSpanConstSpec {γ α β σ : Type} (ROut : BytesRep β)
    (F : FunctorSpec γ α β σ) :
    Spec (i64 :: i64 :: i64 :: F.rFun.abi.valTys) [] :=
  fun args m Q _ =>
    let pIn := args.1
    let len := args.2.1
    let pOut := args.2.2.1
    let fArgs := args.2.2.2
    ∃ (xs : List α) (c : γ) (s₀ : σ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧
      F.rArg.Fits pIn xs.length ∧
      ROut.toRep.Fits pOut xs.length ∧
      F.seqPre xs c s₀ ∧
      (arrayBy F.rArg pIn xs ⋆ region pOut (ROut.size * xs.length) ⋆
        F.rFun.argPred fArgs c ⋆ F.extState s₀ ⋆ R_fr) m ∧
      ∀ (ys : List β) (s' : σ) m',
        MapRel F.step xs ys c s₀ c s' →
        (arrayBy F.rArg pIn xs ⋆ arrayBy ROut.toRep pOut ys ⋆
          F.rFun.argPred fArgs c ⋆ F.extState s' ⋆ R_fr) m' →
        Q () m'

/-- Polymorphic left-fold contract `fold_span<T, Acc, F>(span<const T> xs, Acc init, F f)`
returning the accumulated `β` via `F.rRet` (`Rep.outSlot` + `Rep.retPost`). -/
def foldSpanSpec {γ α β σ : Type} (rElem : Rep α) (F : FunctorSpec γ (β × α) β σ) :
    Spec (i64 :: i64 :: F.rRet.abi.valTys ++ (F.rFun.abi.valTys ++ F.rRet.abi.outParamTys))
      F.rRet.abi.retTys :=
  fun args m Q _ =>
    let pData := args.1
    let len := args.2.1
    let (initArgs, rest) := Tup.split args.2.2
    let (fArgs, outs) := Tup.split rest
    ∃ (xs : List α) (b₀ : β) (c : γ) (s₀ : σ) (R_fr : Mem 64 → Prop),
      len.toNat = xs.length ∧
      rElem.Fits pData xs.length ∧
      (F.hasPre = true →
        ∀ (k : Nat) (hk : k < xs.length) (b : β) (s : σ),
          AccFoldRel F.step (xs.take k) c b₀ s₀ b s → F.pre c (b, xs[k]'hk) s) ∧
      (arrayBy rElem pData xs ⋆ F.rRet.argPred initArgs b₀ ⋆ F.rFun.argPred fArgs c ⋆
        F.rRet.outSlot outs ⋆ F.extState s₀ ⋆ R_fr) m ∧
      ∀ r m',
        F.rRet.retPost (F.rRet.outPtrOf outs)
          (fun b' mp => ∃ s', (pureSep (AccFoldRel F.step xs c b₀ s₀ b' s') ⋆
            arrayBy rElem pData xs ⋆ F.rRet.argPred initArgs b₀ ⋆
            F.rFun.argPred fArgs c ⋆ F.extState s' ⋆ R_fr) mp) r m' →
        Q r m'

/-- Variadic comma-fold relation threading `(c, s)` sequentially across a `RepPack τ` (`Ts...`). -/
inductive PackFoldRel {γ σ : Type}
    (step : {α : Type} → Rep α → γ → α → σ → γ → σ → Prop) :
    {τ : Type} → RepPack τ → γ → τ → σ → γ → σ → Prop
  | nil {c : γ} {s : σ} : PackFoldRel step .nil c () s c s
  | cons {α β : Type} {R : Rep α} {ps : RepPack β}
      {c c₁ c₂ : γ} {a : α} {bs : β} {s s₁ s₂ : σ} :
      step R c a s c₁ s₁ → PackFoldRel step ps c₁ bs s₁ c₂ s₂ →
      PackFoldRel step (.cons R ps) c (a, bs) s c₂ s₂

/-- Polymorphic contract for C++17 variadic comma-fold `apply_all_ref(F & f, Ts... args)`
(`(f(args), ...)`), threading `F` at `pFun` and `extState` across arbitrary `P : RepPack τ`. -/
def applyAllRefSpec {γ σ τ : Type} (rFun : Rep γ) (extState : σ → Mem 64 → Prop)
    (step : {α : Type} → Rep α → γ → α → σ → γ → σ → Prop)
    (P : RepPack τ) : Spec (i64 :: P.valTys) [] :=
  fun args m Q _ =>
    let pFun := args.1
    let packArgs := args.2
    ∃ (c₀ : γ) (vals : τ) (s₀ : σ) (R_fr : Mem 64 → Prop),
      (rFun.atPtr pFun c₀ ⋆ P.argPred packArgs vals ⋆ extState s₀ ⋆ R_fr) m ∧
      ∀ c' s' m',
        PackFoldRel step P c₀ vals s₀ c' s' →
        (rFun.atPtr pFun c' ⋆ P.argPred packArgs vals ⋆ extState s' ⋆ R_fr) m' →
        Q () m'

end

/-! ## 2. Functor Composition, Fold Algebra, and Strict Weak Ordering Theorems -/

public section

theorem FunctorSpec.ofConst_isConst {γ α β σ : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β)
    (extState : σ → Mem 64 → Prop) (step : γ → α → σ → β → σ → Prop) :
    (FunctorSpec.ofConst rFun rArg rRet extState step).IsConst :=
  fun _ _ _ _ _ _ h => h.1

theorem FunctorSpec.ofConstPre_isConst {γ α β σ : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β)
    (extState : σ → Mem 64 → Prop) (pre : γ → α → σ → Prop)
    (step : γ → α → σ → β → σ → Prop) :
    (FunctorSpec.ofConstPre rFun rArg rRet extState pre step).IsConst :=
  fun _ _ _ _ _ _ h => h.1

theorem FunctorSpec.ofPure_isConst {γ α β : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β) (fn : γ → α → β) :
    (FunctorSpec.ofPure rFun rArg rRet fn).IsConst :=
  fun _ _ _ _ _ _ h => h.1

@[simp] theorem FunctorSpec.ofPure_step_iff {γ α β : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β) (fn : γ → α → β)
    (c c' : γ) (a : α) (b : β) (u u' : Unit) :
    (FunctorSpec.ofPure rFun rArg rRet fn).step c a u c' b u' ↔ c' = c ∧ b = fn c a :=
  Iff.rfl

@[simp] theorem FunctorSpec.ofMutPure_step_iff {γ α β : Type}
    (rFun : Rep γ) (rArg : Rep α) (rRet : Rep β) (fn : γ → α → γ × β)
    (c c' : γ) (a : α) (b : β) (u u' : Unit) :
    (FunctorSpec.ofMutPure rFun rArg rRet fn).step c a u c' b u' ↔ (c', b) = fn c a :=
  Iff.rfl

theorem FunctorSpec.comp_isConst {γ₁ γ₂ α β δ σ₁ σ₂ : Type}
    {F : FunctorSpec γ₁ α β σ₁} {G : FunctorSpec γ₂ β δ σ₂}
    (hF : F.IsConst) (hG : G.IsConst) : (F.comp G).IsConst := by
  intro fg a s fg' d s' hStep
  rcases fg with ⟨c₁, c₂⟩
  rcases s with ⟨s₁, s₂⟩
  rcases fg' with ⟨c₁', c₂'⟩
  rcases s' with ⟨s₁', s₂'⟩
  rcases hStep with ⟨b, h₁, h₂⟩
  cases hF c₁ a s₁ c₁' b s₁' h₁
  cases hG c₂ b s₂ c₂' d s₂' h₂
  rfl

theorem FunctorSpec.adaptFun_isConst {γ γ' α β σ : Type}
    {F : FunctorSpec γ α β σ} (rFun' : Rep γ') (proj : γ' → γ)
    (hInj : ∀ x y, proj x = proj y → x = y) (hF : F.IsConst) :
    (F.adaptFun rFun' proj).IsConst :=
  fun c a s c' b s' h => hInj c' c (hF (proj c) a s (proj c') b s' h)

theorem FunctorSpec.comp_ofPure_step_iff {γ₁ γ₂ α β δ : Type}
    (rF₁ : Rep γ₁) (rF₂ : Rep γ₂) (rA : Rep α) (rB : Rep β) (rD : Rep δ)
    (fn₁ : γ₁ → α → β) (fn₂ : γ₂ → β → δ)
    (fg fg' : γ₁ × γ₂) (a : α) (d : δ) (s s' : Unit × Unit) :
    ((FunctorSpec.ofPure rF₁ rA rB fn₁).comp (FunctorSpec.ofPure rF₂ rB rD fn₂)).step
        fg a s fg' d s' ↔
      fg' = fg ∧ d = fn₂ fg.2 (fn₁ fg.1 a) := by
  dsimp only [FunctorSpec.comp, FunctorSpec.ofPure, FunctorSpec.ofConst]
  constructor
  · rintro ⟨b, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    exact ⟨Prod.ext h1 h2, rfl⟩
  · rintro ⟨hfg, hd⟩
    subst fg'; subst d
    exact ⟨fn₁ fg.1 a, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem FunctorSpec.seqPre_at {γ α β σ : Type} (F : FunctorSpec γ α β σ)
    {xs : List α} {c₀ c : γ} {s₀ s : σ} {k : Nat} (hk : k < xs.length)
    (hSeq : F.seqPre xs c₀ s₀)
    (hPref : FoldRel F.AnyStep (xs.take k) c₀ s₀ c s) :
    F.pre c (xs[k]'hk) s := by
  dsimp only [FunctorSpec.seqPre] at hSeq
  split at hSeq
  · exact hSeq k hk c s hPref
  · rename_i hFalse
    exact F.pre_true (Bool.eq_false_iff.mpr hFalse) c (xs[k]'hk) s

theorem FoldRel.append {γ α σ : Type} {step : γ → α → σ → γ → σ → Prop}
    {xs ys : List α} {c₀ c₁ c₂ : γ} {s₀ s₁ s₂ : σ}
    (h₁ : FoldRel step xs c₀ s₀ c₁ s₁) (h₂ : FoldRel step ys c₁ s₁ c₂ s₂) :
    FoldRel step (xs ++ ys) c₀ s₀ c₂ s₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem FoldRel.snoc {γ α σ : Type} {step : γ → α → σ → γ → σ → Prop}
    {xs : List α} {x : α} {c₀ c₁ c₂ : γ} {s₀ s₁ s₂ : σ}
    (h₁ : FoldRel step xs c₀ s₀ c₁ s₁) (h₂ : step c₁ x s₁ c₂ s₂) :
    FoldRel step (xs ++ [x]) c₀ s₀ c₂ s₂ :=
  h₁.append (.cons h₂ .nil)

theorem FoldRel.take_zero {γ α σ : Type} {step : γ → α → σ → γ → σ → Prop}
    (xs : List α) (c : γ) (s : σ) :
    FoldRel step (xs.take 0) c s c s :=
  .nil

theorem FoldRel.take_succ {γ α σ : Type} {step : γ → α → σ → γ → σ → Prop}
    {xs : List α} {k : Nat} (hk : k < xs.length)
    {c₀ c₁ c₂ : γ} {s₀ s₁ s₂ : σ}
    (hPref : FoldRel step (xs.take k) c₀ s₀ c₁ s₁)
    (hStep : step c₁ (xs[k]'hk) s₁ c₂ s₂) :
    FoldRel step (xs.take (k + 1)) c₀ s₀ c₂ s₂ := by
  rw [List.take_succ_eq_append_getElem hk]
  exact hPref.snoc hStep

theorem FoldRel.void_to_any {γ α σ : Type} (F : FunctorSpec γ α Unit σ)
    {xs : List α} {c₀ c₁ : γ} {s₀ s₁ : σ}
    (h : FoldRel F.VoidStep xs c₀ s₀ c₁ s₁) :
    FoldRel F.AnyStep xs c₀ s₀ c₁ s₁ := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih => exact .cons ⟨(), hs⟩ ih

theorem FoldRel.const_eq {γ α σ : Type} {F : FunctorSpec γ α Unit σ}
    (hConst : F.IsConst) {xs : List α} {c₀ c₁ : γ} {s₀ s₁ : σ}
    (h : FoldRel F.VoidStep xs c₀ s₀ c₁ s₁) : c₁ = c₀ := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans (hConst _ _ _ _ () _ hs)

theorem FoldRel.det_const_iff {γ α σ : Type} {step : γ → α → σ → γ → σ → Prop}
    (f : γ → α → σ → σ)
    (hDet : ∀ c a s c' s', step c a s c' s' ↔ c' = c ∧ s' = f c a s)
    (xs : List α) (c c' : γ) (s₀ s' : σ) :
    FoldRel step xs c s₀ c' s' ↔
      c' = c ∧ s' = xs.foldl (fun acc a => f c a acc) s₀ := by
  induction xs generalizing s₀ with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨hc, hs⟩
      subst c'; subst s'
      exact .nil
  | cons x xs ih =>
    simp only [List.foldl_cons]
    constructor
    · intro h
      cases h with
      | cons hs hrest =>
        obtain ⟨hc₁, hs₁⟩ := (hDet _ _ _ _ _).mp hs
        rw [hc₁, hs₁] at hrest
        exact (ih (f c x s₀)).mp hrest
    · rintro ⟨hc, hs⟩
      subst c'; subst s'
      exact .cons ((hDet c x s₀ c (f c x s₀)).mpr ⟨rfl, rfl⟩)
        ((ih (f c x s₀)).mpr ⟨rfl, rfl⟩)

theorem FoldRel.det_mut_iff {γ α : Type} {step : γ → α → Unit → γ → Unit → Prop}
    (f : γ → α → γ)
    (hDet : ∀ c a u c' u', step c a u c' u' ↔ c' = f c a)
    (xs : List α) (c₀ c' : γ) :
    FoldRel step xs c₀ () c' () ↔ c' = xs.foldl f c₀ := by
  induction xs generalizing c₀ with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro hc; subst c'; exact .nil
  | cons x xs ih =>
    simp only [List.foldl_cons]
    constructor
    · intro h
      cases h with
      | cons hs hrest =>
        have hc₁ := (hDet _ _ _ _ _).mp hs
        rw [hc₁] at hrest
        exact (ih (f c₀ x)).mp hrest
    · intro hc
      subst c'
      exact .cons ((hDet c₀ x () (f c₀ x) ()).mpr rfl) ((ih (f c₀ x)).mpr rfl)

theorem MapRel.length_eq {γ α β σ : Type} {step : γ → α → σ → γ → β → σ → Prop}
    {xs : List α} {ys : List β} {c₀ c₁ : γ} {s₀ s₁ : σ}
    (h : MapRel step xs ys c₀ s₀ c₁ s₁) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem MapRel.append {γ α β σ : Type} {step : γ → α → σ → γ → β → σ → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β} {c₀ c₁ c₂ : γ} {s₀ s₁ s₂ : σ}
    (h₁ : MapRel step xs₁ ys₁ c₀ s₀ c₁ s₁)
    (h₂ : MapRel step xs₂ ys₂ c₁ s₁ c₂ s₂) :
    MapRel step (xs₁ ++ xs₂) (ys₁ ++ ys₂) c₀ s₀ c₂ s₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem MapRel.snoc {γ α β σ : Type} {step : γ → α → σ → γ → β → σ → Prop}
    {xs : List α} {x : α} {ys : List β} {y : β} {c₀ c₁ c₂ : γ} {s₀ s₁ s₂ : σ}
    (h₁ : MapRel step xs ys c₀ s₀ c₁ s₁)
    (h₂ : step c₁ x s₁ c₂ y s₂) :
    MapRel step (xs ++ [x]) (ys ++ [y]) c₀ s₀ c₂ s₂ :=
  h₁.append (.cons h₂ .nil)

theorem MapRel.take_succ {γ α β σ : Type} {step : γ → α → σ → γ → β → σ → Prop}
    {xs : List α} {k : Nat} (hk : k < xs.length)
    {ys : List β} {y : β} {c₀ c₁ c₂ : γ} {s₀ s₁ s₂ : σ}
    (hPref : MapRel step (xs.take k) ys c₀ s₀ c₁ s₁)
    (hStep : step c₁ (xs[k]'hk) s₁ c₂ y s₂) :
    MapRel step (xs.take (k + 1)) (ys ++ [y]) c₀ s₀ c₂ s₂ := by
  rw [List.take_succ_eq_append_getElem hk]
  exact hPref.snoc hStep

theorem MapRel.to_foldAny {γ α β σ : Type} (F : FunctorSpec γ α β σ)
    {xs : List α} {ys : List β} {c₀ c₁ : γ} {s₀ s₁ : σ}
    (h : MapRel F.step xs ys c₀ s₀ c₁ s₁) :
    FoldRel F.AnyStep xs c₀ s₀ c₁ s₁ := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih => exact .cons ⟨_, hs⟩ ih

theorem MapRel.det_const_iff {γ α β : Type} {step : γ → α → Unit → γ → β → Unit → Prop}
    (fn : γ → α → β)
    (hDet : ∀ c a u c' b u', step c a u c' b u' ↔ c' = c ∧ b = fn c a)
    (xs : List α) (ys : List β) (c c' : γ) :
    MapRel step xs ys c () c' () ↔ c' = c ∧ ys = xs.map (fn c) := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨hc, hy⟩
      subst c'; subst ys
      exact .nil
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons hs hrest =>
        obtain ⟨hc₁, hy₁⟩ := (hDet _ _ _ _ _ _).mp hs
        rw [hc₁] at hrest
        obtain ⟨hc₂, hys⟩ := (ih _).mp hrest
        exact ⟨hc₂, by rw [hy₁, hys]; rfl⟩
    · rintro ⟨hc, hy⟩
      subst c'; subst ys
      exact .cons ((hDet c x () c (fn c x) ()).mpr ⟨rfl, rfl⟩) ((ih _).mpr ⟨rfl, rfl⟩)

theorem AccFoldRel.append {γ α β σ : Type} {step : γ → β × α → σ → γ → β → σ → Prop}
    {xs ys : List α} {c : γ} {b₀ b₁ b₂ : β} {s₀ s₁ s₂ : σ}
    (h₁ : AccFoldRel step xs c b₀ s₀ b₁ s₁)
    (h₂ : AccFoldRel step ys c b₁ s₁ b₂ s₂) :
    AccFoldRel step (xs ++ ys) c b₀ s₀ b₂ s₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem AccFoldRel.snoc {γ α β σ : Type} {step : γ → β × α → σ → γ → β → σ → Prop}
    {xs : List α} {x : α} {c : γ} {b₀ b₁ b₂ : β} {s₀ s₁ s₂ : σ}
    (h₁ : AccFoldRel step xs c b₀ s₀ b₁ s₁) (h₂ : step c (b₁, x) s₁ c b₂ s₂) :
    AccFoldRel step (xs ++ [x]) c b₀ s₀ b₂ s₂ :=
  h₁.append (.cons h₂ .nil)

theorem AccFoldRel.det_const_iff {γ α β : Type}
    {step : γ → β × α → Unit → γ → β → Unit → Prop}
    (fn : γ → β → α → β)
    (hDet : ∀ c b a u c' b' u', step c (b, a) u c' b' u' ↔ c' = c ∧ b' = fn c b a)
    (xs : List α) (c : γ) (b₀ b' : β) :
    AccFoldRel step xs c b₀ () b' () ↔ b' = xs.foldl (fn c) b₀ := by
  induction xs generalizing b₀ with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro hb; subst b'; exact .nil
  | cons x xs ih =>
    simp only [List.foldl_cons]
    constructor
    · intro h
      cases h with
      | cons hs hrest =>
        obtain ⟨_, hb₁⟩ := (hDet _ _ _ _ _ _ _).mp hs
        rw [hb₁] at hrest
        exact (ih (fn c b₀ x)).mp hrest
    · intro hb
      subst b'
      exact .cons ((hDet c b₀ x () c (fn c b₀ x) ()).mpr ⟨rfl, rfl⟩) ((ih (fn c b₀ x)).mpr rfl)

theorem FnPtrRep.sub_one_toNat {tbl : CallTable} {tag : BitVec 32} {idx : Nat} {m : Mem 64}
    (hm : (FnPtrRep tbl).argPred (tag, ()) idx m) :
    (tag - 1#32).toNat = idx ∧ idx < tbl.targets.length := by
  rcases hm with ⟨⟨hne, hsub, hlt⟩, _⟩
  dsimp only at hne hsub
  have hpos : 0 < tag.toNat :=
    Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simp [h0]))
  have hlt32 : tag.toNat < 2 ^ 32 := tag.isLt
  have h1 : (1#32 : BitVec 32).toNat = 1 := by decide
  rw [BitVec.toNat_sub, h1]
  exact ⟨by omega, hlt⟩

theorem callTableIndexedSpec {Γ : Env} {tbl : CallTable} {as bs rs : List Ty}
    {specs : Nat → Spec as bs} (htbl : Γ.HasTable tbl specs)
    {tag : BitVec 32} {idx : Nat} {m₀ : Mem 64}
    (hPtr : (FnPtrRep tbl).argPred (tag, ()) idx m₀)
    {idxArg : Arg Val i32} (hArg : idxArg.val = tag - 1#32)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hs : specs idx (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.callTable tbl idxArg args k) m := by
  obtain ⟨hToNat, hlt⟩ := FnPtrRep.sub_one_toNat hPtr
  have hidx : idxArg.val.toNat = idx := by rw [hArg, hToNat]
  exact Env.HasTable.wp_callTable htbl (by rw [hidx]; exact hlt) (by rw [hidx]; exact hs)

theorem callTableUniformSpec {Γ : Env} {tbl : CallTable} {as bs rs : List Ty}
    {spec : Spec as bs} (htbl : Γ.HasUniformTable tbl spec)
    {tag : BitVec 32} {idx : Nat} {m₀ : Mem 64}
    (hPtr : (FnPtrRep tbl).argPred (tag, ()) idx m₀)
    {idxArg : Arg Val i32} (hArg : idxArg.val = tag - 1#32)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (hs : spec (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.callTable tbl idxArg args k) m :=
  callTableIndexedSpec htbl hPtr hArg hs

theorem bv_ult_irrefl {w : Nat} (a : BitVec w) : BitVec.ult a a = false := by
  simp [BitVec.ult]

theorem bv_ult_asym {w : Nat} (a b : BitVec w) (h : BitVec.ult a b = true) :
    BitVec.ult b a = false := by
  simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
  omega

theorem bv_ult_trans {w : Nat} (a b d : BitVec w)
    (h₁ : BitVec.ult a b = true) (h₂ : BitVec.ult b d = true) :
    BitVec.ult a d = true := by
  simp only [BitVec.ult, decide_eq_true_eq] at h₁ h₂ ⊢
  omega

theorem bv_ult_trans_equiv {w : Nat} (a b d : BitVec w)
    (hab : BitVec.ult a b = false) (hba : BitVec.ult b a = false)
    (hbd : BitVec.ult b d = false) (hdb : BitVec.ult d b = false) :
    BitVec.ult a d = false ∧ BitVec.ult d a = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at hab hba hbd hdb ⊢
  omega

end

/-! ## 3. Strict Total Orders, `StrictTotalOrder.toCmpSpec`, & Unsigned `CmpSpec` Instances -/

@[expose] public section

/-- Total strict order bundle used to construct `CmpSpec` instances via `lexOrder` and
`pullbackOrder`. -/
structure StrictTotalOrder (α : Type) where
  lt       : α → α → Bool
  irrefl   : ∀ a, lt a a = false
  asym     : ∀ a b, lt a b = true → lt b a = false
  trans    : ∀ a b d, lt a b = true → lt b d = true → lt a d = true
  eq_of_ge : ∀ a b, lt a b = false → lt b a = false → a = b

/-- Unsigned bitvector strict total order (`BitVec.ult`). -/
def bvOrder (w : Nat) : StrictTotalOrder (BitVec w) where
  lt := BitVec.ult
  irrefl := bv_ult_irrefl
  asym := bv_ult_asym
  trans := bv_ult_trans
  eq_of_ge := fun a b h1 h2 => by
    simp only [BitVec.ult, decide_eq_false_iff_not] at h1 h2
    exact BitVec.eq_of_toNat_eq (by omega)

/-- Lexicographic product of two `StrictTotalOrder`s. -/
def lexOrder {α β : Type} [DecidableEq α]
    (O₁ : StrictTotalOrder α) (O₂ : StrictTotalOrder β) : StrictTotalOrder (α × β) where
  lt := fun x y => if x.1 != y.1 then O₁.lt x.1 y.1 else O₂.lt x.2 y.2
  irrefl := fun x => by simp [O₂.irrefl]
  asym := fun x y h => by
    by_cases h1 : x.1 = y.1
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact O₂.asym x.2 y.2 h
    · have h1' : y.1 ≠ x.1 := Ne.symm h1
      simp only [bne_iff_ne.mpr h1, bne_iff_ne.mpr h1', ↓reduceIte] at h ⊢
      exact O₁.asym x.1 y.1 h
  trans := fun x y z hxy hyz => by
    by_cases hxy1 : x.1 = y.1
    · simp only [hxy1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hxy
      by_cases hyz1 : y.1 = z.1
      · simp only [hyz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hyz
        simp only [hxy1.trans hyz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact O₂.trans x.2 y.2 z.2 hxy hyz
      · have hxz1 : x.1 ≠ z.1 := hxy1 ▸ hyz1
        simp only [bne_iff_ne.mpr hyz1, ↓reduceIte] at hyz
        simp only [bne_iff_ne.mpr hxz1, ↓reduceIte]
        rwa [hxy1]
    · simp only [bne_iff_ne.mpr hxy1, ↓reduceIte] at hxy
      by_cases hyz1 : y.1 = z.1
      · have hxz1 : x.1 ≠ z.1 := hyz1 ▸ hxy1
        simp only [bne_iff_ne.mpr hxz1, ↓reduceIte]
        rwa [← hyz1]
      · simp only [bne_iff_ne.mpr hyz1, ↓reduceIte] at hyz
        have hlt := O₁.trans x.1 y.1 z.1 hxy hyz
        have hxz1 : x.1 ≠ z.1 := fun heq => by rw [heq, O₁.irrefl] at hlt; cases hlt
        simp only [bne_iff_ne.mpr hxz1, ↓reduceIte]
        exact hlt
  eq_of_ge := fun x y h1 h2 => by
    by_cases hx1 : x.1 = y.1
    · simp only [hx1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact Prod.ext hx1 (O₂.eq_of_ge x.2 y.2 h1 h2)
    · have hy1 : y.1 ≠ x.1 := Ne.symm hx1
      simp only [bne_iff_ne.mpr hx1, bne_iff_ne.mpr hy1, ↓reduceIte] at h1 h2
      exact absurd (O₁.eq_of_ge x.1 y.1 h1 h2) hx1

end

public section

/-- Pull back a `StrictTotalOrder β` along `f : α → β` into strict weak ordering laws on `α`. -/
theorem pullbackOrder {α β : Type} (f : α → β) (O : StrictTotalOrder β) :
    (∀ a, O.lt (f a) (f a) = false) ∧
    (∀ a b, O.lt (f a) (f b) = true → O.lt (f b) (f a) = false) ∧
    (∀ a b d, O.lt (f a) (f b) = true → O.lt (f b) (f d) = true → O.lt (f a) (f d) = true) ∧
    (∀ a b d, O.lt (f a) (f b) = false → O.lt (f b) (f a) = false →
      O.lt (f b) (f d) = false → O.lt (f d) (f b) = false →
      O.lt (f a) (f d) = false ∧ O.lt (f d) (f a) = false) :=
  ⟨fun a => O.irrefl (f a),
   fun a b h => O.asym (f a) (f b) h,
   fun a b d h1 h2 => O.trans (f a) (f b) (f d) h1 h2,
   fun a b d h1 h2 h3 h4 => by
     have hab := O.eq_of_ge (f a) (f b) h1 h2
     have hbd := O.eq_of_ge (f b) (f d) h3 h4
     rw [hab, hbd]
     exact ⟨O.irrefl _, O.irrefl _⟩⟩

end

@[expose] public section

/-- Build a `CmpSpec γ α` from a key projection `key : γ → α → κ` into `StrictTotalOrder κ`. -/
def StrictTotalOrder.toCmpSpec {γ α κ : Type} (O : StrictTotalOrder κ)
    (rCmp : Rep γ) (rElem : Rep α) (key : γ → α → κ) : CmpSpec γ α where
  rCmp := rCmp
  rElem := rElem
  lt := fun c a b => O.lt (key c a) (key c b)
  irrefl := fun c a => O.irrefl (key c a)
  asym := fun c a b h => O.asym (key c a) (key c b) h
  trans := fun c a b d h₁ h₂ => O.trans (key c a) (key c b) (key c d) h₁ h₂
  trans_equiv := fun c a b d h₁ h₂ h₃ h₄ =>
    (pullbackOrder (key c) O).2.2.2 a b d h₁ h₂ h₃ h₄

/-- Canonical `DefaultLess<u32>` comparator (`Rep.unit` stateless `CmpSpec Unit (BitVec 32)`). -/
def CmpSpec.u32Lt : CmpSpec Unit (BitVec 32) where
  rCmp := Rep.unit
  rElem := Rep.u32
  lt := fun _ a b => BitVec.ult a b
  irrefl := fun _ => bv_ult_irrefl
  asym := fun _ => bv_ult_asym
  trans := fun _ => bv_ult_trans
  trans_equiv := fun _ => bv_ult_trans_equiv

/-- Canonical `DefaultLess<u64>` comparator (`Rep.unit` stateless `CmpSpec Unit (BitVec 64)`). -/
def CmpSpec.u64Lt : CmpSpec Unit (BitVec 64) where
  rCmp := Rep.unit
  rElem := Rep.u64
  lt := fun _ a b => BitVec.ult a b
  irrefl := fun _ => bv_ult_irrefl
  asym := fun _ => bv_ult_asym
  trans := fun _ => bv_ult_trans
  trans_equiv := fun _ => bv_ult_trans_equiv

end

end LeanQbe.T.Rep
