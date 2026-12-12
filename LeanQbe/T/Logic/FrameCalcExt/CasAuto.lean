/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.Std.Index64
public import LeanQbe.T.Logic.FrameCalc.Std.Loop
public import LeanQbe.T.Logic.FrameCalcExt.MonoPool
public import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public import LeanQbe.T.Logic.FrameCalcExt.OomFrame
public import LeanQbe.T.Logic.CanonicalEnv
import Kraken.Separation
import Kraken.Mem
import Init.Omega
meta import Lean
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool
meta import LeanQbe.T.Logic.FrameCalcExt.OomFrame

/-!
# Generic CAS Proof-Automation Primitives (`FrameCalcExt.CasAuto`)

Generic, arch-free, zero-TCB (`<= std3`, `0` domain/Flint imports) FrameCalc automation for:
1. **Nullable-pointer / `BI_OOM` fallible calls (`wp_call_oom_ptr*`, `fcall_oom_ptr`):**
   Handles `p := call alloc(...); if (p == 0ULL) { cleanup } else { cont }` (and `p != 0ULL`)
   using `wp_call_spec_ext` directly (no `fcall!` stall on nested contexts), splitting
   `p = 0#64 ∨ p ≠ 0#64`, killing dead `jnz` arms, specializing guarded postconditions, running
   `fmono`, and applying optional `on_fail` cleanup tactics.
2. **Hierarchical context-borrowing lenses (`CtxBorrow`, `fborrow`, `frestore`):**
   Composable separation-logic lenses (`borrow`/`restore` + `CtxBorrow.trans`) with `O(tree size)`
   in-place borrow, sub-tactic execution, automatic `fmono` rest upgrade, and restore.
3. **Structured indexed-array loops (`IndexedArrayAt`, `wp_while_idx*`):**
   Typeclass for strided array predicates (`split_at`, `merge_at`, `mono`) with `array64` instance
   (`stride = 8`) and `wp_while_idx` / `wp_while_idx_ult` / `wp_while_idx_arr` /
   `wp_while_idx_arr_mut` combinators automating `i < n`, `BitVec.ult`, `i + 1 < 2^64`, and
   prefix/element/suffix splitting.
4. **`Reads`-parameterized aliasing-mode synthesis (`AliasRep`, `UnaryAliasPre`, `BinAliasPre`,
   `unaryAlias_from_core`, `binAlias_from_core`):**
   Proves once that a single `Reads`-core WP proof lifts to all 2 unary aliasing modes (`disj`,
   `inplace`) and all 5 binary aliasing modes (`disj`, `inplace_l`, `inplace_r`, `eq_args`,
   `inplace_both`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC

/-! ## 1. Pure Definitions & Typeclasses (`CtxBorrow`, `IndexedArrayAt`, `AliasRep`) -/

@[expose] public section

/-- Trivial `MonoState Unit` instance for stateless heap/array predicates (e.g. `array64`). -/
instance : MonoState Unit where
  Extends _ _ := True
  refl _ := trivial
  trans _ _ := trivial

/-- Separation-logic borrowing lens extracting an inner resource `Inner` and frame `Rest` from an
outer context predicate `Outer`. Compose hierarchically with `CtxBorrow.trans`. -/
class CtxBorrow (Outer Inner : Mem 64 → Prop) (Rest : outParam (Mem 64 → Prop)) : Prop where
  borrow : ∀ m : Mem 64, Outer m → (Inner ⋆ Rest) m
  restore : ∀ m : Mem 64, (Inner ⋆ Rest) m → Outer m

/-- Generic strided indexed-array predicate parameterized by a monotone state `S`, element type
`α`, element predicate `Elem`, and byte stride `stride`. -/
class IndexedArrayAt {S : Type _} [MonoState S] {α : Type _}
    (Arr : S → BitVec 64 → List α → Mem 64 → Prop)
    (Elem : S → BitVec 64 → α → Mem 64 → Prop)
    (stride : outParam Nat) : Prop where
  split_at : ∀ (st : S) (p : BitVec 64) (xs : List α) (i : Nat) (hi : i < xs.length) (m : Mem 64),
    Arr st p xs m →
    (Arr st p (xs.take i) ⋆
     Elem st (p + BitVec.ofNat 64 (stride * i)) xs[i] ⋆
     Arr st (p + BitVec.ofNat 64 (stride * (i + 1))) (xs.drop (i + 1))) m
  merge_at : ∀ (st : S) (p : BitVec 64) (xs1 xs2 : List α) (x : α) (m : Mem 64),
    (Arr st p xs1 ⋆
     Elem st (p + BitVec.ofNat 64 (stride * xs1.length)) x ⋆
     Arr st (p + BitVec.ofNat 64 (stride * (xs1.length + 1))) xs2) m →
    Arr st p (xs1 ++ x :: xs2) m
  mono : ∀ {st st' : S} {p : BitVec 64} {xs : List α} {m : Mem 64},
    MonoState.Extends st st' → Arr st p xs m → Arr st' p xs m

/-- Representation interface for aliasing-mode synthesis: a mutable output `Slot`, an exclusive
value predicate `At`, and a non-exclusive read-only view `Reads`. -/
structure AliasRep (S : Type _) (α : Type _) where
  Slot : S → BitVec 64 → Mem 64 → Prop
  At : S → BitVec 64 → α → Mem 64 → Prop
  Reads : S → BitVec 64 → α → Mem 64 → Prop
  at_to_slot : ∀ {st : S} {p : BitVec 64} {v : α} {m : Mem 64},
    At st p v m → Slot st p m
  at_to_reads : ∀ {st : S} {p : BitVec 64} {v : α} {R : Mem 64 → Prop} {m : Mem 64},
    (At st p v ⋆ R) m → Reads st p v m
  reads_mono : ∀ {st : S} {p : BitVec 64} {v : α} {R : Mem 64 → Prop} {m : Mem 64},
    (Reads st p v ⋆ R) m → Reads st p v m

/-- Canonical `AliasRep` builder from `(Slot, At, at_to_slot)` using existential framing for
`Reads st p v m := ∃ R, (At st p v ⋆ R) m`. -/
def AliasRep.ofAt {S α : Type _}
    (Slot : S → BitVec 64 → Mem 64 → Prop)
    (At : S → BitVec 64 → α → Mem 64 → Prop)
    (at_to_slot : ∀ {st : S} {p : BitVec 64} {v : α} {m : Mem 64}, At st p v m → Slot st p m) :
    AliasRep S α where
  Slot := Slot
  At := At
  Reads st p v m := ∃ R : Mem 64 → Prop, (At st p v ⋆ R) m
  at_to_slot := at_to_slot
  at_to_reads h := ⟨_, h⟩
  reads_mono {st p v R m} h := by
    obtain ⟨m1, m2, hu, hd, ⟨R1, h1⟩, _⟩ := sep_iff.mp h
    have hsep : ((At st p v ⋆ R1) ⋆ fun m' => m' = m2) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩
    rw [sep_assoc] at hsep
    exact ⟨_, hsep⟩

/-- The 2 aliasing modes for a unary operation `op(res, x)`. -/
inductive UnaryAliasMode where
  | disj
  | inplace
  deriving DecidableEq, Repr

/-- The 5 aliasing modes for a binary operation `op(res, x, y)`. -/
inductive BinAliasMode where
  | disj
  | inplace_l
  | inplace_r
  | eq_args
  | inplace_both
  deriving DecidableEq, Repr

/-- Preserved caller frame for each unary aliasing mode. -/
def UnaryAliasFrame {S α : Type _} (rep : AliasRep S α) (mode : UnaryAliasMode)
    (st : S) (x : BitVec 64) (vx : α) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  match mode with
  | .disj => rep.At st x vx ⋆ R
  | .inplace => R

/-- Precondition for each unary aliasing mode (`disj`, `inplace`). -/
def UnaryAliasPre {S α : Type _} (rep : AliasRep S α) (mode : UnaryAliasMode)
    (st : S) (res x : BitVec 64) (vx : α) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  match mode with
  | .disj => (rep.Slot st res ⋆ rep.At st x vx ⋆ R) m
  | .inplace => res = x ∧ (rep.At st x vx ⋆ R) m

/-- Preserved caller frame for each binary aliasing mode. -/
def BinAliasFrame {S α : Type _} (rep : AliasRep S α) (mode : BinAliasMode)
    (st : S) (x y : BitVec 64) (vx vy : α) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  match mode with
  | .disj => rep.At st x vx ⋆ rep.At st y vy ⋆ R
  | .inplace_l => rep.At st y vy ⋆ R
  | .inplace_r => rep.At st x vx ⋆ R
  | .eq_args => rep.At st x vx ⋆ R
  | .inplace_both => R

/-- Precondition for each binary aliasing mode (`disj`, `inplace_l`, `inplace_r`, `eq_args`,
`inplace_both`). -/
def BinAliasPre {S α : Type _} (rep : AliasRep S α) (mode : BinAliasMode)
    (st : S) (res x y : BitVec 64) (vx vy : α) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  match mode with
  | .disj => (rep.Slot st res ⋆ rep.At st x vx ⋆ rep.At st y vy ⋆ R) m
  | .inplace_l => res = x ∧ (rep.At st x vx ⋆ rep.At st y vy ⋆ R) m
  | .inplace_r => res = y ∧ (rep.At st x vx ⋆ rep.At st y vy ⋆ R) m
  | .eq_args => x = y ∧ vx = vy ∧ (rep.Slot st res ⋆ rep.At st x vx ⋆ R) m
  | .inplace_both => res = x ∧ res = y ∧ vx = vy ∧ (rep.At st x vx ⋆ R) m

end

/-! ## 2. Nullable-Pointer / `BI_OOM` Fallible Call Combinators (`<= std3`) -/

public section

/-- Pure CPS combinator for nullable-pointer fallible C0 calls:
`p = alloc(...); if (p == 0ULL) { cleanup } else { cont(p) }`. -/
theorem wp_call_oom_ptr {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {cleanup : Expr Val Cont rs} {cont : Val i64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → wp Γ Q X cleanup m') ∧
      (r.1 ≠ 0#64 → wp Γ Q X (cont r.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) cleanup (cont p.1)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  exact hr

/-- Dependent variant of `wp_call_oom_ptr` where `cleanup` may reference `p`. -/
theorem wp_call_oom_ptr_dep {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {cleanup cont : Val i64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → wp Γ Q X (cleanup 0#64) m') ∧
      (r.1 ≠ 0#64 → wp Γ Q X (cont r.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (cleanup p.1) (cont p.1)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  exact ⟨fun h0 => h0 ▸ hr.1 h0, hr.2⟩

/-- Pure CPS combinator for nullable-pointer fallible C0 calls testing `p != 0ULL`:
`p = alloc(...); if (p != 0ULL) { cont(p) } else { cleanup }`. -/
theorem wp_call_oom_ptr_ne {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {cont : Val i64 → Expr Val Cont rs} {cleanup : Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → wp Γ Q X cleanup m') ∧
      (r.1 ≠ 0#64 → wp Γ Q X (cont r.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (cont p.1) cleanup) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  exact ⟨hr.2, hr.1⟩

/-- Specialized nullable-pointer fallible C0 call returning immediately on null:
`p = alloc(...); if (p == 0ULL) return failArgs; cont(p)`. -/
theorem wp_call_oom_ptr_ret {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {failArgs : Tup (Arg Val) rs} {cont : Val i64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → Q (vals failArgs) m') ∧
      (r.1 ≠ 0#64 → wp Γ Q X (cont r.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) (cont p.1)) m := by
  refine wp_call_oom_ptr hHas ?_
  have heq : (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 → wp Γ Q X (.ret failArgs) m') ∧
      (r.1 ≠ 0#64 → wp Γ Q X (cont r.1) m')) =
    (fun (r : Tup Val [i64]) m' =>
      (r.1 = 0#64 → Q (vals failArgs) m') ∧
      (r.1 ≠ 0#64 → wp Γ Q X (cont r.1) m')) := by
    funext r m'; simp only [wp_ret]
  rwa [heq]

/-- Helper for discharging nullable-pointer branch postconditions. -/
theorem oom_ptr_dispatch {p : BitVec 64} {P0 P1 : Prop}
    (h0 : p = 0#64 → P0) (h1 : p ≠ 0#64 → P1) :
    (p = 0#64 → P0) ∧ (p ≠ 0#64 → P1) :=
  ⟨h0, h1⟩

/-! ## 3. Hierarchical Context-Borrowing Lenses (`CtxBorrow`, `<= std3`) -/

/-- Reflexive borrowing lens `Outer ↦ (Outer ⋆ emp)`. -/
theorem CtxBorrow.refl (P : Mem 64 → Prop) : CtxBorrow P P emp where
  borrow _ h := by rwa [sep_emp]
  restore _ h := by rwa [sep_emp] at h

/-- Compositional transitivity for hierarchical context lenses:
if `Outer ↦ (Mid ⋆ Rest1)` and `Mid ↦ (Inner ⋆ Rest2)`, then `Outer ↦ (Inner ⋆ (Rest2 ⋆ Rest1))`. -/
theorem CtxBorrow.trans {Outer Mid Inner Rest1 Rest2 : Mem 64 → Prop}
    [h1 : CtxBorrow Outer Mid Rest1] [h2 : CtxBorrow Mid Inner Rest2] :
    CtxBorrow Outer Inner (Rest2 ⋆ Rest1) where
  borrow m hm := by
    have hm1 : (Mid ⋆ Rest1) m := h1.borrow m hm
    have hm2 : ((Inner ⋆ Rest2) ⋆ Rest1) m := sep_mono (fun _ hx => h2.borrow _ hx) hm1
    rwa [sep_assoc] at hm2
  restore m hm := by
    rw [← sep_assoc] at hm
    have hm1 : (Mid ⋆ Rest1) m := sep_mono (fun _ hx => h2.restore _ hx) hm
    exact h1.restore m hm1

theorem CtxBorrow.borrow_frame {Outer Inner Rest F : Mem 64 → Prop}
    [CtxBorrow Outer Inner Rest] {m : Mem 64} (h : (Outer ⋆ F) m) :
    (Inner ⋆ Rest ⋆ F) m :=
  sep_mono (fun _ hx => CtxBorrow.borrow (Outer := Outer) (Inner := Inner) _ hx) h

theorem CtxBorrow.restore_frame {Outer Inner Rest F : Mem 64 → Prop}
    [CtxBorrow Outer Inner Rest] {m : Mem 64} (h : (Inner ⋆ Rest ⋆ F) m) :
    (Outer ⋆ F) m :=
  sep_mono (fun _ hx => CtxBorrow.restore (Outer := Outer) (Inner := Inner) _ hx) h

theorem CtxBorrow.borrow_right {Outer Inner Rest F : Mem 64 → Prop}
    [CtxBorrow Outer Inner Rest] {m : Mem 64} (h : (F ⋆ Outer) m) :
    (F ⋆ (Inner ⋆ Rest)) m :=
  sep_mono_right (fun _ hx => CtxBorrow.borrow (Outer := Outer) (Inner := Inner) _ hx) h

theorem CtxBorrow.restore_right {Outer Inner Rest F : Mem 64 → Prop}
    [CtxBorrow Outer Inner Rest] {m : Mem 64} (h : (F ⋆ (Inner ⋆ Rest)) m) :
    (F ⋆ Outer) m :=
  sep_mono_right (fun _ hx => CtxBorrow.restore (Outer := Outer) (Inner := Inner) _ hx) h

/-! ### Internal `O(tree size)` Separation-Tree Extraction Helpers for `frestore` -/

theorem sep_pull_l0 (B : Mem 64 → Prop) {A P1 : Mem 64 → Prop} (h1 : ∀ m, P1 m → A m) :
    ∀ m, (P1 ⋆ B) m → (A ⋆ B) m :=
  fun _ hm => sep_mono_left h1 hm

theorem sep_pull_l1 (B : Mem 64 → Prop) {A P1 R1 : Mem 64 → Prop} (h1 : ∀ m, P1 m → (A ⋆ R1) m) :
    ∀ m, (P1 ⋆ B) m → (A ⋆ (R1 ⋆ B)) m := by
  intro m hm
  have h' : ((A ⋆ R1) ⋆ B) m := sep_mono_left h1 hm
  rwa [sep_assoc] at h'

theorem sep_pull_r0 (B : Mem 64 → Prop) {A P2 : Mem 64 → Prop} (h2 : ∀ m, P2 m → A m) :
    ∀ m, (B ⋆ P2) m → (A ⋆ B) m := by
  intro m hm
  rw [sep_comm] at hm
  exact sep_mono_left h2 hm

theorem sep_pull_r1 (B : Mem 64 → Prop) {A P2 R2 : Mem 64 → Prop} (h2 : ∀ m, P2 m → (A ⋆ R2) m) :
    ∀ m, (B ⋆ P2) m → (A ⋆ (B ⋆ R2)) m := by
  intro m hm
  have h' : (B ⋆ (A ⋆ R2)) m := sep_mono_right h2 hm
  rw [← sep_assoc, sep_comm B A, sep_assoc] at h'
  exact h'

theorem sep_pull_pair0 {A B P R1 : Mem 64 → Prop}
    (h1 : ∀ m, P m → (A ⋆ R1) m) (h2 : ∀ m, R1 m → B m) :
    ∀ m, P m → (A ⋆ B) m :=
  fun m hm => sep_mono_right h2 (h1 m hm)

theorem sep_pull_pair1 {A B P R1 R2 : Mem 64 → Prop}
    (h1 : ∀ m, P m → (A ⋆ R1) m) (h2 : ∀ m, R1 m → (B ⋆ R2) m) :
    ∀ m, P m → ((A ⋆ B) ⋆ R2) m := by
  intro m hm
  have h' : (A ⋆ (B ⋆ R2)) m := sep_mono_right h2 (h1 m hm)
  rwa [← sep_assoc] at h'

/-! ## 4. Structured Indexed-Array Loops (`IndexedArrayAt`, `wp_while_idx*`, `<= std3`) -/

/-- `array64` instance of `IndexedArrayAt` with `stride = 8` and stateless `S := Unit`. -/
instance : IndexedArrayAt (S := Unit) (fun _ p xs => array64 p xs)
    (fun _ p x => cell64 p x) 8 where
  split_at _ p xs i hi m hm := by
    have hsplit : xs = xs.take i ++ xs[i] :: xs.drop (i + 1) := by
      have h1 : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
      rw [← h1, List.take_append_drop]
    have hm1 : array64 p (xs.take i ++ xs[i] :: xs.drop (i + 1)) m := hsplit ▸ hm
    rw [array64_append, List.length_take_of_le (Nat.le_of_lt hi)] at hm1
    have hcons : array64 (p + BitVec.ofNat 64 (8 * i)) (xs[i] :: xs.drop (i + 1)) =
        (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆
         array64 (p + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1))) := by
      show (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆
            array64 (p + BitVec.ofNat 64 (8 * i) + 8#64) (xs.drop (i + 1))) = _
      have haddr : p + BitVec.ofNat 64 (8 * i) + 8#64 = p + BitVec.ofNat 64 (8 * (i + 1)) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_add]
        exact congrArg (p + BitVec.ofNat 64 ·) (by omega)
      rw [haddr]
    rw [hcons] at hm1
    rwa [← sep_assoc] at hm1
  merge_at _ p xs1 xs2 x m hm := by
    rw [sep_assoc] at hm
    have haddr : p + BitVec.ofNat 64 (8 * xs1.length) + 8#64 =
        p + BitVec.ofNat 64 (8 * (xs1.length + 1)) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_add]
      exact congrArg (p + BitVec.ofNat 64 ·) (by omega)
    have hcons : (cell64 (p + BitVec.ofNat 64 (8 * xs1.length)) x ⋆
        array64 (p + BitVec.ofNat 64 (8 * (xs1.length + 1))) xs2) =
        array64 (p + BitVec.ofNat 64 (8 * xs1.length)) (x :: xs2) := by
      rw [← haddr]; rfl
    rw [hcons] at hm
    rwa [← array64_append] at hm
  mono _ h := h

/-- Build a `MonoHeap` instance from any `IndexedArrayAt`. -/
theorem IndexedArrayAt.toMonoHeap {S : Type _} [MonoState S] {α : Type _}
    {Arr : S → BitVec 64 → List α → Mem 64 → Prop}
    {Elem : S → BitVec 64 → α → Mem 64 → Prop} {stride : Nat}
    [IndexedArrayAt Arr Elem stride] (p : BitVec 64) (xs : List α) :
    MonoHeap (fun st => Arr st p xs) where
  mono hExt h := IndexedArrayAt.mono (Arr := Arr) (Elem := Elem) hExt h

theorem IndexedArrayAt.ptr_eq_mul (p i : BitVec 64) (stride : Nat) :
    p + i * BitVec.ofNat 64 stride = p + BitVec.ofNat 64 (stride * i.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

theorem IndexedArrayAt.split_at_frame {S : Type _} [MonoState S] {α : Type _}
    {Arr : S → BitVec 64 → List α → Mem 64 → Prop}
    {Elem : S → BitVec 64 → α → Mem 64 → Prop} {stride : Nat}
    [IndexedArrayAt Arr Elem stride]
    {st : S} {p : BitVec 64} {xs : List α} {i : Nat} (hi : i < xs.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Arr st p xs ⋆ R) m) :
    (Arr st p (xs.take i) ⋆
     Elem st (p + BitVec.ofNat 64 (stride * i)) xs[i] ⋆
     Arr st (p + BitVec.ofNat 64 (stride * (i + 1))) (xs.drop (i + 1)) ⋆ R) m :=
  sep_mono (fun _ hx => IndexedArrayAt.split_at (Arr := Arr) (Elem := Elem) st p xs i hi _ hx) hm

theorem IndexedArrayAt.merge_at_frame {S : Type _} [MonoState S] {α : Type _}
    {Arr : S → BitVec 64 → List α → Mem 64 → Prop}
    {Elem : S → BitVec 64 → α → Mem 64 → Prop} {stride : Nat}
    [IndexedArrayAt Arr Elem stride]
    {st : S} {p : BitVec 64} {xs1 xs2 : List α} {x : α}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Arr st p xs1 ⋆
           Elem st (p + BitVec.ofNat 64 (stride * xs1.length)) x ⋆
           Arr st (p + BitVec.ofNat 64 (stride * (xs1.length + 1))) xs2 ⋆ R) m) :
    (Arr st p (xs1 ++ x :: xs2) ⋆ R) m :=
  sep_mono (fun _ hx => IndexedArrayAt.merge_at (Arr := Arr) (Elem := Elem) st p xs1 xs2 x _ hx) hm

theorem IndexedArrayAt.update_at_frame {S : Type _} [MonoState S] {α : Type _}
    {Arr : S → BitVec 64 → List α → Mem 64 → Prop}
    {Elem : S → BitVec 64 → α → Mem 64 → Prop} {stride : Nat}
    [IndexedArrayAt Arr Elem stride]
    {st : S} {p : BitVec 64} {xs : List α} {i : Nat} (hi : i < xs.length) {x' : α}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Arr st p (xs.take i) ⋆
           Elem st (p + BitVec.ofNat 64 (stride * i)) x' ⋆
           Arr st (p + BitVec.ofNat 64 (stride * (i + 1))) (xs.drop (i + 1)) ⋆ R) m) :
    (Arr st p (xs.set i x') ⋆ R) m := by
  have hlen : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hset : xs.take i ++ x' :: xs.drop (i + 1) = xs.set i x' := by
    simp [List.set_eq_take_append_cons_drop, hi]
  rw [← hset]
  refine IndexedArrayAt.merge_at_frame (Arr := Arr) (Elem := Elem)
    (xs1 := xs.take i) (xs2 := xs.drop (i + 1)) (x := x') ?_
  simpa only [hlen] using hm

/-- General structured indexed loop combinator (`i` from `0` to `n`) for `sig := [[i64]]`.
Automatically manages `i.toNat ≤ n.toNat`, `i.toNat + 1 < 2 ^ 64`, `BitVec.ult`, and the
decreasing measure `n.toNat - i.toNat` so the body receives a direct step IH for `i + 1#64`. -/
theorem wp_while_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[i64]] → Blocks Val Cont rs [[i64]]}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    {S : Type _} (n : BitVec 64) (Inv : Nat → S → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ (st0 : S) (ml : Mem 64), Inv 0 st0 ml → J (0#64, ()) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [i64]) (i : BitVec 64) (st : S) (ml : Mem 64),
      i.toNat ≤ n.toNat →
      Inv i.toNat st ml →
      (i.toNat < n.toNat → BitVec.ult i n = true) →
      (i.toNat = n.toNat → BitVec.ult i n = false) →
      (i.toNat < n.toNat → i.toNat + 1 < 2 ^ 64) →
      (∀ (st' : S) (ml' : Mem 64), i.toNat < n.toNat → Inv (i.toNat + 1) st' ml' →
        J (i + 1#64, ()) ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here (i, ())) ml) :
    wp Γ Q X (Expr.group (sig := [[i64]]) bodies entry) m := by
  refine wp_loop_vars1 (fun i => n.toNat - i.toNat)
    (fun i ml => i.toNat ≤ n.toNat ∧ ∃ st : S, Inv i.toNat st ml) ?_ ?_
  · intro J i ml ih ⟨hle, st, hInv⟩
    refine hbody J i st ml hle hInv
      (fun hlt => (bv_ult_true_iff i n).mpr hlt)
      (fun heq => (bv_ult_false_iff i n).mpr (Nat.le_of_eq heq.symm))
      (fun hlt => by have := n.isLt; omega)
      (fun st' ml' hlt hInv' => ?_)
    have hnoWrap : i.toNat + 1 < 2 ^ 64 := by have := n.isLt; omega
    have hadd : (i + 1#64).toNat = i.toNat + 1 := LeanQbe.T.FC.Index64.bv64_add1_toNat hnoWrap
    refine ih (i + 1#64) ml' (by rw [hadd]; omega) ⟨by rw [hadd]; omega, st', ?_⟩
    rwa [hadd]
  · intro J hJ
    refine hentry J fun st0 ml hInv0 => ?_
    exact hJ 0#64 ml ⟨Nat.zero_le _, st0, hInv0⟩

/-- Structured `while (i < n)` indexed loop combinator matching the standard QBE `CmpOp.ult` loop
header, automatically discharging `BitVec.ult`, `i.toNat < n.toNat`, `i.toNat + 1 < 2^64`, and
`i = n` on loop exit. -/
theorem wp_while_idx_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {S : Type _} (n : BitVec 64)
    {stepBody : Cont [i64] → Val i64 → Expr Val Cont rs}
    {exitBody : Cont [i64] → Val i64 → Expr Val Cont rs}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (Inv : Nat → S → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ (st0 : S) (ml : Mem 64), Inv 0 st0 ml → J (0#64, ()) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [i64]) (i : BitVec 64) (st : S) (ml : Mem 64),
      i.toNat < n.toNat →
      i.toNat + 1 < 2 ^ 64 →
      Inv i.toNat st ml →
      (∀ (st' : S) (ml' : Mem 64), Inv (i.toNat + 1) st' ml' → J (i + 1#64, ()) ml') →
      wp Γ Q X (stepBody J i) ml)
    (hexit : ∀ (J : Cont [i64]) (st : S) (ml : Mem 64),
      Inv n.toNat st ml →
      wp Γ Q X (exitBody J n) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun xs =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var xs.1, Arg.var n, ()) } fun c =>
            .jnz (Arg.var c.1) (stepBody Js.1 xs.1) (exitBody Js.1 xs.1))
          Blocks.nil)
        entry) m := by
  refine wp_while_idx n Inv hentry ?_
  intro J i st ml hle hInv _ _ hnoWrap hih
  dsimp only [Blocks.get]
  wp_unfold
  constructor
  · intro hltB
    have hlt : i.toNat < n.toNat := (bv_ult_true_iff i n).mp hltB
    exact hstep J i st ml hlt (hnoWrap hlt) hInv (fun st' ml' h' => hih st' ml' hlt h')
  · intro hgeB
    have hge : n.toNat ≤ i.toNat := (bv_ult_false_iff i n).mp hgeB
    have heqNat : i.toNat = n.toNat := Nat.le_antisymm hle hge
    have heq : i = n := BitVec.eq_of_toNat_eq heqNat
    subst heq
    exact hexit J st ml hInv

/-- `IndexedArrayAt`-specialized read-only/monotone `while (i < n)` loop combinator:
automatically splits `Arr st p xs` into `prefix ⋆ Elem[i] ⋆ suffix` on every iteration and
delivers the full `Arr st p xs` on exit! -/
theorem wp_while_idx_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {S : Type _} [MonoState S] {α : Type _}
    {Arr : S → BitVec 64 → List α → Mem 64 → Prop}
    {Elem : S → BitVec 64 → α → Mem 64 → Prop} {stride : Nat}
    [IndexedArrayAt Arr Elem stride]
    (p n : BitVec 64) (xs : List α) (hlen : xs.length = n.toNat)
    {stepBody : Cont [i64] → Val i64 → Expr Val Cont rs}
    {exitBody : Cont [i64] → Val i64 → Expr Val Cont rs}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (Rest : Nat → S → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ (st0 : S) (ml : Mem 64), (Arr st0 p xs ⋆ Rest 0 st0) ml → J (0#64, ()) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [i64]) (i : BitVec 64) (st : S) (ml : Mem 64)
      (hlt : i.toNat < n.toNat),
      i.toNat + 1 < 2 ^ 64 →
      (Arr st p (xs.take i.toNat) ⋆
       Elem st (p + BitVec.ofNat 64 (stride * i.toNat)) (xs[i.toNat]'(hlen ▸ hlt)) ⋆
       Arr st (p + BitVec.ofNat 64 (stride * (i.toNat + 1))) (xs.drop (i.toNat + 1)) ⋆
       Rest i.toNat st) ml →
      (∀ (st' : S) (ml' : Mem 64),
        (Arr st' p xs ⋆ Rest (i.toNat + 1) st') ml' → J (i + 1#64, ()) ml') →
      wp Γ Q X (stepBody J i) ml)
    (hexit : ∀ (J : Cont [i64]) (st : S) (ml : Mem 64),
      (Arr st p xs ⋆ Rest n.toNat st) ml →
      wp Γ Q X (exitBody J n) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun xs' =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var xs'.1, Arg.var n, ()) } fun c =>
            .jnz (Arg.var c.1) (stepBody Js.1 xs'.1) (exitBody Js.1 xs'.1))
          Blocks.nil)
        entry) m := by
  refine wp_while_idx_ult n (fun k st ml => (Arr st p xs ⋆ Rest k st) ml) hentry ?_ hexit
  intro J i st ml hlt hnoWrap hm hih
  have hltXs : i.toNat < xs.length := hlen ▸ hlt
  have hsplit := IndexedArrayAt.split_at_frame (Elem := Elem) hltXs hm
  exact hstep J i st ml hlt hnoWrap hsplit hih

/-- `IndexedArrayAt`-specialized in-place mutating `while (i < n)` loop combinator:
tracks the evolving list `xs` (length `n.toNat`), automatically splitting `Arr st p xs` into
`prefix ⋆ Elem[i] ⋆ suffix` on every iteration and providing a direct `update_at` continuation
step for updating `xs[i]` to `x'`. -/
theorem wp_while_idx_arr_mut {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {S : Type _} [MonoState S] {α : Type _}
    {Arr : S → BitVec 64 → List α → Mem 64 → Prop}
    {Elem : S → BitVec 64 → α → Mem 64 → Prop} {stride : Nat}
    [IndexedArrayAt Arr Elem stride]
    (p n : BitVec 64)
    {stepBody : Cont [i64] → Val i64 → Expr Val Cont rs}
    {exitBody : Cont [i64] → Val i64 → Expr Val Cont rs}
    {entry : Tup Cont [[i64]] → Expr Val Cont rs}
    (LoopInv : Nat → S → List α → Prop)
    (Rest : Nat → S → List α → Mem 64 → Prop)
    (hentry : ∀ J : Cont [i64],
      (∀ (st0 : S) (xs0 : List α) (ml : Mem 64),
        xs0.length = n.toNat → LoopInv 0 st0 xs0 →
        (Arr st0 p xs0 ⋆ Rest 0 st0 xs0) ml → J (0#64, ()) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hstep : ∀ (J : Cont [i64]) (i : BitVec 64) (st : S) (xs : List α) (ml : Mem 64)
      (hlt : i.toNat < n.toNat) (hlen : xs.length = n.toNat),
      i.toNat + 1 < 2 ^ 64 →
      LoopInv i.toNat st xs →
      (Arr st p (xs.take i.toNat) ⋆
       Elem st (p + BitVec.ofNat 64 (stride * i.toNat)) (xs[i.toNat]'(hlen ▸ hlt)) ⋆
       Arr st (p + BitVec.ofNat 64 (stride * (i.toNat + 1))) (xs.drop (i.toNat + 1)) ⋆
       Rest i.toNat st xs) ml →
      (∀ (st' : S) (x' : α) (ml' : Mem 64),
        LoopInv (i.toNat + 1) st' (xs.set i.toNat x') →
        (Arr st' p (xs.take i.toNat) ⋆
         Elem st' (p + BitVec.ofNat 64 (stride * i.toNat)) x' ⋆
         Arr st' (p + BitVec.ofNat 64 (stride * (i.toNat + 1))) (xs.drop (i.toNat + 1)) ⋆
         Rest (i.toNat + 1) st' (xs.set i.toNat x')) ml' →
        J (i + 1#64, ()) ml') →
      wp Γ Q X (stepBody J i) ml)
    (hexit : ∀ (J : Cont [i64]) (st : S) (xs : List α) (ml : Mem 64),
      xs.length = n.toNat → LoopInv n.toNat st xs →
      (Arr st p xs ⋆ Rest n.toNat st xs) ml →
      wp Γ Q X (exitBody J n) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun xs' =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var xs'.1, Arg.var n, ()) } fun c =>
            .jnz (Arg.var c.1) (stepBody Js.1 xs'.1) (exitBody Js.1 xs'.1))
          Blocks.nil)
        entry) m := by
  refine wp_while_idx_ult (S := S × List α) n
    (fun k stxs ml => stxs.2.length = n.toNat ∧ LoopInv k stxs.1 stxs.2 ∧
      (Arr stxs.1 p stxs.2 ⋆ Rest k stxs.1 stxs.2) ml) ?_ ?_ ?_
  · intro J hJ
    exact hentry J fun st0 xs0 ml hlen hInv hm => hJ (st0, xs0) ml ⟨hlen, hInv, hm⟩
  · intro J i ⟨st, xs⟩ ml hlt hnoWrap ⟨hlen, hInv, hm⟩ hih
    have hltXs : i.toNat < xs.length := hlen ▸ hlt
    have hsplit := IndexedArrayAt.split_at_frame (Elem := Elem) hltXs hm
    refine hstep J i st xs ml hlt hlen hnoWrap hInv hsplit ?_
    intro st' x' ml' hInv' hm'
    have hmMerged := IndexedArrayAt.update_at_frame (Elem := Elem) hltXs hm'
    exact hih (st', xs.set i.toNat x') ml' ⟨by simp [hlen], hInv', hmMerged⟩
  · intro J ⟨st, xs⟩ ml ⟨hlen, hInv, hm⟩
    exact hexit J st xs ml hlen hInv hm

/-! ## 5. `Reads`-Parameterized Aliasing-Mode Synthesis (`<= std3`) -/

/-- Lift a single `Reads`-core WP proof to BOTH unary aliasing modes (`disj`, `inplace`). -/
theorem unaryAlias_from_core {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {res x : BitVec 64} {vx : α} {R : Mem 64 → Prop} {m : Mem 64}
    {mode : UnaryAliasMode} {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st res ⋆ F) m →
      rep.Reads st x vx m →
      wp Γ (Q F) X e m)
    (hpre : UnaryAliasPre rep mode st res x vx R m) :
    wp Γ (Q (UnaryAliasFrame rep mode st x vx R)) X e m := by
  cases mode with
  | disj =>
    dsimp only [UnaryAliasPre] at hpre
    have hslot : (rep.Slot st res ⋆ (rep.At st x vx ⋆ R)) m := by
      framecalc using hpre
    have hrx : rep.Reads st x vx m := by
      have h1 : (rep.At st x vx ⋆ (rep.Slot st res ⋆ R)) m := by
        framecalc using hpre
      exact rep.at_to_reads h1
    exact hcore (rep.At st x vx ⋆ R) hslot hrx
  | inplace =>
    rcases hpre with ⟨rfl, hm⟩
    have hslot : (rep.Slot st res ⋆ R) m :=
      sep_mono (fun _ hx => rep.at_to_slot hx) hm
    have hrx : rep.Reads st res vx m := rep.at_to_reads hm
    exact hcore R hslot hrx

theorem unaryAlias_disj {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {res x : BitVec 64} {vx : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st res ⋆ F) m → rep.Reads st x vx m → wp Γ (Q F) X e m)
    (hm : (rep.Slot st res ⋆ rep.At st x vx ⋆ R) m) :
    wp Γ (Q (rep.At st x vx ⋆ R)) X e m :=
  unaryAlias_from_core rep (mode := .disj) hcore hm

theorem unaryAlias_inplace {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {x : BitVec 64} {vx : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st x ⋆ F) m → rep.Reads st x vx m → wp Γ (Q F) X e m)
    (hm : (rep.At st x vx ⋆ R) m) :
    wp Γ (Q R) X e m :=
  unaryAlias_from_core rep (mode := .inplace) hcore ⟨rfl, hm⟩

/-- Lift a single `Reads`-core WP proof to ALL 5 binary aliasing modes
(`disj`, `inplace_l`, `inplace_r`, `eq_args`, `inplace_both`). -/
theorem binAlias_from_core {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {res x y : BitVec 64} {vx vy : α} {R : Mem 64 → Prop} {m : Mem 64}
    {mode : BinAliasMode} {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st res ⋆ F) m →
      rep.Reads st x vx m →
      rep.Reads st y vy m →
      wp Γ (Q F) X e m)
    (hpre : BinAliasPre rep mode st res x y vx vy R m) :
    wp Γ (Q (BinAliasFrame rep mode st x y vx vy R)) X e m := by
  cases mode with
  | disj =>
    dsimp only [BinAliasPre] at hpre
    have hslot : (rep.Slot st res ⋆ (rep.At st x vx ⋆ rep.At st y vy ⋆ R)) m := by
      framecalc using hpre
    have hrx : rep.Reads st x vx m := by
      have h1 : (rep.At st x vx ⋆ (rep.Slot st res ⋆ rep.At st y vy ⋆ R)) m := by
        framecalc using hpre
      exact rep.at_to_reads h1
    have hry : rep.Reads st y vy m := by
      have h1 : (rep.At st y vy ⋆ (rep.Slot st res ⋆ rep.At st x vx ⋆ R)) m := by
        framecalc using hpre
      exact rep.at_to_reads h1
    exact hcore (rep.At st x vx ⋆ rep.At st y vy ⋆ R) hslot hrx hry
  | inplace_l =>
    rcases hpre with ⟨rfl, hm⟩
    have hslot : (rep.Slot st res ⋆ (rep.At st y vy ⋆ R)) m := by
      have hm' : (rep.At st res vx ⋆ (rep.At st y vy ⋆ R)) m := by
        framecalc using hm
      exact sep_mono (fun _ hx => rep.at_to_slot hx) hm'
    have hrx : rep.Reads st res vx m :=
      rep.at_to_reads (by framecalc using hm : (rep.At st res vx ⋆ _) m)
    have hry : rep.Reads st y vy m :=
      rep.at_to_reads (by framecalc using hm : (rep.At st y vy ⋆ _) m)
    exact hcore (rep.At st y vy ⋆ R) hslot hrx hry
  | inplace_r =>
    rcases hpre with ⟨rfl, hm⟩
    have hslot : (rep.Slot st res ⋆ (rep.At st x vx ⋆ R)) m := by
      have hm' : (rep.At st res vy ⋆ (rep.At st x vx ⋆ R)) m := by
        framecalc using hm
      exact sep_mono (fun _ hx => rep.at_to_slot hx) hm'
    have hrx : rep.Reads st x vx m :=
      rep.at_to_reads (by framecalc using hm : (rep.At st x vx ⋆ _) m)
    have hry : rep.Reads st res vy m :=
      rep.at_to_reads (by framecalc using hm : (rep.At st res vy ⋆ _) m)
    exact hcore (rep.At st x vx ⋆ R) hslot hrx hry
  | eq_args =>
    rcases hpre with ⟨rfl, rfl, hm⟩
    have hslot : (rep.Slot st res ⋆ (rep.At st x vx ⋆ R)) m := by
      framecalc using hm
    have hrx : rep.Reads st x vx m :=
      rep.at_to_reads (by framecalc using hm : (rep.At st x vx ⋆ _) m)
    exact hcore (rep.At st x vx ⋆ R) hslot hrx hrx
  | inplace_both =>
    rcases hpre with ⟨rfl, rfl, rfl, hm⟩
    have hslot : (rep.Slot st res ⋆ R) m :=
      sep_mono (fun _ hx => rep.at_to_slot hx) hm
    have hrx : rep.Reads st res vx m := rep.at_to_reads hm
    exact hcore R hslot hrx hrx

theorem binAlias_disj {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {res x y : BitVec 64} {vx vy : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st res ⋆ F) m → rep.Reads st x vx m → rep.Reads st y vy m →
      wp Γ (Q F) X e m)
    (hm : (rep.Slot st res ⋆ rep.At st x vx ⋆ rep.At st y vy ⋆ R) m) :
    wp Γ (Q (rep.At st x vx ⋆ rep.At st y vy ⋆ R)) X e m :=
  binAlias_from_core rep (mode := .disj) hcore hm

theorem binAlias_inplace_l {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {x y : BitVec 64} {vx vy : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st x ⋆ F) m → rep.Reads st x vx m → rep.Reads st y vy m →
      wp Γ (Q F) X e m)
    (hm : (rep.At st x vx ⋆ rep.At st y vy ⋆ R) m) :
    wp Γ (Q (rep.At st y vy ⋆ R)) X e m :=
  binAlias_from_core rep (mode := .inplace_l) hcore ⟨rfl, hm⟩

theorem binAlias_inplace_r {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {x y : BitVec 64} {vx vy : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st y ⋆ F) m → rep.Reads st x vx m → rep.Reads st y vy m →
      wp Γ (Q F) X e m)
    (hm : (rep.At st x vx ⋆ rep.At st y vy ⋆ R) m) :
    wp Γ (Q (rep.At st x vx ⋆ R)) X e m :=
  binAlias_from_core rep (mode := .inplace_r) hcore ⟨rfl, hm⟩

theorem binAlias_eq_args {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {res x : BitVec 64} {vx : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st res ⋆ F) m → rep.Reads st x vx m → rep.Reads st x vx m →
      wp Γ (Q F) X e m)
    (hm : (rep.Slot st res ⋆ rep.At st x vx ⋆ R) m) :
    wp Γ (Q (rep.At st x vx ⋆ R)) X e m :=
  binAlias_from_core rep (mode := .eq_args) hcore ⟨rfl, rfl, hm⟩

theorem binAlias_inplace_both {S α : Type _} (rep : AliasRep S α)
    {Γ : Env} {rs : List Ty} {X : XPost} {e : Expr Val Cont rs}
    {st : S} {x : BitVec 64} {vx : α} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (Mem 64 → Prop) → Post rs}
    (hcore : ∀ F : Mem 64 → Prop,
      (rep.Slot st x ⋆ F) m → rep.Reads st x vx m → rep.Reads st x vx m →
      wp Γ (Q F) X e m)
    (hm : (rep.At st x vx ⋆ R) m) :
    wp Γ (Q R) X e m :=
  binAlias_from_core rep (mode := .inplace_both) hcore ⟨rfl, rfl, rfl, hm⟩

/-- Standard `AliasRep` for a single 64-bit cell (`cell64`). -/
@[expose] def aliasRepCell64 : AliasRep Unit (BitVec 64) :=
  AliasRep.ofAt
    (fun _ p m => ∃ w : BitVec 64, cell64 p w m)
    (fun _ p v => cell64 p v)
    (fun h => ⟨_, h⟩)

/-- Standard `AliasRep` for any 2-word 64-bit struct `Pair64At Inv`. -/
@[expose] def aliasRepPair64 {α : Type _} (Inv : BitVec 64 → BitVec 64 → α → Prop) :
    AliasRep Unit α :=
  AliasRep.ofAt
    (fun _ p => Pair64Slot p)
    (fun _ p v => Pair64At Inv p v)
    (fun ⟨w0, w1, _, hcells⟩ => ⟨w0, w1, hcells⟩)

/-! ### Tactic Syntax Declarations -/

syntax (name := tacFcallOomPtr) "fcall_oom_ptr" ppSpace colGt term
  (" => " (colGt ident)+)? (" using " colGt term)? (" on_fail " tacticSeq)? : tactic

syntax (name := tacFborrow) "fborrow" ppSpace colGt term
  (" at " colGt ident)? (" => " tacticSeq)? (ppSpace &"restore" ppSpace colGt term)? : tactic

syntax (name := tacFrestore) "frestore" ppSpace colGt term (" at " colGt ident)? : tactic

end

/-! ## 6. Meta Automation: `fcall_oom_ptr`, `fborrow`, & `frestore` -/

meta section

open Lean Meta Elab Tactic

private def matchSep? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOf ``Std.ExtHashMap.sep then
    let args := e.getAppArgs
    if args.size ≥ 2 then
      some (args[args.size - 2]!, args[args.size - 1]!)
    else none
  else
    none

private def mem64Type : Lean.Expr :=
  mkApp (mkConst ``Mem) (mkNatLit 64)

private def bv64Type : Lean.Expr :=
  mkApp (mkConst ``BitVec) (mkNatLit 64)

private def mkSep64 (P Q : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``Std.ExtHashMap.sep #[P, Q]

private def isBv64Zero (e : Lean.Expr) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some v ← Meta.getNatValue? (e.getArg! 1) then return v == 0
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      if let some v ← Meta.getNatValue? (e.getArg! 1) then return v == 0
  return false

/-- Match `p = 0#64` or `0#64 = p`, returning `p`. -/
private def matchEqZero? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some (_, lhs, rhs) := e.cleanupAnnotations.eq? | return none
  if ← isBv64Zero rhs then return some lhs
  if ← isBv64Zero lhs then return some rhs
  return none

/-- Match `p ≠ 0#64` (`Not (p = 0#64)` or `p = 0#64 → False`), returning `p`. -/
private def matchNeZero? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Not 1 then
    return ← matchEqZero? (e.getArg! 0)
  if let .forallE _ dom body _ := e then
    if body.cleanupAnnotations.isConstOf ``False then
      return ← matchEqZero? dom
  return none

/-- Match `(p = 0#64 → A) ∧ (p ≠ 0#64 → B)` (in either order), returning `p`. -/
private def matchOomPtrGuard? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``And 2 then
    let t1 := (e.getArg! 0).cleanupAnnotations
    let t2 := (e.getArg! 1).cleanupAnnotations
    if let (.forallE _ d1 _ _, .forallE _ d2 _ _) := (t1, t2) then
      if let (some p1, some p2) := (← matchEqZero? d1, ← matchNeZero? d2) then
        if ← withNewMCtxDepth (isDefEq p1 p2) then return some p1
      if let (some p1, some p2) := (← matchNeZero? d1, ← matchEqZero? d2) then
        if ← withNewMCtxDepth (isDefEq p1 p2) then return some p1
  return none

/-- Peel leading `∃` binders via `Exists.intro ?m`, returning the body goal. -/
private partial def peelExistsClean (g : MVarId) : MetaM MVarId := do
  let ty ← g.withContext do whnf (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``Exists 2 then
    let α := ty.getArg! 0
    let pred := ty.getArg! 1
    let gBody ← g.withContext do
      let mv ← mkFreshExprMVar (some α)
      let bodyTy := pred.beta #[mv]
      let gB ← mkFreshExprSyntheticOpaqueMVar bodyTy
      let u ← getLevel α
      g.assign (mkApp4 (mkConst ``Exists.intro [u]) α pred mv gB)
      pure gB.mvarId!
    peelExistsClean gBody
  else
    return g

/-- Step head `Expr.let_` nodes and split `Expr.jnz` via `FC.Head.head_wp_jnz`, killing the dead
arm (using `by decide` / `Bool.noConfusion` / `hp : p ≠ 0#64`) and returning the live arm. -/
private def stepPtrOomJnzDeadBranch (g0 : MVarId) (hpNe? : Option FVarId) : TacticM MVarId := do
  let mut g := g0
  let mut ty ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let mut fuel : Nat := 32
  while fuel > 0 && ty.isAppOfArity ``LeanQbe.T.wp 6 do
    fuel := fuel - 1
    let wpArgs := ty.getAppArgs
    let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
    if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      let s ← saveState
      match ← g.withContext (FC.Head.stepLetHead g wpArgs (e.getArg! 4) (e.getArg! 5)) with
      | some [gNext] =>
        g := gNext
        ty ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData.headBeta
      | _ => s.restore; break
    else
      break
  let (gT, gF) ←
    if ty.isAppOfArity ``LeanQbe.T.wp 6 then
      let wpArgs := ty.getAppArgs
      let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
      if e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
        let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
        let X := wpArgs[3]!; let m := wpArgs[5]!
        let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
        let vc := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.Ty.bool) c
        g.withContext <| FC.Head.assignHead2 g ``FC.Head.head_wp_jnz
          #[Γ, rs, Q, X, m, c, vc, e1, e2, FC.Head.mkRefl0 (Lean.mkConst ``Bool) vc]
      else
        setGoals [g]
        try evalTactic (← `(tactic| wp_unfold)) catch _ => pure ()
        let g' ← getMainGoal
        match ← g'.apply (mkConst ``And.intro) with
        | [a, b] => pure (a, b)
        | _ => throwError "fcall_oom_ptr: expected `Expr.jnz` after nullable-pointer call"
    else
      match ← g.apply (mkConst ``And.intro) with
      | [a, b] => pure (a, b)
      | _ => throwError "fcall_oom_ptr: expected `Expr.jnz` or `(_ → _) ∧ (_ → _)`"
  let tryCloseDead (gd : MVarId) : MetaM Bool := do
    let s ← saveState
    try
      let (hFv, gd1) ← gd.intro1P
      let closed ← gd1.withContext do
        let hTy ← instantiateMVars (← hFv.getType)
        let tgt ← instantiateMVars (← gd1.getType)
        let some (_, lhs, rhs) := hTy.cleanupAnnotations.eq? | return false
        let lhsW ← whnf lhs
        let rhsW ← whnf rhs
        -- Case 1: closed `true = false` or `false = true`
        if (lhsW.isConstOf ``Bool.true && rhsW.isConstOf ``Bool.false) ||
           (lhsW.isConstOf ``Bool.false && rhsW.isConstOf ``Bool.true) then
          let pf ← mkAppOptM ``Bool.noConfusion #[some tgt, some lhsW, some rhsW, some (.fvar hFv)]
          gd1.assign pf
          return true
        -- Case 2: `(p == 0#64) = true` or `(p != 0#64) = false` contradicting `hpFv : p ≠ 0#64`
        if let some hpFv := hpNe? then
          let hpTy ← instantiateMVars (← hpFv.getType)
          if let some p ← matchNeZero? hpTy then
            let zero64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
            let beqE ← mkAppM ``BEq.beq #[p, zero64]
            let bneE ← mkAppM ``bne #[p, zero64]
            if (← withNewMCtxDepth (isDefEq lhs beqE)) && rhsW.isConstOf ``Bool.true then
              let hEq ← mkAppM ``LawfulBEq.eq_of_beq #[.fvar hFv]
              let pf ← mkAppOptM ``False.elim #[some tgt, some (mkApp (.fvar hpFv) hEq)]
              gd1.assign pf
              return true
            if (← withNewMCtxDepth (isDefEq lhs bneE)) && rhsW.isConstOf ``Bool.false then
              let hEq ← mkAppM ``Iff.mp
                #[← mkAppM ``bne_eq_false_iff_eq_bv #[p, zero64], .fvar hFv]
              let pf ← mkAppOptM ``False.elim #[some tgt, some (mkApp (.fvar hpFv) hEq)]
              gd1.assign pf
              return true
        return false
      if closed then return true
      restoreState s; return false
    catch _ =>
      restoreState s; return false
  if ← tryCloseDead gT then
    let (hFv, gLive) ← gF.intro1P
    let gLive ← try gLive.clear hFv catch _ => pure gLive
    return gLive
  if ← tryCloseDead gF then
    let (hFv, gLive) ← gT.intro1P
    let gLive ← try gLive.clear hFv catch _ => pure gLive
    return gLive
  let tyT ← gT.withContext (gT.getType)
  let tyF ← gF.withContext (gF.getType)
  throwError "fcall_oom_ptr: neither `jnz` arm was dead:\n  T: {tyT}\n  F: {tyF}"

/-- Specialize newly introduced `(p = 0#64 → A) ∧ (p ≠ 0#64 → B)` (or single-armed `p = 0#64 → A` /
`p ≠ 0#64 → B`) postcondition hypotheses in the current branch. -/
private def specializePtrOomPostHyps (g0 : MVarId) (preFVars : FVarIdSet)
    (hpNe? : Option FVarId) : MetaM MVarId := do
  let mut g := g0
  let candFVs : Array FVarId ← g.withContext do
    let mut arr : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      arr := arr.push d.fvarId
    pure arr
  for fv in candFVs do
    let act? ← g.withContext do
      let some d := (← getLCtx).find? fv | return none
      let tyW := (← instantiateMVars d.type).cleanupAnnotations
      let tryFire (e : Lean.Expr) (t : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
        let .forallE _ dom _ _ := t.cleanupAnnotations | return none
        if let some (_, l, r) := dom.cleanupAnnotations.eq? then
          if ← withNewMCtxDepth (isDefEq l r) then
            let pf := mkApp e (← mkEqRefl l)
            return some (← inferType pf, pf)
        if let some hpFv := hpNe? then
          let hpTy ← instantiateMVars (← hpFv.getDecl).type
          if ← withNewMCtxDepth (isDefEq dom hpTy) then
            let pf := mkApp e (.fvar hpFv)
            return some (← inferType pf, pf)
        return none
      if tyW.isAppOfArity ``And 2 then
        let t1 := tyW.getArg! 0
        let t2 := tyW.getArg! 1
        let lhsPf := mkApp3 (mkConst ``And.left) t1 t2 (.fvar fv)
        if let some (pfTy, pf) ← tryFire lhsPf t1 then
          return some (d.userName, pfTy, pf)
        let rhsPf := mkApp3 (mkConst ``And.right) t1 t2 (.fvar fv)
        if let some (pfTy, pf) ← tryFire rhsPf t2 then
          return some (d.userName, pfTy, pf)
      if let some (pfTy, pf) ← tryFire (.fvar fv) tyW then
        return some (d.userName, pfTy, pf)
      return none
    if let some (nm, pfTy, pf) := act? then
      let gAss ← g.assert nm pfTy pf
      let (newFv, gInt) ← gAss.intro1P
      g ← try gInt.clear fv catch _ => pure gInt
      let tyW ← g.withContext do instantiateMVars (← newFv.getDecl).type
      if tyW.isAppOfArity ``And 2 then
        let gs ← g.cases newFv
        if let some sg := gs[0]? then
          g := sg.mvarId
  return g

/-- `fcall_oom_ptr`: step a nullable-pointer fallible call using `wp_call_spec_ext` directly
(zero `fcall!` stall!), split `p = 0#64 ∨ p ≠ 0#64`, discharge dead `jnz` arms (for both
`p == 0ULL` and `p != 0ULL`), specialize `(p = 0#64 → ...) ∧ (p ≠ 0#64 → ...)` postconditions,
run `fmono`, and apply optional `on_fail` tactic on the `p = 0#64` cleanup branch. -/
@[tactic tacFcallOomPtr] public def evalTacFcallOomPtr : Tactic := fun stx => do
  let `(tactic| fcall_oom_ptr $specStx $[=> $ids*]? $[using $uStx]? $[on_fail $failTac]?) := stx
    | throwUnsupportedSyntax
  let g0 ← getMainGoal
  let preFVars : FVarIdSet :=
    (← g0.getDecl).lctx.foldl (fun s d => s.insert d.fvarId) {}
  -- Step 1: apply `wp_call_spec_ext` directly (no `fcall!` stall!)
  evalTactic (← `(tactic| refine wp_call_spec_ext $specStx ?_; dsimp only [vals, Arg.val]))
  let mut gSpec ← getMainGoal
  let mut extraSideGoals : List MVarId := []
  -- Step 2: resolve existential witnesses & precondition via `using` or direct `lctx` match
  let mut resolved := false
  if let some uTerm := uStx then
    -- Try direct `refine $uTerm` (e.g. `using ⟨st0, R, hm, ?_⟩` or continuation lemma)
    let s ← saveState
    try
      setGoals [gSpec]
      evalTactic (← `(tactic| refine $uTerm))
      let gs ← getUnsolvedGoals
      if gs.length == 1 then
        gSpec := gs.head!
        resolved := true
      else
        s.restore
    catch _ => s.restore
  if !resolved then
    -- Peel leading `∃` into MVars and split `Pre ∧ Cont`
    let gBody ← peelExistsClean gSpec
    let bodyTy ← gBody.withContext do whnf (← instantiateMVars (← gBody.getType))
    if bodyTy.isAppOfArity ``And 2 then
      let [gPre, gCont] ← gBody.apply (mkConst ``And.intro)
        | throwError "fcall_oom_ptr: failed to split `Pre ∧ Cont` in spec"
      gSpec := gCont
      match uStx with
      | some uTerm =>
        setGoals [gPre]
        evalTactic (← `(tactic| exact $uTerm))
        let rem ← getUnsolvedGoals
        extraSideGoals := extraSideGoals ++ rem
      | none =>
        -- Scan `lctx` (newest first) for a direct `isDefEq` match solving `gPre` and unifying MVars
        let matched ← gPre.withContext do
          let tgt ← instantiateMVars (← gPre.getType)
          for d? in (← getLCtx).decls.toArray.reverse do
            let some d := d? | continue
            if d.isImplementationDetail then continue
            let s ← saveState
            if ← isDefEq d.type tgt then
              gPre.assign d.toExpr
              return true
            s.restore
          return false
        if !matched then
          extraSideGoals := extraSideGoals ++ [gPre]
    else
      gSpec := gBody
  -- Step 3: intro all `∀` binders of the continuation `∀ p ..., ... → wp Γ Q X (k (p, ())) m'`
  let (introFVs, gCont) ← gSpec.intros
  let mut gCur := gCont
  -- Optional renaming of newly introduced non-Prop binders (`=> p st1 ...`)
  if let some nameIds := ids then
    let mut newValFVs : Array FVarId := #[]
    for fv in introFVs do
      let isP ← gCur.withContext do isProp (← fv.getDecl).type
      if !isP then
        newValFVs := newValFVs.push fv
    for i in [:min nameIds.size newValFVs.size] do
      gCur ← gCur.rename newValFVs[i]! nameIds[i]!.getId
  -- Step 4: locate the returned pointer `p : BitVec 64`
  let pExpr? : Option Lean.Expr ← gCur.withContext do
    for fv in introFVs.reverse do
      let ty ← instantiateMVars (← fv.getDecl).type
      if let some p ← matchOomPtrGuard? ty then
        return some p
    for fv in introFVs do
      let ty ← instantiateMVars (← fv.getDecl).type
      if ← withNewMCtxDepth (isDefEq ty bv64Type) then
        return some (.fvar fv)
    return none
  let some pExpr := pExpr?
    | throwError "fcall_oom_ptr: could not locate returned `BitVec 64` pointer in continuation"
  -- Step 5: split `p = 0#64 ∨ p ≠ 0#64` via `Decidable.em`
  let eqZeroProp ← gCur.withContext do
    mkEq pExpr (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0))
  let emPf ← gCur.withContext do
    let inst ← synthInstance (mkApp (mkConst ``Decidable) eqZeroProp)
    pure (mkApp2 (mkConst ``Decidable.em) eqZeroProp inst)
  let gAss ← gCur.assert `hPtrNull (← gCur.withContext (inferType emPf)) emPf
  let (emFv, gInt) ← gAss.intro1P
  let subgoals ← gInt.cases emFv
  let #[sgZero, sgNonZero] := subgoals
    | throwError "fcall_oom_ptr: splitting `p = 0#64 ∨ p ≠ 0#64` did not produce 2 goals"
  -- Branch 0: `p = 0#64`
  let mut gZero := sgZero.mvarId
  let some hZeroExpr := sgZero.fields[0]?
    | throwError "fcall_oom_ptr: missing `p = 0#64` hypothesis"
  let hZeroFv := hZeroExpr.fvarId!
  gZero ← try
      gZero.withContext do
        pure (← substCore gZero hZeroFv (symm := false) (tryToSkip := false)).2
    catch _ =>
      setGoals [gZero]
      let hId := mkIdent (← gZero.withContext do pure (← hZeroFv.getDecl).userName)
      try evalTactic (← `(tactic| subst $hId)) catch _ => pure ()
      getMainGoal
  gZero ← stepPtrOomJnzDeadBranch gZero none
  gZero ← specializePtrOomPostHyps gZero preFVars none
  setGoals [gZero]
  try evalTactic (← `(tactic| fmono)) catch _ => pure ()
  gZero ← getMainGoal
  -- Branch 1: `p ≠ 0#64`
  let mut gNonZero := sgNonZero.mvarId
  let some hNeExpr := sgNonZero.fields[0]?
    | throwError "fcall_oom_ptr: missing `p ≠ 0#64` hypothesis"
  let hNeFv := hNeExpr.fvarId!
  gNonZero ← gNonZero.rename hNeFv `hPtrNe
  gNonZero ← stepPtrOomJnzDeadBranch gNonZero (some hNeFv)
  gNonZero ← specializePtrOomPostHyps gNonZero preFVars (some hNeFv)
  setGoals [gNonZero]
  try evalTactic (← `(tactic| fmono)) catch _ => pure ()
  gNonZero ← getMainGoal
  -- Step 6: apply optional `on_fail` tactic on the `p = 0#64` cleanup branch
  let mut failGoals : List MVarId := [gZero]
  if let some ftac := failTac then
    setGoals [gZero]
    evalTactic ftac
    failGoals := ← getUnsolvedGoals
  setGoals (failGoals ++ [gNonZero] ++ extraSideGoals)

/-! ### `fborrow` & `frestore` Tactic Implementation (`O(tree size)` Lens Rewriting) -/

/-- Walk a `⋆`-tree `P` to locate the first atom `Outer` such that `CtxBorrow Outer Inner ?Rest`
synthesizes, rewriting `Outer` to `Inner ⋆ Rest` in-place.
Returns `(P', Outer, Rest, pf : ∀ m, P m → P' m)`. -/
private partial def borrowInSepTree? (innerE : Lean.Expr) (P : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  -- First try synthesizing `CtxBorrow P innerE ?Rest` directly on `P`
  let saved ← saveState
  let restMv ← mkFreshExprMVar (some (Lean.Expr.forallE `_ mem64Type (mkSort .zero) .default))
  let clsTy := mkApp3 (mkConst ``CtxBorrow) P innerE restMv
  if let .some inst ← trySynthInstance clsTy then
    let restE ← instantiateMVars restMv
    let P' ← mkSep64 innerE restE
    let pf ← withLocalDeclD `m mem64Type fun m =>
      withLocalDeclD `h (mkApp P m) fun h => do
        let app := mkAppN (mkConst ``CtxBorrow.borrow) #[P, innerE, restE, inst, m, h]
        mkLambdaFVars #[m, h] app
    return some (P', P, restE, pf)
  restoreState saved
  if let some (P1, P2) := matchSep? P then
    if let some (P1', outerE, restE, pf1) ← borrowInSepTree? innerE P1 then
      let P' ← mkSep64 P1' P2
      let pf ← withLocalDeclD `m mem64Type fun m =>
        withLocalDeclD `h (mkApp P m) fun h => do
          let app ← mkAppM ``sep_mono_left #[pf1, h]
          mkLambdaFVars #[m, h] app
      return some (P', outerE, restE, pf)
    if let some (P2', outerE, restE, pf2) ← borrowInSepTree? innerE P2 then
      let P' ← mkSep64 P1 P2'
      let pf ← withLocalDeclD `m mem64Type fun m =>
        withLocalDeclD `h (mkApp P m) fun h => do
          let app ← mkAppM ``sep_mono_right #[pf2, h]
          mkLambdaFVars #[m, h] app
      return some (P', outerE, restE, pf)
  return none

/-- Extract a target predicate `T` (which may itself be a `⋆`-conjunction) from a `⋆`-tree `P`.
Returns `(rem?, pf)` where `pf : ∀ m, P m → T m` (if `rem? = none`) or
`pf : ∀ m, P m → (T ⋆ R) m` (if `rem? = some R`). -/
private partial def pullFromSepTree? (target P : Lean.Expr) :
    MetaM (Option (Option Lean.Expr × Lean.Expr)) := do
  -- 1. Direct match
  if ← withNewMCtxDepth (isDefEq target P) then
    let pf ← withLocalDeclD `m mem64Type fun m =>
      withLocalDeclD `h (mkApp P m) fun h =>
        mkLambdaFVars #[m, h] h
    return some (none, pf)
  -- 2. If `target` is itself `T1 ⋆ T2`, pull `T1` then pull `T2` from the remainder
  if let some (T1, T2) := matchSep? target then
    if let some (some rem1, pf1) ← pullFromSepTree? T1 P then
      if let some (rem2?, pf2) ← pullFromSepTree? T2 rem1 then
        match rem2? with
        | none =>
          let pf ← mkAppM ``sep_pull_pair0 #[pf1, pf2]
          return some (none, pf)
        | some rem2 =>
          let pf ← mkAppM ``sep_pull_pair1 #[pf1, pf2]
          return some (some rem2, pf)
  -- 3. Recurse into `P = P1 ⋆ P2`
  if let some (P1, P2) := matchSep? P then
    if let some (rem1?, pf1) ← pullFromSepTree? target P1 then
      match rem1? with
      | none =>
        let pf ← mkAppM ``sep_pull_l0 #[P2, pf1]
        return some (some P2, pf)
      | some R1 =>
        let pf ← mkAppM ``sep_pull_l1 #[P2, pf1]
        return some (some (← mkSep64 R1 P2), pf)
    if let some (rem2?, pf2) ← pullFromSepTree? target P2 then
      match rem2? with
      | none =>
        let pf ← mkAppM ``sep_pull_r0 #[P1, pf2]
        return some (some P1, pf)
      | some R2 =>
        let pf ← mkAppM ``sep_pull_r1 #[P1, pf2]
        return some (some (← mkSep64 P1 R2), pf)
  return none

/-- Collect all leaf atoms of a `⋆`-tree `P`. -/
private partial def collectSepAtoms (P : Lean.Expr) : Array Lean.Expr :=
  match matchSep? P with
  | some (P1, P2) => collectSepAtoms P1 ++ collectSepAtoms P2
  | none => #[P]

/-- Collect all spatial hypotheses `(fvarId, P, m)` in `lctx` (newest first). -/
private def findSpatialHyps (onlyHyp? : Option FVarId) :
    MetaM (Array (FVarId × Lean.Expr × Lean.Expr)) := do
  let mut arr : Array (FVarId × Lean.Expr × Lean.Expr) := #[]
  match onlyHyp? with
  | some fv =>
    let d ← fv.getDecl
    let ty ← instantiateMVars d.type
    if let .app P m := ty.cleanupAnnotations then
      let mTy ← try inferType m catch _ => return #[]
      if ← withNewMCtxDepth (isDefEq mTy mem64Type) then
        arr := arr.push (fv, P, m)
  | none =>
    for d? in (← getLCtx).decls.toArray.reverse do
      let some d := d? | continue
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.hasExprMVar then continue
      if let .app P m := ty.cleanupAnnotations then
        let mTy ← try inferType m catch _ => continue
        if ← withNewMCtxDepth (isDefEq mTy mem64Type) then
          arr := arr.push (d.fvarId, P, m)
  return arr

/-- Try to restore `outerE` inside spatial hypothesis `fv : P m` by finding an atom `Inner'`
such that `CtxBorrow outerE Inner' ?Rest'` synthesizes and `Inner' ⋆ Rest'` pulls out of `P`. -/
private def tryRestoreInHyp (g : MVarId) (outerE : Lean.Expr) (fv : FVarId) :
    MetaM (Option MVarId) := do
  let res? ← g.withContext do
    let d ← fv.getDecl
    let ty ← instantiateMVars d.type
    let .app P m := ty.cleanupAnnotations | return none
    let atoms := collectSepAtoms P
    for atom in atoms do
      let saved ← saveState
      let restMv ← mkFreshExprMVar (some (Lean.Expr.forallE `_ mem64Type (mkSort .zero) .default))
      let clsTy := mkApp3 (mkConst ``CtxBorrow) outerE atom restMv
      if let .some inst ← trySynthInstance clsTy then
        let restE ← instantiateMVars restMv
        let pairE ← mkSep64 atom restE
        if let some (rem?, pullPf) ← pullFromSepTree? pairE P then
          let newP ← match rem? with
            | none => pure outerE
            | some R => mkSep64 outerE R
          let restPf ← withLocalDeclD `m' mem64Type fun m' =>
            withLocalDeclD `h' (mkApp pairE m') fun h' => do
              let app := mkAppN (mkConst ``CtxBorrow.restore)
                #[outerE, atom, restE, inst, m', h']
              mkLambdaFVars #[m', h'] app
          let newVal ← match rem? with
            | none =>
              pure (mkApp2 restPf m (mkApp2 pullPf m (.fvar fv)))
            | some _ =>
              let pulled := mkApp2 pullPf m (.fvar fv)
              mkAppM ``sep_mono_left #[restPf, pulled]
          return some (d.userName, mkApp newP m, newVal)
      restoreState saved
    return none
  let some (userName, newTy, newVal) := res? | return none
  let gAss ← g.assert userName newTy newVal
  let (_, gInt) ← gAss.intro1P
  let gClean ← try gInt.clear fv catch _ => pure gInt
  return some gClean

/-- Attempt to advance any `MonoState` expressions inside `outerE` along `MonoState.Extends` edges
in `lctx` (returning candidate `Outer'` expressions, newest state first, followed by `outerE`). -/
private def candidateRestoredOuters (outerE : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let mut cands : Array Lean.Expr := #[]
  let lctx ← getLCtx
  for d? in lctx.decls.toArray.reverse do
    let some d := d? | continue
    if d.isImplementationDetail then continue
    let dTy ← instantiateMVars d.type
    if dTy.hasExprMVar then continue
    let dW := dTy.cleanupAnnotations.headBeta
    let args := dW.getAppArgs
    if args.size < 2 then continue
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    if a.hasExprMVar || b.hasExprMVar then continue
    if ← withNewMCtxDepth (isDefEq a b) then continue
    let body ← Meta.kabstract outerE a
    if body.hasLooseBVars then
      let cand := body.instantiate1 b
      let mut seen := false
      for c in cands do
        if ← withNewMCtxDepth (isDefEq c cand) then seen := true; break
      if !seen then cands := cands.push cand
  cands := cands.push outerE
  return cands

/-- `frestore Outer' [at h]`: fold `Inner' ⋆ Rest'` back into `Outer'` inside spatial hypothesis
`h` (or the newest matching spatial hypothesis) using `CtxBorrow.restore` in `O(tree size)`. -/
@[tactic tacFrestore] public def evalTacFrestore : Tactic := fun stx => do
  let `(tactic| frestore $outerStx $[at $hStx]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let outerE ← g.withContext (Term.elabTerm outerStx none)
  let onlyHyp? ← g.withContext do
    match hStx with
    | none => pure none
    | some hId =>
      match (← getLCtx).findFromUserName? hId.getId with
      | some d => pure (some d.fvarId)
      | none => throwError "frestore: unknown hypothesis `{hId.getId}`"
  let hyps ← g.withContext (findSpatialHyps onlyHyp?)
  for (fv, _, _) in hyps do
    if let some g' ← tryRestoreInHyp g outerE fv then
      replaceMainGoal [g']
      return
  throwError "frestore: could not find matching `Inner ⋆ Rest` for `{outerE}`"

/-- `fborrow Inner [at h] [=> tac] [restore Outer']`:
1. Borrows `Inner` from `Outer` in spatial hypothesis `h` (or the newest matching spatial hyp) via
   `CtxBorrow.borrow` in `O(tree size)`.
2. If `=> tac` is provided, runs `tac`, upgrades `Rest` across any new `MonoState.Extends` edges
   via `fmono`, and automatically restores `Outer'` (inferred or given by `restore Outer'`) via
   `CtxBorrow.restore`! -/
@[tactic tacFborrow] public def evalTacFborrow : Tactic := fun stx => do
  let `(tactic| fborrow $innerStx $[at $hStx]? $[=> $bodyTac]? $[restore $outerStx]?) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  let innerE ← g.withContext (Term.elabTerm innerStx none)
  let onlyHyp? ← g.withContext do
    match hStx with
    | none => pure none
    | some hId =>
      match (← getLCtx).findFromUserName? hId.getId with
      | some d => pure (some d.fvarId)
      | none => throwError "fborrow: unknown hypothesis `{hId.getId}`"
  let hyps ← g.withContext (findSpatialHyps onlyHyp?)
  let mut borrowed? : Option (MVarId × Lean.Expr) := none
  for (fv, P, m) in hyps do
    let res? ← g.withContext do
      let d ← fv.getDecl
      let some (P', outerE, _, pf) ← borrowInSepTree? innerE P | return none
      let newTy := mkApp P' m
      let newVal := mkApp2 pf m (.fvar fv)
      return some (d.userName, newTy, newVal, outerE)
    if let some (userName, newTy, newVal, outerE) := res? then
      let gAss ← g.assert userName newTy newVal
      let (_, gInt) ← gAss.intro1P
      let gClean ← try gInt.clear fv catch _ => pure gInt
      borrowed? := some (gClean, outerE)
      break
  let some (gBorrowed, origOuterE) := borrowed?
    | throwError "fborrow: no spatial hyp contains `Outer` with `CtxBorrow Outer {innerE} _`"
  match bodyTac with
  | none =>
    replaceMainGoal [gBorrowed]
  | some tac =>
    setGoals [gBorrowed]
    evalTactic tac
    let remGoals ← getUnsolvedGoals
    let mut finalGoals : List MVarId := []
    for gSub in remGoals do
      setGoals [gSub]
      try evalTactic (← `(tactic| fmono)) catch _ => pure ()
      let gMono ← getMainGoal
      let cands ← gMono.withContext do
        match outerStx with
        | some oStx => pure #[← Term.elabTerm oStx none]
        | none => candidateRestoredOuters origOuterE
      let mut gRestored := gMono
      let mut didRestore := false
      let subHyps ← gMono.withContext (findSpatialHyps none)
      for cand in cands do
        if didRestore then break
        for (fv, _, _) in subHyps do
          if let some g' ← tryRestoreInHyp gMono cand fv then
            gRestored := g'
            didRestore := true
            break
      if !didRestore && outerStx.isSome then
        throwError "fborrow: failed to restore requested outer context"
      finalGoals := finalGoals ++ [gRestored]
    setGoals finalGoals

end

end LeanQbe.T.FC.Ext
