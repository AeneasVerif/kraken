/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.Std.Array
public meta import LeanQbe.T.Logic.FrameCalc.Std.Array
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public meta import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTacticSyntax
public import LeanQbe.T.Logic.FrameCalcExt.StateLens
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
public import LeanQbe.T.Logic.Rep.Core
public import LeanQbe.T.Logic.Rep.Tup
public import LeanQbe.T.Logic.Rep.Array
public import LeanQbe.T.Logic.Rep.Slice
public import LeanQbe.T.Logic.Rep.RepSimpAttr
public meta import LeanQbe.T.Logic.Rep.RepSimpAttr
public import LeanQbe.T.Logic.Rep.Owned
public import LeanQbe.T.Logic.Rep.Functor
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Logic.Rep.Containers
public import LeanQbe.T.Logic.Rep.RoBridge

/-!
# Representation-Polymorphic `FrameCalc` Procedures & Tactics (`Logic.Rep.FrameCalcTactics`)

Meta/tactic layer for `LeanQbe.T.Rep`:
* `arrayBy_isArray` and `@[frameproc LeanQbe.T.Rep.arrayBy] arrayBySlice`.
* `repElem`, `pureSep`, `Rep.atPtr`, `Rep.argPred`, and `Rep.outSlot` `@[framecalc]` rules.
* Reflective `O(N)` separation-conjunction permuter `sep_perm_rep` (`RepSepExpr`).
* `fsteps_rep`, `fsteps_rep_nogrp`, `fcall_rep`, and `fwhile_rep` tactics.
-/

set_option autoImplicit false

namespace LeanQbe.T.Rep

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext

/-! ## 1. Named 2-Arg Byte-Encoded Element Predicate & Reflective `RepSepExpr` -/

@[expose] public section

/-- Named 2-arg byte-encoded element predicate `bytes p (toBytes a)` enabling `FC.Array.proc`
(`twoArgApp?`) and `@[framecalc]` `ruleFold` to round-trip inner-field reads and writes on
`arrayBy R` for any `BytesRep` aggregate. -/
def repElem {α : Type} (toBytes : α → List UInt8) (p : BitVec 64) (a : α) : Mem 64 → Prop :=
  bytes p (toBytes a)

set_option genSizeOf false in
set_option genInjectivity false in
/-- Reified `Mem 64 → Prop` separating-conjunction tree for `O(N)` reflective `sep_perm_rep`. -/
inductive RepSepExpr where
  | emp
  | atom (idx : Nat)
  | sep (l r : RepSepExpr)

noncomputable def RepSepExpr.eval (ctx : List (Mem 64 → Prop)) (e : RepSepExpr) : Mem 64 → Prop :=
  @RepSepExpr.rec (fun _ => Mem 64 → Prop) Std.ExtHashMap.emp
    (fun i => ctx.getD i Std.ExtHashMap.emp) (fun _ _ ihL ihR => ihL ⋆ ihR) e

noncomputable def RepSepExpr.flatten (e : RepSepExpr) : List Nat :=
  @RepSepExpr.rec (fun _ => List Nat) [] (fun i => [i]) (fun _ _ ihL ihR => ihL ++ ihR) e

noncomputable def repInsertNat (x : Nat) (ys : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [x]
    (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) ys

noncomputable def repSortNats (xs : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun x _ ih => repInsertNat x ih) xs

noncomputable def repNatListEq (xs ys : List Nat) : Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun ys => @List.casesOn Nat (fun _ => Bool) ys true (fun _ _ => false))
    (fun x _ ih ys =>
      @List.casesOn Nat (fun _ => Bool) ys false (fun y ys' => Nat.beq x y && ih ys'))
    xs ys

end

private def repEvalList (ctx : List (Mem 64 → Prop)) : List Nat → Mem 64 → Prop
  | [] => emp
  | i :: is => ctx.getD i emp ⋆ repEvalList ctx is

private theorem repEvalList_append (ctx : List (Mem 64 → Prop)) :
    ∀ (xs ys : List Nat), repEvalList ctx (xs ++ ys) = (repEvalList ctx xs ⋆ repEvalList ctx ys)
  | [], _ => (emp_sep _).symm
  | _ :: xs, ys => by
    dsimp only [List.cons_append, repEvalList]
    rw [repEvalList_append ctx xs ys, sep_assoc]

private theorem repSepExpr_eval_eq (ctx : List (Mem 64 → Prop)) :
    ∀ e : RepSepExpr, e.eval ctx = repEvalList ctx e.flatten
  | .emp => rfl
  | .atom _ => (sep_emp _).symm
  | .sep l r => by
    change (l.eval ctx ⋆ r.eval ctx) = repEvalList ctx (l.flatten ++ r.flatten)
    rw [repSepExpr_eval_eq ctx l, repSepExpr_eval_eq ctx r, repEvalList_append]

private theorem repEvalList_insert (ctx : List (Mem 64 → Prop)) (x : Nat) :
    ∀ xs : List Nat, repEvalList ctx (repInsertNat x xs) = (ctx.getD x emp ⋆ repEvalList ctx xs)
  | [] => rfl
  | y :: ys => by
    change repEvalList ctx (Bool.rec (y :: repInsertNat x ys) (x :: y :: ys) (Nat.ble x y)) = _
    cases Nat.ble x y
    · dsimp only [repEvalList]
      rw [repEvalList_insert ctx x ys, ← sep_assoc, sep_comm (ctx.getD y emp), sep_assoc]
    · rfl

private theorem repEvalList_sort (ctx : List (Mem 64 → Prop)) :
    ∀ xs : List Nat, repEvalList ctx (repSortNats xs) = repEvalList ctx xs
  | [] => rfl
  | x :: xs => by
    change repEvalList ctx (repInsertNat x (repSortNats xs)) = ctx.getD x emp ⋆ repEvalList ctx xs
    rw [repEvalList_insert, repEvalList_sort ctx xs]

private theorem eq_of_repNatListEq :
    ∀ {l₁ l₂ : List Nat}, repNatListEq l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | _ :: _, _ :: _, h => by
    have ⟨hxy, hrest⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.eq_of_beq_eq_true hxy, eq_of_repNatListEq hrest]

/-! ## 2. `IsArray` Bridges, `@[framecalc]` Rules & `pureSep` Extraction Combinators -/

public section

theorem repSepExpr_eq_of_perm (ctx : List (Mem 64 → Prop)) (e₁ e₂ : RepSepExpr)
    (h : repNatListEq (repSortNats e₁.flatten) (repSortNats e₂.flatten) = true) :
    e₁.eval ctx = e₂.eval ctx := by
  rw [repSepExpr_eval_eq, repSepExpr_eval_eq, ← repEvalList_sort ctx e₁.flatten,
    ← repEvalList_sort ctx e₂.flatten, eq_of_repNatListEq h]

theorem repSepExpr_cast_of_perm (ctx : List (Mem 64 → Prop)) (e₁ e₂ : RepSepExpr)
    (h : repNatListEq (repSortNats e₁.flatten) (repSortNats e₂.flatten) = true)
    {m : Mem 64} (hm : e₁.eval ctx m) : e₂.eval ctx m :=
  repSepExpr_eq_of_perm ctx e₁ e₂ h ▸ hm

theorem arrayBy_isArray {α : Type} (R : Rep α) : IsArray R.size R.atPtr (arrayBy R) :=
  ⟨arrayBy_nil R, arrayBy_cons R⟩

theorem arrayBy_isArray_of {α : Type} (R : Rep α) (n : Nat)
    (elem : BitVec 64 → α → Mem 64 → Prop) (hn : R.size = n) (helem : R.atPtr = elem) :
    IsArray n elem (arrayBy R) := by
  subst hn; subst helem; exact arrayBy_isArray R

theorem bv64_base_eq_add_mul_zero (b : BitVec 64) (n : Nat) :
    b = b + BitVec.ofNat 64 (n * 0) := by simp

theorem bv64_mul_ofNat_uncond (idx : BitVec 64) (n : Nat) :
    idx * BitVec.ofNat 64 n = BitVec.ofNat 64 (n * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_comm, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt idx.isLt]

theorem bv64_add_mul_ofNat_eq (b idx : BitVec 64) (n : Nat) :
    b + idx * BitVec.ofNat 64 n = b + BitVec.ofNat 64 (n * idx.toNat) := by
  rw [bv64_mul_ofNat_uncond]

theorem bv64_add_ofNat_mul_eq (b idx : BitVec 64) (n : Nat) :
    b + BitVec.ofNat 64 n * idx = b + BitVec.ofNat 64 (n * idx.toNat) := by
  rw [BitVec.mul_comm, bv64_mul_ofNat_uncond]

theorem bv64_add_stride1_eq (b idx : BitVec 64) :
    b + idx = b + BitVec.ofNat 64 (1 * idx.toNat) := by
  rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bv64_add_shl_nat_eq (b idx : BitVec 64) (sh n : Nat) (hn : 2 ^ sh = n) :
    b + (idx <<< sh) = b + BitVec.ofNat 64 (n * idx.toNat) := by
  subst hn; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, Nat.mul_comm (2 ^ sh), Nat.add_mod_mod]

theorem bv64_add_shl_bv_eq (b idx : BitVec 64) (sh : BitVec 64) (n : Nat) (hn : 2 ^ sh.toNat = n) :
    b + (idx <<< sh) = b + BitVec.ofNat 64 (n * idx.toNat) := by
  rw [BitVec.shiftLeft_eq']; exact bv64_add_shl_nat_eq b idx sh.toNat n hn

@[framecalc] theorem repElem_eq_bytes {α : Type} (toBytes : α → List UInt8)
    (p : BitVec 64) (a : α) : repElem toBytes p a = bytes p (toBytes a) := rfl

attribute [framecalc] LeanQbe.T.Rep.arrayBy_nil

@[framecalc →] theorem arrayBy_len0 {α : Type} (R : Rep α) (a : BitVec 64) (xs : List α)
    (h : xs.length = 0) (m : Mem 64) (hm : arrayBy R a xs m) : emp m := by
  rw [List.eq_nil_of_length_eq_zero h] at hm; exact hm

@[framecalc ←] theorem arrayBy_len0_of_emp {α : Type} (R : Rep α) (a : BitVec 64) (xs : List α)
    (h : xs.length = 0) (m : Mem 64) (hm : emp m) : arrayBy R a xs m := by
  rw [List.eq_nil_of_length_eq_zero h]; exact hm

@[framecalc →] theorem pureSep_to_emp (φ : Prop) (m : Mem 64) (hm : pureSep φ m) : emp m := hm.2

@[framecalc ←] theorem pureSep_of_emp (φ : Prop) (hφ : FC.Later φ) (m : Mem 64) (hm : emp m) :
    pureSep φ m := ⟨hφ, hm⟩

/-! ### Canonical `Rep.atPtr` Normalization Rules -/

@[framecalc] theorem scalar_atPtr_eq (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (p : BitVec 64) (v : Val t) :
    (BytesRep.scalar t h hpos).toRep.atPtr p v = cell (t := t) p v := rfl

@[framecalc norm] theorem u8_atPtr_norm (p : BitVec 64) (v : BitVec 8) :
    Rep.u8.atPtr p v = cell (t := i8) p v := rfl
@[framecalc norm] theorem u16_atPtr_norm (p : BitVec 64) (v : BitVec 16) :
    Rep.u16.atPtr p v = cell (t := i16) p v := rfl
@[framecalc norm] theorem u32_atPtr_norm (p : BitVec 64) (v : BitVec 32) :
    Rep.u32.atPtr p v = cell (t := i32) p v := rfl
@[framecalc norm] theorem u64_atPtr_norm (p : BitVec 64) (v : BitVec 64) :
    Rep.u64.atPtr p v = cell64 p v := rfl
@[framecalc norm] theorem f32_atPtr_norm (p : BitVec 64) (v : BitVec 32) :
    Rep.f32.atPtr p v = cell (t := LeanQbe.T.f32) p v := rfl
@[framecalc norm] theorem f64_atPtr_norm (p : BitVec 64) (v : BitVec 64) :
    Rep.f64.atPtr p v = cell (t := LeanQbe.T.f64) p v := rfl
@[framecalc norm] theorem bool_atPtr_norm (p : BitVec 64) (v : Bool) :
    Rep.bool.atPtr p v = cell (t := .bool) p v := rfl
@[framecalc norm] theorem unit_atPtr_norm (p : BitVec 64) (u : Unit) :
    Rep.unit.atPtr p u = bytes p [0] := rfl

@[framecalc] theorem mkRegHandle_atPtr_eq {α : Type} (sz al : Nat) (t : Ty)
    (toReg : α → Val t) (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (p : BitVec 64) (a : α) :
    (BytesRep.mkRegHandle sz al t toReg toB fromB hsz hal hdvd hlen hfb surj htf).toRep.atPtr p a =
      bytes p (toB a) := rfl

@[framecalc] theorem mkSroa_atPtr_eq {α : Type} (sz al : Nat) (ts : List Ty)
    (toRegs : α → Tup Val ts) (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (p : BitVec 64) (a : α) :
    (BytesRep.mkSroa sz al ts toRegs toB fromB hsz hal hdvd hlen hfb surj htf).toRep.atPtr p a =
      bytes p (toB a) := rfl

@[framecalc] theorem mkMemOnly_atPtr_eq {α : Type} (sz al : Nat)
    (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (p : BitVec 64) (a : α) :
    (BytesRep.mkMemOnly sz al toB fromB hsz hal hdvd hlen hfb surj htf).toRep.atPtr p a =
      bytes p (toB a) := rfl

@[framecalc] theorem mkMemOnly_argPred_eq {α : Type} (sz al : Nat)
    (toB : α → List UInt8) (fromB : List UInt8 → α)
    (hsz : 0 < sz) (hal : 0 < al) (hdvd : al ∣ sz)
    (hlen : ∀ a, (toB a).length = sz) (hfb : ∀ a, fromB (toB a) = a)
    (surj : Bool) (htf : surj = true → ∀ bs, bs.length = sz → toB (fromB bs) = bs)
    (vs : Tup Val [i64]) (a : α) :
    (BytesRep.mkMemOnly sz al toB fromB hsz hal hdvd hlen hfb surj htf).toRep.argPred vs a =
      bytes vs.1 (toB a) := rfl

/-! ### Canonical `Rep.argPred` & `Rep.outSlot` Framing Rules -/

@[framecalc ←] theorem scalar_argPred_bwd (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (vs : Tup Val [t]) (m : Mem 64) (hm : emp m) :
    (BytesRep.scalar t h hpos).toRep.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem scalar_argPred_of_eq (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (vs : Tup Val [t]) (a : Val t) (heq : FC.Later (vs.1 = a))
    (m : Mem 64) (hm : emp m) :
    (BytesRep.scalar t h hpos).toRep.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem scalar_argPred_to_emp (t : Ty) (h : t.size = 8 * t.bytes)
    (hpos : 0 < t.bytes) (vs : Tup Val [t]) (a : Val t) (m : Mem 64)
    (hm : (BytesRep.scalar t h hpos).toRep.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u8_argPred_bwd (vs : Tup Val [i8]) (m : Mem 64) (hm : emp m) :
    Rep.u8.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem u8_argPred_of_eq (vs : Tup Val [i8]) (a : BitVec 8)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.u8.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem u8_argPred_to_emp (vs : Tup Val [i8]) (a : BitVec 8)
    (m : Mem 64) (hm : Rep.u8.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u16_argPred_bwd (vs : Tup Val [i16]) (m : Mem 64) (hm : emp m) :
    Rep.u16.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem u16_argPred_of_eq (vs : Tup Val [i16]) (a : BitVec 16)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.u16.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem u16_argPred_to_emp (vs : Tup Val [i16]) (a : BitVec 16)
    (m : Mem 64) (hm : Rep.u16.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u32_argPred_bwd (vs : Tup Val [i32]) (m : Mem 64) (hm : emp m) :
    Rep.u32.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem u32_argPred_of_eq (vs : Tup Val [i32]) (a : BitVec 32)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.u32.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem u32_argPred_to_emp (vs : Tup Val [i32]) (a : BitVec 32)
    (m : Mem 64) (hm : Rep.u32.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem u64_argPred_bwd (vs : Tup Val [i64]) (m : Mem 64) (hm : emp m) :
    Rep.u64.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem u64_argPred_of_eq (vs : Tup Val [i64]) (a : BitVec 64)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.u64.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem u64_argPred_to_emp (vs : Tup Val [i64]) (a : BitVec 64)
    (m : Mem 64) (hm : Rep.u64.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem bool_argPred_bwd (vs : Tup Val [.bool]) (m : Mem 64) (hm : emp m) :
    Rep.bool.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem bool_argPred_of_eq (vs : Tup Val [.bool]) (a : Bool)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.bool.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem bool_argPred_to_emp (vs : Tup Val [.bool]) (a : Bool)
    (m : Mem 64) (hm : Rep.bool.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem unit_argPred_bwd (vs : Tup Val [i8]) (u : Unit) (m : Mem 64)
    (hm : emp m) : Rep.unit.argPred vs u m := ⟨trivial, hm⟩
@[framecalc →] theorem unit_argPred_to_emp (vs : Tup Val [i8]) (u : Unit)
    (m : Mem 64) (hm : Rep.unit.argPred vs u m) : emp m := hm.2

@[framecalc ←] theorem f32_argPred_bwd (vs : Tup Val [LeanQbe.T.f32]) (m : Mem 64) (hm : emp m) :
    Rep.f32.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem f32_argPred_of_eq (vs : Tup Val [LeanQbe.T.f32]) (a : BitVec 32)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.f32.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem f32_argPred_fwd (vs : Tup Val [LeanQbe.T.f32]) (a : BitVec 32)
    (m : Mem 64) (hm : Rep.f32.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem f64_argPred_bwd (vs : Tup Val [LeanQbe.T.f64]) (m : Mem 64) (hm : emp m) :
    Rep.f64.argPred vs vs.1 m := ⟨rfl, hm⟩
@[framecalc ←] theorem f64_argPred_of_eq (vs : Tup Val [LeanQbe.T.f64]) (a : BitVec 64)
    (heq : FC.Later (vs.1 = a)) (m : Mem 64) (hm : emp m) : Rep.f64.argPred vs a m := ⟨heq, hm⟩
@[framecalc →] theorem f64_argPred_fwd (vs : Tup Val [LeanQbe.T.f64]) (a : BitVec 64)
    (m : Mem 64) (hm : Rep.f64.argPred vs a m) : emp m := hm.2

@[framecalc ←] theorem fixedPtrFunRep_argPred_bwd (pTarget : BitVec 64)
    (vs : Tup Val [i64]) (u : Unit) (heq : FC.Later (vs.1 = pTarget))
    (m : Mem 64) (hm : emp m) : (fixedPtrFunRep pTarget).argPred vs u m := ⟨heq, hm⟩
@[framecalc →] theorem fixedPtrFunRep_argPred_fwd (pTarget : BitVec 64)
    (vs : Tup Val [i64]) (u : Unit) (m : Mem 64)
    (hm : (fixedPtrFunRep pTarget).argPred vs u m) : emp m := hm.2

@[framecalc norm] theorem u8_outSlot_norm (outs : Tup Val []) : Rep.u8.outSlot outs = emp := rfl
@[framecalc norm] theorem u16_outSlot_norm (outs : Tup Val []) : Rep.u16.outSlot outs = emp := rfl
@[framecalc norm] theorem u32_outSlot_norm (outs : Tup Val []) : Rep.u32.outSlot outs = emp := rfl
@[framecalc norm] theorem u64_outSlot_norm (outs : Tup Val []) : Rep.u64.outSlot outs = emp := rfl
@[framecalc norm] theorem f32_outSlot_norm (outs : Tup Val []) : Rep.f32.outSlot outs = emp := rfl
@[framecalc norm] theorem f64_outSlot_norm (outs : Tup Val []) : Rep.f64.outSlot outs = emp := rfl
@[framecalc norm] theorem bool_outSlot_norm (outs : Tup Val []) :
    Rep.bool.outSlot outs = emp := rfl
@[framecalc norm] theorem unit_outSlot_norm (outs : Tup Val []) :
    Rep.unit.outSlot outs = emp := rfl

@[simp] theorem bytesRep_u8_size   : BytesRep.u8.size   = 1 := rfl
@[simp] theorem bytesRep_u16_size  : BytesRep.u16.size  = 2 := rfl
@[simp] theorem bytesRep_u32_size  : BytesRep.u32.size  = 4 := rfl
@[simp] theorem bytesRep_u64_size  : BytesRep.u64.size  = 8 := rfl
@[simp] theorem bytesRep_ptr_size  : BytesRep.ptr.size  = 8 := rfl
@[simp] theorem bytesRep_f32_size  : BytesRep.f32.size  = 4 := rfl
@[simp] theorem bytesRep_f64_size  : BytesRep.f64.size  = 8 := rfl
@[simp] theorem bytesRep_bool_size : BytesRep.bool.size = 1 := rfl
@[simp] theorem bytesRep_unit_size : BytesRep.unit.size = 1 := rfl

@[simp] theorem bytesRep_u8_align   : BytesRep.u8.align   = 1 := rfl
@[simp] theorem bytesRep_u16_align  : BytesRep.u16.align  = 2 := rfl
@[simp] theorem bytesRep_u32_align  : BytesRep.u32.align  = 4 := rfl
@[simp] theorem bytesRep_u64_align  : BytesRep.u64.align  = 8 := rfl
@[simp] theorem bytesRep_ptr_align  : BytesRep.ptr.align  = 8 := rfl
@[simp] theorem bytesRep_f32_align  : BytesRep.f32.align  = 4 := rfl
@[simp] theorem bytesRep_f64_align  : BytesRep.f64.align  = 8 := rfl
@[simp] theorem bytesRep_bool_align : BytesRep.bool.align = 1 := rfl
@[simp] theorem bytesRep_unit_align : BytesRep.unit.align = 1 := rfl

attribute [rep_simp]
  bytesRep_u8_size bytesRep_u16_size bytesRep_u32_size bytesRep_u64_size bytesRep_ptr_size
  bytesRep_f32_size bytesRep_f64_size bytesRep_bool_size bytesRep_unit_size
  pureSep_sep_l pureSep_sep_r pureSep_true pureSep_false
  Rep.prod_argPred_append RepPack.argPred_cons_append
  arrayBy_nil arrayBy_cons
  arrayBy_u8_eq arrayBy_u16_eq arrayBy_u32_eq arrayBy_u64_eq_array64 arrayBy_ptr_eq_array64
  arrayBy_f32_eq arrayBy_f64_eq arrayBy_bool_eq
  OptArgPred_none OptArgPred_some ExpArgPred_ok ExpArgPred_error
  regionsList_nil regionsList_cons LiveAllocMap.insert_self LiveAllocMap.erase_self

macro "rep_simp" : tactic => `(tactic| simp only [rep_simp])
macro "rep_simp_all" : tactic => `(tactic| simp only [rep_simp] at *)

/-! ### `pureSep` Post-Call Extraction Combinators (`fcall_rep`, `fsteps_rep`) -/

theorem strip_pureSep_atom (φ : Prop) (m : Mem 64) (hm : pureSep φ m) : φ ∧ emp m := hm

theorem strip_pureSep_left {P P' Q : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, P m → φ ∧ P' m) (m : Mem 64) (hm : (P ⋆ Q) m) : φ ∧ (P' ⋆ Q) m := by
  obtain ⟨m₁, m₂, hu, hd, hp, hq⟩ := sep_iff.mp hm
  obtain ⟨hφ, hp'⟩ := h m₁ hp
  exact ⟨hφ, sep_iff.mpr ⟨m₁, m₂, hu, hd, hp', hq⟩⟩

theorem strip_pureSep_left_emp {P Q : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, P m → φ ∧ emp m) (m : Mem 64) (hm : (P ⋆ Q) m) : φ ∧ Q m := by
  have ⟨hφ, hq⟩ := strip_pureSep_left h m hm
  exact ⟨hφ, by rwa [emp_sep] at hq⟩

theorem strip_pureSep_right {P Q Q' : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, Q m → φ ∧ Q' m) (m : Mem 64) (hm : (P ⋆ Q) m) : φ ∧ (P ⋆ Q') m := by
  obtain ⟨m₁, m₂, hu, hd, hp, hq⟩ := sep_iff.mp hm
  obtain ⟨hφ, hq'⟩ := h m₂ hq
  exact ⟨hφ, sep_iff.mpr ⟨m₁, m₂, hu, hd, hp, hq'⟩⟩

theorem strip_pureSep_right_emp {P Q : Mem 64 → Prop} {φ : Prop}
    (h : ∀ m, Q m → φ ∧ emp m) (m : Mem 64) (hm : (P ⋆ Q) m) : φ ∧ P m := by
  have ⟨hφ, hp⟩ := strip_pureSep_right h m hm
  exact ⟨hφ, by rwa [sep_emp] at hp⟩

/-! ### Tactic Syntax (`fsteps_rep`, `fcall_rep`, `fwhile_rep`, `sep_perm_rep`, `wf_rep`) -/

syntax (name := grindFstepsRep) "fsteps_rep" : grind
syntax (name := tacFstepsRep) "fsteps_rep" : tactic
syntax (name := grindFstepsRepNogrp) "fsteps_rep_nogrp" : grind
syntax (name := tacFstepsRepNogrp) "fsteps_rep_nogrp" : tactic

syntax (name := grindFcallRep) "fcall_rep" (ppSpace colGt term)? (" using " term)? : grind
syntax (name := tacFcallRep) "fcall_rep" (ppSpace colGt term)? (" using " term)? : tactic

syntax (name := grindFwhileRep) "fwhile_rep"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : grind

syntax (name := tacFwhileRep) "fwhile_rep"
  (ppSpace "(" &"proj" " := " term ")")? ppSpace "(" &"μ" " := " term ")"
  ppSpace "(" &"inv" " := " term ")"
  (ppSpace "(" &"mem" " := " term ")")? (ppSpace "(" &"R" " := " term ")")? : tactic

syntax (name := tacSepPermRep) "sep_perm_rep" (ppSpace colGt term)? : tactic

end

/-! ## 3. `@[frameproc LeanQbe.T.Rep.arrayBy] arrayBySlice` -/

public meta section

namespace FC.Rep

open _root_.Lean _root_.Lean.Meta
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep

initialize repSizeMemoRef : IO.Ref (List (Lean.Expr × Option Nat)) ← IO.mkRef []

initialize FC.registerAddrCacheClearer (repSizeMemoRef.set [])

private def lookupRepSizeMemo? (k : Lean.Expr) : List (Lean.Expr × Option Nat) → Option (Option Nat)
  | [] => none
  | (e, v) :: rest => if e == k then some v else lookupRepSizeMemo? k rest

private def evalRepSizeMemo (α R : Lean.Expr) : MetaM (Option Nat) := do
  let cacheable := !R.hasFVar && !R.hasMVar && !R.hasLooseBVars &&
    !α.hasFVar && !α.hasMVar && !α.hasLooseBVars
  if cacheable then
    if let some res := lookupRepSizeMemo? R (← repSizeMemoRef.get) then return res
  let sizeWhnf ← whnf (mkApp2 (mkConst ``LeanQbe.T.Rep.Rep.size) α R)
  let n? := match FC.natLit? sizeWhnf with
    | some n => if n > 0 then some n else none
    | none => none
  if cacheable then
    repSizeMemoRef.modify fun m => (R, n?) :: (if m.length > 128 then [] else m)
  return n?

private def resolveRepElem (α R : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let atPtrRaw := mkApp2 (mkConst ``LeanQbe.T.Rep.Rep.atPtr) α R
  let atPtrW ← whnf atPtrRaw
  if !atPtrW.isLambda then
    return (atPtrW, ← mkExpectedTypeHint (← mkEqRefl atPtrW) (← mkEq atPtrRaw atPtrW))
  let repElem? ← lambdaTelescope atPtrW fun xs body => do
    if xs.size != 2 then return none
    let pFv := xs[0]!; let aFv := xs[1]!; let b := body.consumeMData
    let bs? : Option Lean.Expr :=
      if b.isAppOfArity ``LeanQbe.T.bytes 2 && b.getArg! 0 == pFv then some (b.getArg! 1)
      else if b.isAppOfArity ``Eq 3 && (b.getArg! 1).isAppOfArity ``List.At 2 &&
          (b.getArg! 1).getArg! 1 == pFv then some ((b.getArg! 1).getArg! 0)
      else none
    let some bs := bs? | return none
    if bs.containsFVar pFv.fvarId! then return none
    let toBytesFn ←
      if bs.isApp && bs.appArg! == aFv && !bs.appFn!.containsFVar aFv.fvarId! then pure bs.appFn!
      else mkLambdaFVars #[aFv] bs
    let cand := mkApp2 (mkConst ``LeanQbe.T.Rep.repElem) α toBytesFn
    if ← withNewMCtxDepth (isDefEq atPtrRaw cand) then
      return some (cand, ← mkExpectedTypeHint (← mkEqRefl cand) (← mkEq atPtrRaw cand))
    return none
  if let some res := repElem? then return res
  return (atPtrRaw, ← mkEqRefl atPtrRaw)

private def arrayByKind : FC.Array.Kind := fun e => do
  unless e.isAppOfArity ``LeanQbe.T.Rep.arrayBy 4 do return none
  let α := e.getArg! 0; let R := e.getArg! 1
  let some n ← evalRepSizeMemo α R | return none
  let nE := mkNatLit n
  let hn ← mkExpectedTypeHint (← mkEqRefl nE) (← mkEq (mkApp2 (mkConst ``Rep.size) α R) nE)
  let (elem, helem) ← resolveRepElem α R
  return some {
    addr := e.getArg! 2, list := e.getArg! 3, elemBytes := n, elem := elem
    arr := mkApp2 (mkConst ``LeanQbe.T.Rep.arrayBy) α R
    isArray := mkAppN (mkConst ``LeanQbe.T.Rep.arrayBy_isArray_of) #[α, R, nE, elem, hn, helem]
  }

private def twoArgAppRep? (fn e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  unless e.isApp && e.appFn!.isApp do return none
  let f := e.appFn!.appFn!
  if f == fn || (← withNewMCtxDepth (withReducible (isDefEq f fn))) then
    return some (e.appFn!.appArg!, e.appArg!)
  return none

private def matchRestRep (view : FC.Array.View) (k delta xs pre suf : Lean.Expr) : MetaM Bool := do
  let some (_, preXs) ← twoArgAppRep? view.arr pre | return false
  let some (_, sufXs) ← twoArgAppRep? view.arr suf | return false
  let tk ← mkAppM ``List.take #[k, xs]
  unless ← (if preXs == tk then pure true else withReducible (isDefEq preXs tk)) do return false
  let dp ← mkAppM ``List.drop #[← mkAppM ``HAdd.hAdd #[k, delta], xs]
  if sufXs == dp then pure true else withReducible (isDefEq sufXs dp)

private def isBv64TyExpr (ty : Lean.Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity ``BitVec 1 && FC.natLit? ty.appArg! == some 64

private partial def evalBv64ConstLit? (e0 : Lean.Expr) : Option Nat :=
  let e := e0.consumeMData
  if let some n := FC.natLit? e then some (n % (2 ^ 64))
  else if e.isAppOfArity ``HAdd.hAdd 6 && isBv64TyExpr (e.getArg! 0) then do
    some (((← evalBv64ConstLit? (e.getArg! 4)) + (← evalBv64ConstLit? (e.getArg! 5))) % (2 ^ 64))
  else if e.isAppOfArity ``HMul.hMul 6 && isBv64TyExpr (e.getArg! 0) then do
    some (((← evalBv64ConstLit? (e.getArg! 4)) * (← evalBv64ConstLit? (e.getArg! 5))) % (2 ^ 64))
  else none

private def mkToNat64Expr (x : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x

private def mkScaledAddrRhs (b : Lean.Expr) (n : Nat) (k : Lean.Expr) : MetaM Lean.Expr := do
  let nk ← mkAppM ``HMul.hMul #[mkNatLit n, k]
  mkAppM ``HAdd.hAdd #[b, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nk]

private def matchScaledElemAddr? (b eAddr : Lean.Expr) (n : Nat) :
    FC.GrindContextM (Option (Lean.Expr × Lean.Expr)) := do
  let e := eAddr.consumeMData
  let alignBase? (bCand : Lean.Expr) : FC.GrindContextM (Option (Option Lean.Expr)) := do
    if bCand == b then return some none
    if let some h ← FC.egraphEq? bCand b then return some (some h)
    if let some h? ← FC.proveArgEq? bCand b (useSolver := false) then return some h?
    return none
  if let some hBase? ← alignBase? e then
    let k := mkNatLit 0
    let rhs ← FC.withCtx (mkScaledAddrRhs b n k)
    let h0 := mkApp2 (mkConst ``LeanQbe.T.Rep.bv64_base_eq_add_mul_zero) b (mkNatLit n)
    let pf ← FC.withCtx do
      let p ← match hBase? with | none => pure h0 | some hb => mkEqTrans hb h0
      mkExpectedTypeHint p (← mkEq eAddr rhs)
    return some (k, pf)
  unless e.isAppOfArity ``HAdd.hAdd 6 && isBv64TyExpr (e.getArg! 0) do return none
  let lhs := e.getArg! 4; let off := (e.getArg! 5).consumeMData
  let some hBase? ← alignBase? lhs | return none
  let transportBase (rawPfOnB : Lean.Expr) (k : Lean.Expr) : MetaM Lean.Expr := do
    let rhs ← mkScaledAddrRhs b n k
    let pf ← match hBase? with
      | none => pure rawPfOnB
      | some hb =>
        mkEqTrans (← mkCongrFun (← mkCongrArg e.appFn!.appFn! hb) (e.getArg! 5)) rawPfOnB
    mkExpectedTypeHint pf (← mkEq eAddr rhs)
  if let some c := evalBv64ConstLit? off then
    if c % n == 0 then
      let k := mkNatLit (c / n)
      return some (k, ← FC.withCtx do transportBase (← mkEqRefl (← mkScaledAddrRhs b n k)) k)
  if off.isAppOfArity ``HMul.hMul 6 && isBv64TyExpr (off.getArg! 0) then
    let m1 := off.getArg! 4; let m2 := off.getArg! 5
    if FC.natLit? m2 == some n then
      let k := mkToNat64Expr m1
      let raw := mkApp3 (mkConst ``LeanQbe.T.Rep.bv64_add_mul_ofNat_eq) b m1 (mkNatLit n)
      return some (k, ← FC.withCtx (transportBase raw k))
    if FC.natLit? m1 == some n then
      let k := mkToNat64Expr m2
      let raw := mkApp3 (mkConst ``LeanQbe.T.Rep.bv64_add_ofNat_mul_eq) b m2 (mkNatLit n)
      return some (k, ← FC.withCtx (transportBase raw k))
  if off.isAppOfArity ``HShiftLeft.hShiftLeft 6 && isBv64TyExpr (off.getArg! 0) &&
      isBv64TyExpr (off.getArg! 2) then
    let idx := off.getArg! 4; let shE := off.getArg! 5
    if let some sh := FC.natLit? shE then
      if sh < 64 && (2 ^ sh == n) then
        let k := mkToNat64Expr idx
        let pf ← FC.withCtx do
          let hPow ← mkEqRefl (mkNatLit n)
          let fn := if (off.getArg! 1).isConstOf ``Nat then ``LeanQbe.T.Rep.bv64_add_shl_nat_eq
            else ``LeanQbe.T.Rep.bv64_add_shl_bv_eq
          transportBase (mkAppN (mkConst fn) #[b, idx, shE, mkNatLit n, hPow]) k
        return some (k, pf)
  if n == 1 then
    let k := mkToNat64Expr off
    return some (k, ← FC.withCtx (transportBase (mkApp2 (mkConst ``bv64_add_stride1_eq) b off) k))
  return none

private def matchSubElemAddr? (b a bs : Lean.Expr) (n : Nat) :
    FC.GrindContextM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let aC := a.consumeMData
  unless aC.isAppOfArity ``HAdd.hAdd 6 && isBv64TyExpr (aC.getArg! 0) do return none
  let some rem := evalBv64ConstLit? (aC.getArg! 5) | return none
  unless rem < n do return none
  let some lenE ← FC.Bytes.targetLen? bs | return none
  let some len := FC.natLit? lenE | return none
  unless rem + len ≤ n do return none
  let a0 := aC.getArg! 4
  let some (k, haddr) ← matchScaledElemAddr? b a0 n | return none
  return some (a0, k, haddr)

private def tryFocusArrayByDirect? (view : FC.Array.View) (tgt : Lean.Expr) :
    FC.GrindContextM (Option FC.ProcResult) := do
  let n := view.elemBytes; let b := view.addr; let xs := view.list
  let elemTgt? : Option (Lean.Expr × Option Lean.Expr) ← FC.withCtx do
    if let some (a, _) ← twoArgAppRep? view.elem tgt then return some (a, none)
    if let some (a, bs) := FC.Bytes.bytesView? tgt then return some (a, some bs)
    return none
  let some (a, bs?) := elemTgt? | return none
  let matchRes? ← do
    if let some (k, haddr) ← matchScaledElemAddr? b a n then pure (some (a, k, haddr))
    else match bs? with | some bs => matchSubElemAddr? b a bs n | none => pure none
  let some (elemAddr, k, haddr) := matchRes? | return none
  if xs.isAppOf ``List.cons then
    if (FC.natLit? k).isSome then return none
    if (← FC.discharge? (← FC.withCtx (mkEq k (mkNatLit 0)))).isSome then return none
    if (← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[mkNatLit 1, k]))).isSome then return none
  let cLt ← FC.withCtx do mkAppM ``LT.lt #[k, ← mkAppM ``List.length #[xs]]
  let some pLt ← FC.discharge? cLt | return some (.blocked #[m!"{cLt} (index {k} bounds)"])
  let eq ← FC.withCtx (mkAppM ``LeanQbe.T.FC.IsArray.split_mul_at
    #[view.isArray, b, elemAddr, xs, k, haddr, pLt])
  let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return none
  let sc ← FC.getSC
  let fold : FC.Fold := fun outs => do
    let #[mid, pre, suf] := outs | return none
    let some (_, v') ← twoArgAppRep? view.elem mid | return none
    unless ← matchRestRep view k (mkNatLit 1) xs pre suf do return none
    let eqR ← mkAppM ``LeanQbe.T.FC.IsArray.split_replace_mul_at
      #[view.isArray, b, elemAddr, xs, v', k, haddr, pLt]
    let some (_, lhsR, rhsR) := (← inferType eqR).eq? | return none
    return some (lhsR, ← FC.eqImp sc.memTy rhsR eqR, #[])
  return some (.rewrite rhs eq m!"arrayBy element [{k}]" fold)

/-- Registered `framecalc` procedure for `LeanQbe.T.Rep.arrayBy`. -/
@[frameproc LeanQbe.T.Rep.arrayBy] def arrayBySlice : FC.FrameProc := fun inp => do
  if let some view ← FC.withCtx (arrayByKind inp.src) then
    if view.elemBytes > 0 then
      let tgt ← instantiateMVars inp.tgt
      if let some res ← tryFocusArrayByDirect? view tgt then
        return res
  FC.Array.proc arrayByKind inp

end FC.Rep

end

/-! ## 4. Protected Spatial Heads, `fsteps_rep`, `fcall_rep`, `fwhile_rep`, `sep_perm_rep`, `wf_rep`
-/

meta section

open _root_.Lean _root_.Lean.Elab _root_.Lean.Meta _root_.Lean.Elab.Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)

private def isRepProtectedSpatialHead (n : Name) : Bool :=
  n == ``FixedBufAt || n == ``arrayBySlack || n == ``pureSep ||
    n == ``Rep.outSlot || n == ``Rep.argPred || n == ``Rep.atPtr || n == ``Rep.retPost ||
    n == ``SpanAt || n == ``ArenaBufAt || n == ``DynBufPayload ||
    n == ``OptArgPred || n == ``ExpArgPred

initialize FC.registerProtectedSpatialHead isRepProtectedSpatialHead

@[noinline] private def getUserDecls : MetaM (List LocalDecl) := do
  return (← getLCtx).decls.toList.filterMap fun d? =>
    match d? with
    | some d => if d.isImplementationDetail then none else some d
    | none => none

private def normGroundNatArg? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if e.isRawNatLit || e.hasFVar || e.hasExprMVar then return none
  if (← getNatValue? e).isSome then return none
  let some k := (← withDefault (whnf e)).rawNatLit? | return none
  return some (mkNatLit k)

private def normGroundNatBinRel? (propW : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let args? : Option (Lean.Expr × Lean.Expr) :=
    if let some (ty, l, r) := propW.eq? then
      if ty.isConstOf ``Nat then some (l, r) else none
    else if (propW.isAppOfArity ``LE.le 4 || propW.isAppOfArity ``LT.lt 4) &&
        (propW.getArg! 0).isConstOf ``Nat then
      some (propW.getArg! 2, propW.getArg! 3)
    else none
  let some (l, r) := args? | return none
  let l? ← normGroundNatArg? l; let r? ← normGroundNatArg? r
  if l?.isNone && r?.isNone then return none
  return some (mkApp2 propW.appFn!.appFn! (l?.getD l) (r?.getD r))

private def findPureInDecls? (propW : Lean.Expr) : List LocalDecl → MetaM (Option Lean.Expr)
  | [] => return none
  | d :: ds => do
    let dTy ← instantiateMVars d.type
    if dTy.isAppOfArity ``CtxBox 1 then
      let inner := dTy.appArg!
      let innerPf := mkApp2 (mkConst ``CtxBox.elim) inner d.toExpr
      if ← withNewMCtxDepth (isDefEq inner propW) then return some innerPf
      if inner.isAppOfArity ``And 2 then
        let l := inner.getArg! 0; let r := inner.getArg! 1
        if ← withNewMCtxDepth (isDefEq l propW) then
          return some (mkApp3 (mkConst ``And.left) l r innerPf)
        if ← withNewMCtxDepth (isDefEq r propW) then
          return some (mkApp3 (mkConst ``And.right) l r innerPf)
    if dTy.isAppOfArity ``FixedBufFits 4 then
      let f1 := Lean.Expr.proj ``FixedBufFits 0 d.toExpr
      if ← withNewMCtxDepth (isDefEq (← inferType f1) propW) then return some f1
    findPureInDecls? propW ds

private partial def solveRepPureGoal? (prop0 : Lean.Expr) (depth : Nat := 6) :
    FC.GrindContextM (Option Lean.Expr) := do
  if depth == 0 then return none
  let prop ← FC.withCtx do instantiateMVars prop0
  if let some pf ← FC.discharge? prop then return some pf
  let propW := prop.cleanupAnnotations.headBeta
  if let some prop' ← FC.withCtx (normGroundNatBinRel? propW) then
    if let some pf ← solveRepPureGoal? prop' (depth - 1) then
      return some (← FC.withCtx (mkExpectedTypeHint pf prop))
  if propW.isAppOfArity ``CtxBox 1 then
    let inner := propW.appArg!
    if let some pf ← solveRepPureGoal? inner (depth - 1) then
      return some (mkApp2 (mkConst ``CtxBox.intro) inner pf)
  if propW.isAppOfArity ``And 2 then
    let a := propW.getArg! 0; let b := propW.getArg! 1
    if let some pa ← solveRepPureGoal? a (depth - 1) then
      if let some pb ← solveRepPureGoal? b (depth - 1) then
        return some (mkApp4 (mkConst ``And.intro) a b pa pb)
  if propW.isAppOfArity ``FixedBufFits 4 then
    let α := propW.getArg! 0; let R := propW.getArg! 1
    let N := propW.getArg! 2; let p := propW.getArg! 3
    let rRep ← FC.withCtx (mkAppM ``BytesRep.toRep #[R])
    let fbBytes := mkApp3 (mkConst ``fixedBufBytes)
      (← FC.withCtx (mkAppM ``Rep.size #[rRep])) N (← FC.withCtx (mkAppM ``Rep.align #[rRep]))
    let two64 ← FC.withCtx (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
    let c1 := mkAppN (mkConst ``Rep.Fits) #[α, rRep, p, N]
    let c2 ← FC.withCtx (mkAppM ``LT.lt #[fbBytes, two64])
    let c3 ← FC.withCtx do
      let pNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) p
      mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[pNat, fbBytes], two64]
    if let some p1 ← solveRepPureGoal? c1 (depth - 1) then
      if let some p2 ← solveRepPureGoal? c2 (depth - 1) then
        if let some p3 ← solveRepPureGoal? c3 (depth - 1) then
          return some (mkAppN (mkConst ``FixedBufFits.mk) #[α, R, N, p, p1, p2, p3])
  if propW.isAppOfArity ``Rep.Fits 4 then
    let α := propW.getArg! 0; let R := propW.getArg! 1
    let p := propW.getArg! 2; let n := propW.getArg! 3
    let prodE ← FC.withCtx (mkAppM ``HMul.hMul #[mkApp2 (mkConst ``Rep.size) α R, n])
    let two64 ← FC.withCtx (mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])
    let pNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) p
    let c1 ← FC.withCtx (mkAppM ``LT.lt #[prodE, two64])
    let c2 ← FC.withCtx (mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[pNat, prodE], two64])
    if let some p1 ← solveRepPureGoal? c1 (depth - 1) then
      if let some p2 ← solveRepPureGoal? c2 (depth - 1) then
        return some (mkApp4 (mkConst ``And.intro) c1 c2 p1 p2)
  FC.withCtx do findPureInDecls? propW (← getUserDecls)

initialize FC.registerFcallPureCloser (fun prop => solveRepPureGoal? prop)

private def isArgPredStopHead (n : Name) : Bool :=
  n == ``pureSep || n == ``Std.ExtHashMap.sep || n == ``Std.ExtHashMap.emp ||
    n == ``Eq || n == ``ite || n == ``dite ||
    n == ``LeanQbe.T.bytes || n == ``LeanQbe.T.region ||
    n == ``LeanQbe.T.cell || n == ``LeanQbe.T.cell64 ||
    n == ``LeanQbe.T.array || n == ``LeanQbe.T.array64 ||
    n == ``arrayBy || n == ``FixedBufAt || n == ``arrayBySlack ||
    n == ``SpanAt || n == ``ArenaBufAt || n == ``DynBufPayload ||
    n == ``OptAtPtr || n == ``ExpAtPtr

private partial def reduceRepArgPred (e0 : Lean.Expr) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e ← whnfCore e0
  let fn := e.getAppFn
  if let .proj sName idx sExpr := fn then
    let sW ← reduceRepArgPred sExpr (fuel - 1)
    if sW != sExpr then
      return ← reduceRepArgPred (mkAppN (.proj sName idx sW) e.getAppArgs) (fuel - 1)
    return e
  let some fnName := fn.constName? | return e
  if isArgPredStopHead fnName then return e
  if let some projInfo ← getProjectionFnInfo? fnName then
    let idx := projInfo.numParams
    let args := e.getAppArgs
    if h : idx < args.size then
      let structW ← reduceRepArgPred args[idx] (fuel - 1)
      if structW != args[idx] then
        return ← reduceRepArgPred (mkAppN fn (args.set! idx structW)) (fuel - 1)
      return e
  if let some e' ← withDefault (unfoldDefinition? e) then
    return ← reduceRepArgPred e' (fuel - 1)
  return e

private def mkStripExpTy (memTy pred φ pred' : Lean.Expr) : Lean.Expr :=
  .forallE `m memTy
    (.forallE `_ (mkApp pred (.bvar 0))
      (mkApp2 (mkConst ``And) φ (mkApp pred' (.bvar 1))) .default)
    .default

private partial def buildStripPureSep? (pred0 : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let pred := pred0.consumeMData.headBeta
  if pred.isAppOfArity ``pureSep 1 then
    let φ := pred.appArg!
    let pf ← mkAppM ``strip_pureSep_atom #[φ]
    let .forallE _ _ (.forallE _ _ concl _) _ ← inferType pf | return none
    return some (φ, (concl.getArg! 1).appFn!, pf)
  if pred.getAppFn.isConstOf ``Rep.argPred || pred.getAppFn.isConstOf ``SpanArgPred ||
      pred.getAppFn.isConstOf ``ArenaBufArgPred || pred.getAppFn.isConstOf ``dynBufArgPred then
    let predW ← reduceRepArgPred pred
    if predW.isAppOfArity ``pureSep 1 then
      let φ := predW.appArg!
      let pf0 ← mkAppM ``strip_pureSep_atom #[φ]
      let .forallE _ memTy (.forallE _ _ concl _) _ ← inferType pf0 | return none
      let empPred := (concl.getArg! 1).appFn!
      let expTy := mkStripExpTy memTy pred φ empPred
      if ← withNewMCtxDepth (withDefault (isDefEq (← inferType pf0) expTy)) then
        return some (φ, empPred, ← mkExpectedTypeHint pf0 expTy)
    if predW.getAppFn.isConstOf ``Std.ExtHashMap.sep && predW.getAppNumArgs ≥ 2 then
      if let some (φ, pred', pfW) ← buildStripPureSep? predW then
        let .forallE _ memTy _ _ ← inferType pfW | return none
        let expTy := mkStripExpTy memTy pred φ pred'
        if ← withNewMCtxDepth (withDefault (isDefEq (← inferType pfW) expTy)) then
          return some (φ, pred', ← mkExpectedTypeHint pfW expTy)
  if pred.getAppFn.isConstOf ``Std.ExtHashMap.sep && pred.getAppNumArgs ≥ 2 then
    let P := pred.appFn!.appArg!; let Q := pred.appArg!
    if let some (φ, P', hL) ← buildStripPureSep? P then
      if P'.getAppFn.isConstOf ``Std.ExtHashMap.emp then
        return some (φ, Q, ← mkAppOptM ``strip_pureSep_left_emp #[some P, some Q, some φ, some hL])
      else
        let pf ← mkAppOptM ``strip_pureSep_left #[some P, some P', some Q, some φ, some hL]
        return some (φ, mkApp2 pred.appFn!.appFn! P' Q, pf)
    if let some (φ, Q', hR) ← buildStripPureSep? Q then
      if Q'.getAppFn.isConstOf ``Std.ExtHashMap.emp then
        return some (φ, P, ← mkAppOptM ``strip_pureSep_right_emp #[some P, some Q, some φ, some hR])
      else
        let pf ← mkAppOptM ``strip_pureSep_right #[some P, some Q, some Q', some φ, some hR]
        return some (φ, mkApp2 pred.appFn!.appFn! P Q', pf)
  return none

private def isTrivialProp (φ : Lean.Expr) : Bool :=
  let φ := φ.consumeMData
  if φ.isConstOf ``True then true
  else match φ.eq? with | some (_, l, r) => l == r | none => false

private def normExtractedPurePropAndPf (φ0 pLeft0 : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr) := do
  if let some (_, l, r) := φ0.eq? then
    if l.isAppOf ``GetElem?.getElem? && r.isAppOfArity ``Option.some 2 then
      let l' ← withDefault (whnf l)
      if l'.isAppOfArity ``Option.some 2 then
        let someEqTy ← mkEq l' r
        if ← withNewMCtxDepth (withDefault (isDefEq φ0 someEqTy)) then
          let pSymm ← mkEqSymm (← mkAppM ``Option.some.inj #[← mkExpectedTypeHint pLeft0 someEqTy])
          return (← inferType pSymm, pSymm)
    if r.isAppOf ``GetElem.getElem then
      let r' ← withDefault (whnf r)
      if r' != r then
        let φ' := mkApp2 φ0.appFn!.appFn! l r'
        if ← withNewMCtxDepth (withDefault (isDefEq φ0 φ')) then
          return (φ', ← mkExpectedTypeHint pLeft0 φ')
  return (φ0, pLeft0)

private partial def normConcreteList (α e0 : Lean.Expr) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e ← withDefault (whnf e0)
  if e.isAppOfArity ``List.nil 1 then return mkApp (mkConst ``List.nil e.getAppFn.constLevels!) α
  if e.isAppOfArity ``List.cons 3 then
    return mkApp3 (mkConst ``List.cons e.getAppFn.constLevels!) α (e.getArg! 1)
      (← normConcreteList α (e.getArg! 2) (fuel - 1))
  return e0

private partial def normPostCallSpatialPred (pred0 : Lean.Expr) : MetaM Lean.Expr := do
  let pred := pred0.consumeMData.headBeta
  if pred.getAppFn.isConstOf ``Std.ExtHashMap.sep && pred.getAppNumArgs ≥ 2 then
    let P := pred.appFn!.appArg!; let Q := pred.appArg!
    let P' ← normPostCallSpatialPred P; let Q' ← normPostCallSpatialPred Q
    if P' == P && Q' == Q then return pred0
    return mkApp2 pred.appFn!.appFn! P' Q'
  if pred.isAppOfArity ``FixedBufAt 5 then
    let args := pred.getAppArgs
    let xs' ← normConcreteList args[0]! args[4]!
    if xs' != args[4]! then return mkAppN pred.getAppFn (args.set! 4 xs')
  if pred.isAppOfArity ``Rep.atPtr 4 then
    let args := pred.getAppArgs; let ptr := args[2]!
    if ptr.getAppFn.isConstOf ``Rep.outPtrOf then
      let ptr' ← withDefault (whnf ptr)
      if ptr' != ptr then return mkAppN pred.getAppFn (args.set! 2 ptr')
  return pred0

private def stepCleanRepDecls (parent? : Option LocalContext) (m : MVarId) :
    List LocalDecl → MetaM (Bool × MVarId)
  | [] => return (false, m)
  | d :: ds => do
    if d.isLet || (match parent? with | some p => p.contains d.fvarId | none => false) then
      return ← stepCleanRepDecls parent? m ds
    let ty ← instantiateMVars d.type
    if parent?.isSome && !ty.isAppOfArity ``Exists 2 then
      let tyW ← withDefault (whnf ty)
      if tyW.isAppOfArity ``Exists 2 then
        let hElim ← mkAppOptM ``Exists.elim
          #[some (tyW.getArg! 0), some (tyW.getArg! 1), some (← m.getType),
            some (← mkExpectedTypeHint (.fvar d.fvarId) tyW)]
        if let [sub] ← m.apply hElim then
          let (_, sub1) ← sub.intro `aRet
          let (_, sub3) ← (← sub1.tryClear d.fvarId).intro d.userName
          return (true, sub3)
    if let some (pred, mem) ← FC.spatialView? ty then
      if let some (φ0, pred', pf) ← buildStripPureSep? pred then
        let conjPf := mkApp2 pf mem (.fvar d.fvarId)
        let (φ, pLeft) ← normExtractedPurePropAndPf φ0 (← mkAppM ``And.left #[conjPf])
        let pRight ← mkAppM ``And.right #[conjPf]
        let cur ← if isTrivialProp φ then pure m else do
          let c ← m.assert `hRepArg φ pLeft; pure (← c.intro1P).2
        let cur2 ← (← cur.assert d.userName (mkApp pred' mem) pRight).tryClear d.fvarId
        return (true, (← cur2.intro1P).2)
      let pred' ← normPostCallSpatialPred pred
      if pred' != pred then
        let newTy := mkApp pred' mem
        if ← withNewMCtxDepth (withDefault (isDefEq ty newTy)) then
          let cur ← (← m.assert d.userName newTy
            (← mkExpectedTypeHint (.fvar d.fvarId) newTy)).tryClear d.fvarId
          return (true, (← cur.intro1P).2)
    stepCleanRepDecls parent? m ds

private def cleanRepGoal (parent? : Option LocalContext) :
    MVarId → (fuel : Nat := 10) → MetaM MVarId
  | m, 0 => return m
  | m, fuel + 1 => do
    let (changed, m') ← m.withContext do stepCleanRepDecls parent? m (← getUserDecls)
    if changed then cleanRepGoal parent? m' fuel else return m'

private partial def normTyExpr (t0 : Lean.Expr) : MetaM Lean.Expr := do
  let t ← whnf t0
  if t.isAppOfArity ``Ty.bits 1 then return mkApp (mkConst ``Ty.bits) (← whnf t.appArg!)
  if t.isAppOfArity ``Ty.float 1 then return mkApp (mkConst ``Ty.float) (← whnf t.appArg!)
  return t

private partial def normTyListExpr (e0 : Lean.Expr) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e ← whnf e0
  if e.isAppOfArity ``List.nil 1 then return mkApp (mkConst ``List.nil [.zero]) (mkConst ``Ty)
  if e.isAppOfArity ``List.cons 3 then
    return mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Ty) (← normTyExpr (e.getArg! 1))
      (← normTyListExpr (e.getArg! 2) (fuel - 1))
  return e0

private partial def rebuildNormSpecForall (xs : Array Lean.Expr) (i : Nat)
    (fvXs? fvQ? : Option FVarId) (tupAsNorm postBsNorm conclBase : Lean.Expr)
    (subst : FVarSubst) : MetaM Lean.Expr := do
  if h : i < xs.size then
    let fv := xs[i].fvarId!; let decl ← fv.getDecl
    let ty := if fvXs? == some fv then tupAsNorm else if fvQ? == some fv then postBsNorm
      else subst.apply decl.type
    withLocalDecl decl.userName decl.binderInfo ty fun x' => do
      mkForallFVars #[x'] (← rebuildNormSpecForall xs (i + 1) fvXs? fvQ? tupAsNorm postBsNorm
        conclBase (subst.insert fv x'))
  else return subst.apply conclBase

private def findUniqueSpecDecl? (Γ f : Lean.Expr) (found : Option Lean.Expr) :
    List LocalDecl → MetaM (Option Lean.Expr)
  | [] => return found
  | d :: ds => do
    let ok ← forallTelescopeReducing (← instantiateMVars d.type) fun _ concl => do
      let concl := concl.consumeMData
      unless concl.getAppNumArgs == 7 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Γ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) f))
    if ok then
      if found.isSome then return none
      findUniqueSpecDecl? Γ f (some d.toExpr) ds
    else
      findUniqueSpecDecl? Γ f found ds

private def resolveAndNormRepSpecHyp? (m : MVarId) (spec? : Option Lean.Expr) :
    MetaM (Option Lean.Expr) := m.withContext do
  let some (wpArgs, callExpr) ← FC.C0Stepper.wpHead? m | return none
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 9 do return none
  let Γ := wpArgs[0]!; let f := callExpr.getArg! 3
  let hRaw ← match spec? with
    | some h => pure h
    | none =>
      let some h ← findUniqueSpecDecl? Γ f none (← getUserDecls) | return none
      pure h
  let hTy ← instantiateMVars (← inferType hRaw)
  forallTelescopeReducing hTy fun xs concl => do
    let concl := concl.consumeMData
    unless concl.getAppNumArgs == 7 do return some hRaw
    let args := concl.getAppArgs
    let asNorm ← normTyListExpr args[1]!; let bsNorm ← normTyListExpr args[2]!
    if asNorm == args[1]! && bsNorm == args[2]! then return some hRaw
    let tupAsNorm ← mkAppM ``LeanQbe.T.Tup #[mkConst ``LeanQbe.T.Val, asNorm]
    let postBsNorm ← mkAppM ``LeanQbe.T.Post #[bsNorm]
    let conclBase := mkAppN concl.getAppFn ((args.set! 1 asNorm).set! 2 bsNorm)
    let normTy ← rebuildNormSpecForall xs 0 args[3]!.fvarId? args[5]!.fvarId?
      tupAsNorm postBsNorm conclBase {}
    if ← withNewMCtxDepth (withDefault (isDefEq hTy normTy)) then
      return some (← mkExpectedTypeHint hRaw normTy)
    return some hRaw

private def runFcallRepWithNorm (g : Meta.Grind.Goal) (hNorm : Lean.Expr)
    (using? : Option Lean.Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← FC.C0Stepper.runFcallGoal g (some hNorm) using?
    (pendingDecls? := pendingDecls?) (v2 := true)
  gs.mapM fun cg => do
    let m' ← cleanRepGoal (some parent) cg.mvarId
    if m' == cg.mvarId then return cg else FC.C0Stepper.childGoal g parent m'

private def runFcallRepGoal (g : Meta.Grind.Goal) (spec? using? : Option Lean.Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let some hNorm ← resolveAndNormRepSpecHyp? g.mvarId spec?
    | throwError "fcall_rep: could not resolve unique callee hypothesis for call site"
  runFcallRepWithNorm g hNorm using? pendingDecls?

private def parseFcallRepArgs (stx : Syntax) : Option Term × Option Term :=
  let h? := stx[1].getOptional?.map fun s => (⟨s⟩ : Term)
  let u? := stx[2].getOptional?.map fun s => (⟨s[1]⟩ : Term)
  (h?, u?)

@[grind_tactic grindFcallRep] public def evalGrindFcallRep : GrindTactic := fun stx => do
  let (h, u) := parseFcallRepArgs stx
  let g ← Elab.Tactic.Grind.getMainGoal
  let spec? ← g.mvarId.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.mvarId.withContext do u.mapM (FC.elabUsing ·)
  Elab.Tactic.Grind.replaceMainGoal (← runFcallRepGoal g spec? using?)

@[tactic tacFcallRep] public def evalTacFcallRep : Tactic := fun stx => do
  let (h, u) := parseFcallRepArgs stx
  let g ← getMainGoal
  let decl ← g.getDecl
  let spec? ← g.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.withContext do u.mapM (FC.elabUsing ·)
  let residual ← FC.runIsolated g fun eg => do
    let gs ← runFcallRepGoal { eg with mvarId := g } spec? using?
      (pendingDecls? := some (decl.lctx, decl.localInstances, {}))
    return gs.map (·.mvarId)
  replaceMainGoal residual

private def collectUnboxHyps : List LocalDecl → MetaM (List (Name × Lean.Expr × Lean.Expr))
  | [] => return []
  | d :: ds => do
    let ty ← instantiateMVars d.type
    let mut hd : List (Name × Lean.Expr × Lean.Expr) := []
    if ty.isAppOfArity ``CtxBox 1 then
      let p := ty.appArg!
      hd := [(`hCtx, p, mkApp2 (mkConst ``CtxBox.elim) p d.toExpr)]
    else if ty.isAppOfArity ``FixedBufFits 4 then
      let eFits := Lean.Expr.proj ``FixedBufFits 0 d.toExpr
      let lFit := Lean.Expr.proj ``FixedBufFits 1 d.toExpr
      let bFit := Lean.Expr.proj ``FixedBufFits 2 d.toExpr
      let eTy ← inferType eFits
      hd := [(`hElemFits, eTy, eFits), (`hLenOffFit, ← inferType lFit, lFit),
        (`hBufFit, ← inferType bFit, bFit)]
      if eTy.isAppOfArity ``Rep.Fits 4 then
        let p1 ← mkAppM ``And.left #[eFits]; let p2 ← mkAppM ``And.right #[eFits]
        hd := hd ++ [(`hStrideFit, ← inferType p1, p1), (`hAddrFit, ← inferType p2, p2)]
    else if ty.isAppOfArity ``Rep.Fits 4 then
      let p1 ← mkAppM ``And.left #[d.toExpr]; let p2 ← mkAppM ``And.right #[d.toExpr]
      hd := [(`hStrideFit, ← inferType p1, p1), (`hAddrFit, ← inferType p2, p2)]
    return hd ++ (← collectUnboxHyps ds)

private def assertUnboxHyps : MVarId → List (Name × Lean.Expr × Lean.Expr) → MetaM MVarId
  | m, [] => return m
  | m, (nm, ty, pf) :: rest => do
    let already ← m.withContext do
      (← getUserDecls).anyM fun d => return (← instantiateMVars d.type) == ty
    let m' ← if already then pure m else do pure (← (← m.assert nm ty pf).intro1P).2
    assertUnboxHyps m' rest

private def unboxRepHypsInGoal (m0 : MVarId) : MetaM MVarId := do
  let extras ← m0.withContext do collectUnboxHyps (← getUserDecls)
  assertUnboxHyps m0 extras

private def stepFcallRepGoals : List Meta.Grind.Goal → GrindTacticM (Bool × List Meta.Grind.Goal)
  | [] => return (false, [])
  | g :: gs => do
    if let some hNorm ← resolveAndNormRepSpecHyp? g.mvarId none then
      let cur ← runFcallRepWithNorm g hNorm none
      let (_, rest) ← stepFcallRepGoals gs
      return (true, cur ++ rest)
    else
      let (st, rest) ← stepFcallRepGoals gs
      return (st, g :: rest)

private def runFstepsRepLoop (unrollGroup : Bool) : Nat → GrindTacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if unrollGroup then FC.C0Stepper.evalFsteps .missing
    else FC.C0Stepper.evalFstepsNogrp .missing
    let (steppedCall, nextGs) ← stepFcallRepGoals (← Elab.Tactic.Grind.getGoals)
    Elab.Tactic.Grind.setGoals nextGs
    if steppedCall then runFstepsRepLoop unrollGroup fuel

private def runFstepsRepImpl (unrollGroup : Bool) : GrindTacticM Unit := do
  let g0 ← Elab.Tactic.Grind.getMainGoal
  let parent0 := (← g0.mvarId.getDecl).lctx
  let m1 ← cleanRepGoal none (← unboxRepHypsInGoal g0.mvarId)
  if m1 != g0.mvarId then
    Elab.Tactic.Grind.replaceMainGoal [← FC.C0Stepper.childGoal g0 parent0 m1]
  runFstepsRepLoop unrollGroup 32

private def runTacFstepsRepImpl (unrollGroup : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let residual ← FC.runIsolated g fun eg => do
    Elab.Tactic.Grind.setGoals [{ eg with mvarId := g }]
    runFstepsRepImpl unrollGroup
    return (← Elab.Tactic.Grind.getGoals).map (·.mvarId)
  replaceMainGoal residual

@[grind_tactic grindFstepsRep] public def evalGrindFstepsRep : GrindTactic := fun _ =>
  runFstepsRepImpl (unrollGroup := true)

@[grind_tactic grindFstepsRepNogrp] public def evalGrindFstepsRepNogrp : GrindTactic := fun _ =>
  runFstepsRepImpl (unrollGroup := false)

@[tactic tacFstepsRep] public def evalTacFstepsRep : Tactic := fun _ =>
  runTacFstepsRepImpl (unrollGroup := true)

@[tactic tacFstepsRepNogrp] public def evalTacFstepsRepNogrp : Tactic := fun _ =>
  runTacFstepsRepImpl (unrollGroup := false)

@[grind_tactic grindFwhileRep] public def evalGrindFwhileRep : GrindTactic := fun stx => do
  let g0 ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g0.mvarId.getDecl).lctx
  LeanQbe.T.FC.Ext.evalFwhile stx
  match (← Elab.Tactic.Grind.getGoals) with
  | [gEntry, gBody] =>
    let mBody' ← unboxRepHypsInGoal gBody.mvarId
    let gBody' ← if mBody' == gBody.mvarId then pure gBody
      else FC.C0Stepper.childGoal g0 parent mBody'
    Elab.Tactic.Grind.setGoals [gEntry, gBody']
  | _ => pure ()

@[tactic tacFwhileRep] public def evalTacFwhileRep : Tactic := fun stx => do
  LeanQbe.T.FC.Ext.evalTacFwhile stx
  match (← getGoals) with
  | [gEntry, gBody] => setGoals [gEntry, ← unboxRepHypsInGoal gBody]
  | _ => pure ()

/-! ### Reflective `O(N)` `sep_perm_rep` Implementation -/

private def isSepPermAtomStopHead (n : Name) : Bool :=
  n == ``LeanQbe.T.cell || n == ``LeanQbe.T.cell64 ||
    n == ``LeanQbe.T.bytes || n == ``LeanQbe.T.region ||
    n == ``LeanQbe.T.array || n == ``LeanQbe.T.array64 ||
    n == ``arrayBy || n == ``Rep.atPtr || n == ``Rep.argPred || n == ``Rep.outSlot ||
    n == ``pureSep || n == ``OptArgPred || n == ``ExpArgPred || n == ``Eq ||
    n == ``ite || n == ``dite

private partial def unfoldToSepOrEmp? (e0 : Lean.Expr) (fuel : Nat := 8) :
    MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let e := e0.consumeMData.headBeta
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then return some e
  if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then return some e
  let some nm := e.getAppFn.constName? | return none
  if isSepPermAtomStopHead nm then return none
  let some e' ← withDefault (unfoldDefinition? e) | return none
  unfoldToSepOrEmp? e' (fuel - 1)

private def insertNatMeta (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNatMeta x ys

private def mergeSortedMeta : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertNatMeta x (mergeSortedMeta xs ys)

private def findAtomExact? (e : Lean.Expr) : Nat → List Lean.Expr → Option Nat
  | _, [] => none
  | i, a :: as => if a == e then some i else findAtomExact? e (i + 1) as

private def findAtomDefEq? (e : Lean.Expr) : Nat → List Lean.Expr → MetaM (Option Nat)
  | _, [] => return none
  | i, a :: as => do
    let preOk ←
      if a.isApp && e.isApp then withNewMCtxDepth (isDefEq a.appArg! e.appArg!)
      else pure true
    if preOk then
      if ← withNewMCtxDepth (isDefEq a e) then return some i
    findAtomDefEq? e (i + 1) as

private partial def reifySepPred (e0 : Lean.Expr) (deep matchDefEq : Bool)
    (atoms : List Lean.Expr) : MetaM (Lean.Expr × List Nat × List Lean.Expr) := do
  let mut e := e0.consumeMData.headBeta
  if deep then
    if let some eUnf ← unfoldToSepOrEmp? e then
      e := eUnf
  if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    return (mkConst ``RepSepExpr.emp, [], atoms)
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    let (lE, lS, atoms1) ← reifySepPred e.appFn!.appArg! deep matchDefEq atoms
    let (rE, rS, atoms2) ← reifySepPred e.appArg! deep matchDefEq atoms1
    return (mkApp2 (mkConst ``RepSepExpr.sep) lE rE, mergeSortedMeta lS rS, atoms2)
  if let some idx := findAtomExact? e 0 atoms then
    return (mkApp (mkConst ``RepSepExpr.atom) (mkNatLit idx), [idx], atoms)
  if matchDefEq then
    if let some idx ← findAtomDefEq? e 0 atoms then
      return (mkApp (mkConst ``RepSepExpr.atom) (mkNatLit idx), [idx], atoms)
  let idx := atoms.length
  return (mkApp (mkConst ``RepSepExpr.atom) (mkNatLit idx), [idx], atoms ++ [e])

private partial def flattenSepAtoms (e0 : Lean.Expr) (deep : Bool) : MetaM (List Lean.Expr) := do
  let mut e := e0.consumeMData.headBeta
  if deep then
    if let some eUnf ← unfoldToSepOrEmp? e then e := eUnf
  if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then return []
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    return (← flattenSepAtoms e.appFn!.appArg! deep) ++ (← flattenSepAtoms e.appArg! deep)
  return [e]

private def removeFirstMatch? (t : Lean.Expr) : List Lean.Expr → MetaM (Option (List Lean.Expr))
  | [] => return none
  | s :: ss => do
    if s == t || (← withNewMCtxDepth (isDefEq s t)) then return some ss
    return (← removeFirstMatch? t ss).map (s :: ·)

private def findUniqueUnifiable? (t : Lean.Expr) :
    List Lean.Expr → MetaM (Option (Lean.Expr × List Lean.Expr))
  | [] => return none
  | s :: ss => do
    let ok := (← observing? do unless ← isDefEq s t do failure).isSome
    let restHit? ← findUniqueUnifiable? t ss
    if ok then
      if restHit?.isSome then return none else return some (s, ss)
    else
      return restHit?.map fun (hit, rem) => (hit, s :: rem)

private def mkSepChain (sepFn empE : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => empE
  | [x] => x
  | x :: xs => mkApp2 sepFn x (mkSepChain sepFn empE xs)

private def unifyTgtSepMVars (lhs0 rhs0 : Lean.Expr) (deep : Bool) : MetaM Unit := do
  let rhs ← instantiateMVars rhs0
  unless rhs.hasExprMVar do return
  let src0 ← flattenSepAtoms (← instantiateMVars lhs0) deep
  let tgts ← flattenSepAtoms rhs deep
  let rec markFixed (rem : List Lean.Expr) :
      List Lean.Expr → MetaM (List Lean.Expr × List Lean.Expr × List Lean.Expr)
    | [] => return (rem, [], [])
    | t :: ts => do
      let tC := t.consumeMData
      if tC.isMVar then
        let (r', mv, pv) ← markFixed rem ts
        return (r', tC :: mv, pv)
      else if tC.hasExprMVar then
        let (r', mv, pv) ← markFixed rem ts
        return (r', mv, tC :: pv)
      else
        let rem1 := (← removeFirstMatch? tC rem).getD rem
        markFixed rem1 ts
  let (rem1, mvars, partialTgts) ← markFixed src0 tgts
  let rec solvePartials (rem : List Lean.Expr) : List Lean.Expr → MetaM (List Lean.Expr)
    | [] => return rem
    | t :: ts => do
      let tInst ← instantiateMVars t
      if !tInst.hasExprMVar then
        solvePartials ((← removeFirstMatch? tInst rem).getD rem) ts
      else if let some (hit, rem') ← findUniqueUnifiable? tInst rem then
        let _ ← isDefEq hit tInst
        solvePartials rem' ts
      else
        solvePartials rem ts
  let rem2 ← solvePartials rem1 partialTgts
  if let [rMVar] := mvars then
    let rInst ← instantiateMVars rMVar
    if rInst.consumeMData.isMVar then
      let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
      let empTyped ← mkAppOptM ``Std.ExtHashMap.emp #[some bv64, some (mkConst ``UInt8), none, none]
      let sepFn ← do
        if rhs.getAppFn.isConstOf ``Std.ExtHashMap.sep && rhs.getAppNumArgs ≥ 2 then
          pure rhs.appFn!.appFn!
        else
          pure (← mkAppM ``Std.ExtHashMap.sep #[empTyped, empTyped]).appFn!.appFn!
      let _ ← isDefEq rInst (mkSepChain sepFn empTyped rem2)

private def reifyAndMatchSepOnce? (lhs0 rhs0 : Lean.Expr) (deep : Bool) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  unifyTgtSepMVars lhs0 rhs0 deep
  let lhs ← instantiateMVars lhs0
  let rhs ← instantiateMVars rhs0
  let (r1E, s1, atoms1) ← reifySepPred lhs deep false []
  let (r2E, s2, atoms2) ← reifySepPred rhs deep true atoms1
  unless s1 == s2 do return none
  let ctxE ← mkListLit (← inferType lhs) atoms2
  return some (ctxE, r1E, r2E)

@[noinline] private def checkDefEqHint? (pf goalTy : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let goalTy ← instantiateMVars goalTy
  if ← isDefEq (← inferType pf) goalTy then
    return some (← mkExpectedTypeHint pf goalTy)
  return none

private def buildSepPermProof? (lhs rhs : Lean.Expr)
    (cast? : Option (Lean.Expr × Lean.Expr) := none) : MetaM (Option Lean.Expr) := do
  let goalTy ← match cast? with
    | none => mkEq lhs rhs
    | some (mem, _) => pure (mkApp rhs mem)
  let rflTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mkPf (ctxE r1E r2E : Lean.Expr) : Lean.Expr :=
    match cast? with
    | none => mkApp4 (mkConst ``repSepExpr_eq_of_perm) ctxE r1E r2E rflTrue
    | some (mem, hSrc) =>
      mkAppN (mkConst ``repSepExpr_cast_of_perm) #[ctxE, r1E, r2E, rflTrue, mem, hSrc]
  if let some (ctxE, r1E, r2E) ← reifyAndMatchSepOnce? lhs rhs false then
    if let some pf ← checkDefEqHint? (mkPf ctxE r1E r2E) goalTy then return some pf
  if let some (ctxE, r1E, r2E) ← reifyAndMatchSepOnce? lhs rhs true then
    if let some pf ← checkDefEqHint? (mkPf ctxE r1E r2E) goalTy then return some pf
  return none

private def repSpatialView? (e0 : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e := e0.consumeMData
  unless e.isApp do return none
  let mTy ← whnf (← inferType e.appArg!)
  unless mTy.isAppOfArity ``Std.ExtHashMap 4 do return none
  return some (e.appFn!, e.appArg!)

private def findCtxSepPermProof? (tgtPred mem : Lean.Expr) :
    List LocalDecl → MetaM (Option Lean.Expr)
  | [] => return none
  | d :: ds => do
    let dTy ← instantiateMVars d.type
    if let some (srcPred, srcMem) ← repSpatialView? dTy then
      if srcMem == mem || (← withNewMCtxDepth (isDefEq srcMem mem)) then
        if let some pf ← buildSepPermProof? srcPred tgtPred (some (mem, d.toExpr)) then
          return some pf
    findCtxSepPermProof? tgtPred mem ds

private def evalSepPermGoal (g : MVarId) (hE? : Option Lean.Expr) : MetaM Unit :=
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if let some (_, l, r) := tgt.eq? then
      let some pf ← buildSepPermProof? l r
        | throwError "sep_perm_rep: sides are not separation-conjunction permutations"
      g.assign pf; return
    if tgt.isAppOfArity ``Iff 2 then
      let lApp := tgt.getArg! 0; let rApp := tgt.getArg! 1
      if lApp.isApp && rApp.isApp && (← withNewMCtxDepth (isDefEq lApp.appArg! rApp.appArg!)) then
        if let some eqPf ← buildSepPermProof? lApp.appFn! rApp.appFn! then
          let iffPf ← mkAppM ``iff_of_eq #[← mkCongrFun eqPf lApp.appArg!]
          g.assign (← mkExpectedTypeHint iffPf tgt)
          return
    let some (tgtPred, mem) ← repSpatialView? tgt
      | throwError "sep_perm_rep: goal `{tgt}` is not a spatial predicate or equality"
    if let some hE := hE? then
      let some (srcPred, srcMem) ← repSpatialView? (← instantiateMVars (← inferType hE))
        | throwError "sep_perm_rep: `{hE}` is not a spatial hypothesis"
      unless ← isDefEq srcMem mem do
        throwError "sep_perm_rep: memory state `{srcMem}` does not match `{mem}`"
      let mem ← instantiateMVars mem
      let some pf ← buildSepPermProof? srcPred tgtPred (some (mem, hE))
        | throwError "sep_perm_rep: `{hE}` is not a permutation of target"
      g.assign pf; return
    let some pf ← findCtxSepPermProof? tgtPred mem (← getUserDecls).reverse
      | throwError "sep_perm_rep: no matching spatial permutation hypothesis found in context"
    g.assign pf

@[tactic tacSepPermRep] public def evalTacSepPermRep : Tactic := fun stx => do
  let g ← getMainGoal
  let hE? ← g.withContext do stx[1].getOptional?.mapM fun s => elabTerm s none
  evalSepPermGoal g hE?
  replaceMainGoal []

end

end LeanQbe.T.Rep
