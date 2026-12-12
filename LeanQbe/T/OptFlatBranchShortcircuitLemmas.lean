/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatBranchShortcircuit
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.Module
import LeanQbe.T.TFlatShiftKitLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPLemmas

/-!
# Soundness Proofs for `OptFlatBranchShortcircuit` (`<= std3`)

Proves `TFlat.wfCheck`, `Expr.callsOk`, and `Func.wp` semantic preservation for
`OptFlatBranch.boolShortcircuitFlat` and `Func.boolShortcircuit` directly on `TFlat` via
`TFlatShiftKitLemmas` (`shiftTFlat`, `shiftLabelsTFlat`) and `OpCode.wp` monotonicity/existence.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatBranch

open TFlatShiftKit

/-! ## 1. `unshift` Inversion Lemmas (`hasVar = false → shift (unshift) = id`) -/

private theorem hasVarArg_zero_eq_true {c : Arg K .bool} (h : hasVarArg 0 c = true) :
    c = .var 0 := by
  cases c with
  | imm _ => cases h
  | var i =>
    have hi : (i : Nat) = 0 := by simpa [hasVarArg] using h
    exact congrArg Arg.var hi

private theorem shiftArgAbove_unshiftArg (d : Nat) {t : Ty} :
    (a : Arg K t) → hasVarArg d a = false → shiftArgAbove d 1 (unshiftArg d a) = a
  | .imm _, _ => rfl
  | .var i, h => by
    let n : Nat := i
    change hasVarArg d (.var n : Arg K t) = false at h
    change shiftArgAbove d 1 (unshiftArg d (.var n : Arg K t)) = .var n
    dsimp only [hasVarArg, unshiftArg, shiftArgAbove] at h ⊢
    have hne : n ≠ d := by simpa [beq_iff_eq] using h
    by_cases hgt : n > d
    · simp only [hgt, ↓reduceIte]
      have hge : n - 1 ≥ d := by omega
      simp only [hge, ↓reduceIte]
      have heq : n - 1 + 1 = n := by omega
      exact congrArg Arg.var heq
    · simp only [hgt, ↓reduceIte]
      have hlt : ¬(n ≥ d) := by omega
      simp only [hlt, ↓reduceIte]

private theorem shiftTupAbove_unshiftArgs (d : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → hasVarArgs d args = false →
    shiftTupAbove d 1 (unshiftArgs d args) = args
  | [], (), _ => rfl
  | _ :: _, (a, as), h => by
    simp only [hasVarArgs, Bool.or_eq_false_iff] at h
    dsimp only [unshiftArgs, shiftTupAbove]
    rw [shiftArgAbove_unshiftArg d a h.1, shiftTupAbove_unshiftArgs d as h.2]

mutual
private theorem shiftTFlat_unshiftTFlat (d : Nat) {rs : List Ty} :
    (tf : TFlat rs) → hasVarTFlat d tf = false → shiftTFlat d 1 (unshiftTFlat d tf) = tf
  | .let_ (ts := ts) ⟨code, args⟩ k, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat; dsimp only
    rw [shiftTupAbove_unshiftArgs d args h.1, shiftTFlat_unshiftTFlat (d + ts.length) k h.2]
  | .roAddr sym k, h => by
    dsimp only [hasVarTFlat] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTFlat_unshiftTFlat (d + 1) k h]
  | .fnAddr sym k, h => by
    dsimp only [hasVarTFlat] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTFlat_unshiftTFlat (d + 1) k h]
  | .load t a k, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftArgAbove_unshiftArg d a h.1, shiftTFlat_unshiftTFlat (d + 1) k h.2]
  | .store v a k, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftArgAbove_unshiftArg d v h.1.1, shiftArgAbove_unshiftArg d a h.1.2,
      shiftTFlat_unshiftTFlat d k h.2]
  | .call f bs args k _, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTupAbove_unshiftArgs d args h.1, shiftTFlat_unshiftTFlat (d + bs.length) k h.2]
  | .callTable tbl bs idx args k, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftArgAbove_unshiftArg d idx h.1.1, shiftTupAbove_unshiftArgs d args h.1.2,
      shiftTFlat_unshiftTFlat (d + bs.length) k h.2]
  | .callInd fn bs args k, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftArgAbove_unshiftArg d fn h.1.1, shiftTupAbove_unshiftArgs d args h.1.2,
      shiftTFlat_unshiftTFlat (d + bs.length) k h.2]
  | .jnz c t e, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftArgAbove_unshiftArg d c h.1.1, shiftTFlat_unshiftTFlat d t h.1.2,
      shiftTFlat_unshiftTFlat d e h.2]
  | .jump j args, h => by
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTupAbove_unshiftArgs d args h]
  | .ret vs, h => by
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTupAbove_unshiftArgs d vs h]
  | .exit f args, h => by
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTupAbove_unshiftArgs d args h]
  | .hlt, _ => by dsimp only [unshiftTFlat]; unfold shiftTFlat; rfl
  | .group bs k, h => by
    dsimp only [hasVarTFlat] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTBlocks_unshiftTBlocks d bs h.1, shiftTFlat_unshiftTFlat d k h.2]
  | .stackalloc _ _ ts b k, h => by
    simp only [hasVarTFlat, Bool.or_eq_false_iff] at h
    dsimp only [unshiftTFlat]; unfold shiftTFlat
    rw [shiftTFlat_unshiftTFlat (d + 1) b h.1, shiftTFlat_unshiftTFlat (d + ts.length) k h.2]

private theorem shiftTBlocks_unshiftTBlocks (d : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → hasVarTBlocks d bs = false →
    shiftTBlocks d 1 (unshiftTBlocks d bs) = bs
  | _, .nil, _ => by dsimp only [unshiftTBlocks]; unfold shiftTBlocks; rfl
  | _, .cons (ts := ts) b bs, h => by
    dsimp only [hasVarTBlocks] at h; simp only [Bool.or_eq_false_iff] at h
    dsimp only [unshiftTBlocks]; unfold shiftTBlocks
    rw [shiftTFlat_unshiftTFlat (d + ts.length) b h.1, shiftTBlocks_unshiftTBlocks d bs h.2]
end

/-! ## 2. 1-Line `unshift` Preservation Corollaries via `TFlatShiftKitLemmas` -/

private theorem checkArg_unshiftArg (t0 : Ty) (G : List Ty) {t : Ty} (a : Arg K t)
    (h : hasVarArg 0 a = false) :
    checkArg G t (unshiftArg 0 a) = checkArg (t0 :: G) t a := by
  have hsh := checkArg_shiftArgAbove [] [t0] G t (unshiftArg 0 a)
  simpa [shiftArgAbove_unshiftArg 0 a h] using hsh.symm

private theorem checkArgs_unshiftArgs (t0 : Ty) (G : List Ty) {ts : List Ty}
    (args : Tup (Arg K) ts) (h : hasVarArgs 0 args = false) :
    checkArgs G (unshiftArgs 0 args) = checkArgs (t0 :: G) args := by
  have hsh := checkArgs_shiftTupAbove [] [t0] G (unshiftArgs 0 args)
  simpa [shiftTupAbove_unshiftArgs 0 args h] using hsh.symm

private theorem denoteArg_unshiftArg {V : Ty → Type} {t0 : Ty} (v0 : V t0)
    (vs : List ((u : Ty) × V u)) {t : Ty} (a : Arg K t) (h : hasVarArg 0 a = false) :
    denoteArg vs (unshiftArg 0 a) = denoteArg (⟨t0, v0⟩ :: vs) a := by
  have hsh := denoteArg_shiftArgAbove [] [⟨t0, v0⟩] vs (unshiftArg 0 a)
  simpa [shiftArgAbove_unshiftArg 0 a h] using hsh.symm

private theorem denoteArgs_unshiftArgs {V : Ty → Type} {t0 : Ty} (v0 : V t0)
    (vs : List ((u : Ty) × V u)) {ts : List Ty} (args : Tup (Arg K) ts)
    (h : hasVarArgs 0 args = false) :
    denoteArgs vs (unshiftArgs 0 args) = denoteArgs (⟨t0, v0⟩ :: vs) args := by
  have hsh := denoteArgs_shiftTupAbove [] [⟨t0, v0⟩] vs (unshiftArgs 0 args)
  simpa [shiftTupAbove_unshiftArgs 0 args h] using hsh.symm

private theorem wfCheck_unshiftTFlat (t0 : Ty) (G : List Ty) (D : List (List Ty))
    {rs : List Ty} (tf : TFlat rs) (h : hasVarTFlat 0 tf = false) :
    (unshiftTFlat 0 tf).wfCheck G D = tf.wfCheck (t0 :: G) D := by
  have hsh := wfCheck_shiftTFlat [] [t0] G D (unshiftTFlat 0 tf)
  simpa [shiftTFlat_unshiftTFlat 0 tf h] using hsh.symm

private theorem wfCheck_unshiftTBlocks (t0 : Ty) (G : List Ty) (D : List (List Ty))
    {rs : List Ty} {sig : List (List Ty)} (bs : TBlocks rs sig) (h : hasVarTBlocks 0 bs = false) :
    (unshiftTBlocks 0 bs).wfCheck G D = bs.wfCheck (t0 :: G) D := by
  have hsh := wfCheck_shiftTBlocks [] [t0] G D (unshiftTBlocks 0 bs)
  simpa [shiftTBlocks_unshiftTBlocks 0 bs h] using hsh.symm

private theorem denote_unshiftTFlat (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {t0 : Ty} (v0 : V t0) (vs : List ((u : Ty) × V u)) (ls : List ((ts : List Ty) × L ts))
    (tf : TFlat rs) (h : hasVarTFlat 0 tf = false) :
    denote V L (unshiftTFlat 0 tf) vs ls = denote V L tf (⟨t0, v0⟩ :: vs) ls := by
  have hsh := denote_shiftTFlat V L (unshiftTFlat 0 tf) [] [⟨t0, v0⟩] vs ls
  simpa [shiftTFlat_unshiftTFlat 0 tf h] using hsh.symm

private theorem denoteB_unshiftTBlocks (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {sig : List (List Ty)} {t0 : Ty} (v0 : V t0) (vs : List ((u : Ty) × V u))
    (ls : List ((ts : List Ty) × L ts)) (bs : TBlocks rs sig) (h : hasVarTBlocks 0 bs = false) :
    denoteB V L (unshiftTBlocks 0 bs) vs ls = denoteB V L bs (⟨t0, v0⟩ :: vs) ls := by
  have hsh := denoteB_shiftTBlocks V L (unshiftTBlocks 0 bs) [] [⟨t0, v0⟩] vs ls
  simpa [shiftTBlocks_unshiftTBlocks 0 bs h] using hsh.symm

private theorem callsOk_unshiftTFlat {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (d : Nat) : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (unshiftTFlat d tf)
  | .let_ (ts := ts) _ k, h => callsOk_unshiftTFlat (d + ts.length) k h
  | .roAddr _ k, h => callsOk_unshiftTFlat (d + 1) k h
  | .fnAddr _ k, h => callsOk_unshiftTFlat (d + 1) k h
  | .load _ _ k, h => callsOk_unshiftTFlat (d + 1) k h
  | .store _ _ k, h => callsOk_unshiftTFlat d k h
  | .call _ bs _ k _, h => ⟨h.1, callsOk_unshiftTFlat (d + bs.length) k h.2⟩
  | .callTable _ bs _ _ k, h => ⟨h.1, callsOk_unshiftTFlat (d + bs.length) k h.2⟩
  | .callInd _ bs _ k, h => callsOk_unshiftTFlat (d + bs.length) k h
  | .jnz _ t e, h => ⟨callsOk_unshiftTFlat d t h.1, callsOk_unshiftTFlat d e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bs k, h => ⟨callsOkB_unshiftTBlocks d bs h.1, callsOk_unshiftTFlat d k h.2⟩
  | .stackalloc _ _ ts b k, h =>
    ⟨callsOk_unshiftTFlat (d + 1) b h.1, callsOk_unshiftTFlat (d + ts.length) k h.2⟩
where
  callsOkB_unshiftTBlocks (d : Nat) : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
      PassFlatKit.callsOkBs allowed exits bs →
      PassFlatKit.callsOkBs allowed exits (unshiftTBlocks d bs)
    | _, .nil, _ => trivial
    | _, .cons (ts := ts) b bs, h =>
      ⟨callsOk_unshiftTFlat (d + ts.length) b h.1, callsOkB_unshiftTBlocks d bs h.2⟩

/-! ## 3. Adjacent-Binder `swapVar` Preservation Lemmas -/

private theorem listGet?_swap_mid {α : Type} :
    (pre : List α) → (x y : α) → (post : List α) → (i : Nat) →
    listGet? (pre ++ y :: x :: post)
      (if i == pre.length then pre.length + 1
       else if i == pre.length + 1 then pre.length else i) =
      listGet? (pre ++ x :: y :: post) i
  | [], _, _, _, 0 => rfl
  | [], _, _, _, 1 => rfl
  | [], _, _, _, _ + 2 => rfl
  | _ :: _, _, _, _, 0 => rfl
  | _ :: pre, x, y, post, i + 1 => by
    have ih := listGet?_swap_mid pre x y post i
    have h1 : (i + 1 == pre.length + 1) = (i == pre.length) := by simp
    have h2 : (i + 1 == pre.length + 1 + 1) = (i == pre.length + 1) := by simp
    rw [List.length_cons, h1, h2]
    by_cases he1 : i == pre.length
    · simp only [he1, ↓reduceIte] at ih ⊢; exact ih
    · simp only [he1, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      by_cases he2 : i == pre.length + 1
      · simp only [he2, ↓reduceIte] at ih ⊢; exact ih
      · simp only [he2, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih

private theorem checkArg_swapVarArg (GPre : List Ty) (t₁ t₂ : Ty) (GPost : List Ty) {t : Ty} :
    (a : Arg K t) →
    checkArg (GPre ++ t₂ :: t₁ :: GPost) t (swapVarArg GPre.length a) =
      checkArg (GPre ++ t₁ :: t₂ :: GPost) t a
  | .imm _ => rfl
  | .var i => by
    dsimp only [swapVarArg, checkArg]
    rw [listGet?_swap_mid GPre t₁ t₂ GPost i]

private theorem checkArgs_swapVarArgs (GPre : List Ty) (t₁ t₂ : Ty) (GPost : List Ty) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    checkArgs (GPre ++ t₂ :: t₁ :: GPost) (swapVarArgs GPre.length args) =
      checkArgs (GPre ++ t₁ :: t₂ :: GPost) args
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [swapVarArgs, checkArgs]
    rw [checkArg_swapVarArg GPre t₁ t₂ GPost a, checkArgs_swapVarArgs GPre t₁ t₂ GPost as]

private theorem denoteArg_swapVarArg {V : Ty → Type}
    (vsPre : List ((u : Ty) × V u)) {t₁ t₂ : Ty} (v₁ : V t₁) (v₂ : V t₂)
    (vsPost : List ((u : Ty) × V u)) {t : Ty} :
    (a : Arg K t) →
    denoteArg (vsPre ++ ⟨t₂, v₂⟩ :: ⟨t₁, v₁⟩ :: vsPost) (swapVarArg vsPre.length a) =
      denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) a
  | .imm _ => rfl
  | .var i => by
    dsimp only [swapVarArg, denoteArg, lookupV]
    rw [listGet?_swap_mid vsPre ⟨t₁, v₁⟩ ⟨t₂, v₂⟩ vsPost i]

private theorem denoteArgs_swapVarArgs {V : Ty → Type}
    (vsPre : List ((u : Ty) × V u)) {t₁ t₂ : Ty} (v₁ : V t₁) (v₂ : V t₂)
    (vsPost : List ((u : Ty) × V u)) :
    {ts : List Ty} → (args : Tup (Arg K) ts) →
    denoteArgs (vsPre ++ ⟨t₂, v₂⟩ :: ⟨t₁, v₁⟩ :: vsPost) (swapVarArgs vsPre.length args) =
      denoteArgs (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) args
  | [], () => rfl
  | _ :: _, (a, as) => by
    dsimp only [swapVarArgs, denoteArgs]
    rw [denoteArg_swapVarArg vsPre v₁ v₂ vsPost a, denoteArgs_swapVarArgs vsPre v₁ v₂ vsPost as]

mutual
private theorem wfCheck_swapVarTFlat {rs : List Ty} (GPre : List Ty) (t₁ t₂ : Ty)
    (GPost : List Ty) (D : List (List Ty)) :
    (tf : TFlat rs) →
    (swapVarTFlat GPre.length tf).wfCheck (GPre ++ t₂ :: t₁ :: GPost) D =
      tf.wfCheck (GPre ++ t₁ :: t₂ :: GPost) D
  | .let_ (ts := ts) ⟨code, args⟩ k => by
    dsimp only [swapVarTFlat]; rw [wfCheck_let_eq, wfCheck_let_eq, checkArgs_swapVarArgs]
    have ih := wfCheck_swapVarTFlat (pushTypes ts GPre) t₁ t₂ GPost D k
    rw [pushTypes_length, ← pushTypes_append, ← pushTypes_append] at ih
    rw [ih]
  | .roAddr _ k => by
    dsimp only [swapVarTFlat, TFlat.wfCheck]
    have ih := wfCheck_swapVarTFlat (i64 :: GPre) t₁ t₂ GPost D k
    rw [List.length_cons] at ih; exact ih
  | .fnAddr _ k => by
    dsimp only [swapVarTFlat, TFlat.wfCheck]
    have ih := wfCheck_swapVarTFlat (i64 :: GPre) t₁ t₂ GPost D k
    rw [List.length_cons] at ih; exact ih
  | .load t a k => by
    dsimp only [swapVarTFlat]; rw [wfCheck_load_eq, wfCheck_load_eq, checkArg_swapVarArg]
    have ih := wfCheck_swapVarTFlat (t :: GPre) t₁ t₂ GPost D k
    rw [List.length_cons] at ih; exact congrArg _ ih
  | .store v a k => by
    dsimp only [swapVarTFlat]; rw [wfCheck_store_eq, wfCheck_store_eq,
      checkArg_swapVarArg, checkArg_swapVarArg, wfCheck_swapVarTFlat GPre t₁ t₂ GPost D k]
  | .call f bs args k _ => by
    dsimp only [swapVarTFlat]; rw [wfCheck_call_eq, wfCheck_call_eq, checkArgs_swapVarArgs]
    have ih := wfCheck_swapVarTFlat (pushTypes bs GPre) t₁ t₂ GPost D k
    rw [pushTypes_length, ← pushTypes_append, ← pushTypes_append] at ih
    rw [ih]
  | .callTable tbl bs idx args k => by
    dsimp only [swapVarTFlat]
    rw [wfCheck_callTable_eq, wfCheck_callTable_eq, checkArg_swapVarArg, checkArgs_swapVarArgs]
    have ih := wfCheck_swapVarTFlat (pushTypes bs GPre) t₁ t₂ GPost D k
    rw [pushTypes_length, ← pushTypes_append, ← pushTypes_append] at ih
    rw [ih]
  | .callInd fn bs args k => by
    dsimp only [swapVarTFlat]
    rw [wfCheck_callInd_eq, wfCheck_callInd_eq, checkArg_swapVarArg, checkArgs_swapVarArgs]
    have ih := wfCheck_swapVarTFlat (pushTypes bs GPre) t₁ t₂ GPost D k
    rw [pushTypes_length, ← pushTypes_append, ← pushTypes_append] at ih
    rw [ih]
  | .jnz c t e => by
    dsimp only [swapVarTFlat]; rw [wfCheck_jnz_eq, wfCheck_jnz_eq, checkArg_swapVarArg,
      wfCheck_swapVarTFlat GPre t₁ t₂ GPost D t, wfCheck_swapVarTFlat GPre t₁ t₂ GPost D e]
  | .jump j args => by
    dsimp only [swapVarTFlat]; rw [wfCheck_jump_eq, wfCheck_jump_eq, checkArgs_swapVarArgs]
  | .ret vs => by
    dsimp only [swapVarTFlat]; rw [wfCheck_ret_eq, wfCheck_ret_eq, checkArgs_swapVarArgs]
  | .exit f args => by
    dsimp only [swapVarTFlat]; rw [wfCheck_exit_eq, wfCheck_exit_eq, checkArgs_swapVarArgs]
  | .hlt => rfl
  | .group (sig := sig) bs k => by
    dsimp only [swapVarTFlat]; rw [wfCheck_group_eq, wfCheck_group_eq,
      wfCheck_swapVarTBlocks GPre t₁ t₂ GPost (pushTypes sig D) bs,
      wfCheck_swapVarTFlat GPre t₁ t₂ GPost (pushTypes sig D) k]
  | .stackalloc _ _ ts b k => by
    dsimp only [swapVarTFlat]; rw [wfCheck_stackalloc_eq, wfCheck_stackalloc_eq]
    have ihb := wfCheck_swapVarTFlat (i64 :: GPre) t₁ t₂ GPost [ts] b
    simp only [List.length_cons, List.cons_append] at ihb
    have ihk := wfCheck_swapVarTFlat (pushTypes ts GPre) t₁ t₂ GPost D k
    rw [pushTypes_length, ← pushTypes_append, ← pushTypes_append] at ihk
    rw [ihb, ihk]

private theorem wfCheck_swapVarTBlocks {rs : List Ty} (GPre : List Ty) (t₁ t₂ : Ty)
    (GPost : List Ty) (D : List (List Ty)) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (swapVarTBlocks GPre.length bs).wfCheck (GPre ++ t₂ :: t₁ :: GPost) D =
      bs.wfCheck (GPre ++ t₁ :: t₂ :: GPost) D
  | _, .nil => rfl
  | _, .cons (ts := ts) b bs => by
    dsimp only [swapVarTBlocks]; rw [wfCheckB_cons_eq, wfCheckB_cons_eq]
    have ih := wfCheck_swapVarTFlat (pushTypes ts GPre) t₁ t₂ GPost D b
    rw [pushTypes_length, ← pushTypes_append, ← pushTypes_append] at ih
    rw [ih, wfCheck_swapVarTBlocks GPre t₁ t₂ GPost D bs]
end

mutual
private theorem denote_swapVarTFlat (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {t₁ t₂ : Ty} (v₁ : V t₁) (v₂ : V t₂) :
    (tf : TFlat rs) → (vsPre vsPost : List ((u : Ty) × V u)) →
    (ls : List ((ts : List Ty) × L ts)) →
    denote V L (swapVarTFlat vsPre.length tf) (vsPre ++ ⟨t₂, v₂⟩ :: ⟨t₁, v₁⟩ :: vsPost) ls =
      denote V L tf (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) ls
  | .let_ (ts := ts) ⟨code, args⟩ k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_let_eq, denote_let_eq, denoteArgs_swapVarArgs]
    cases denoteArgs (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) args with
    | none => rfl
    | some args' =>
      dsimp only; congr 1; funext res
      have ih := denote_swapVarTFlat V L v₁ v₂ k (pushTup res vsPre) vsPost ls
      rw [pushTup_length, ← pushTup_append, ← pushTup_append] at ih
      exact ih
  | .roAddr sym k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat, denote]
    congr 1; funext v
    have ih := denote_swapVarTFlat V L v₁ v₂ k (⟨i64, v⟩ :: vsPre) vsPost ls
    rw [List.length_cons] at ih; exact ih
  | .fnAddr sym k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat, denote]
    congr 1; funext v
    have ih := denote_swapVarTFlat V L v₁ v₂ k (⟨i64, v⟩ :: vsPre) vsPost ls
    rw [List.length_cons] at ih; exact ih
  | .load t a k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_load_eq, denote_load_eq, denoteArg_swapVarArg]
    cases denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) a with
    | none => rfl
    | some a' =>
      dsimp only; congr 1; funext v
      have ih := denote_swapVarTFlat V L v₁ v₂ k (⟨t, v⟩ :: vsPre) vsPost ls
      rw [List.length_cons] at ih; exact ih
  | .store v a k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_store_eq, denote_store_eq,
      denoteArg_swapVarArg, denoteArg_swapVarArg]
    cases denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) v with
    | none => rfl
    | some v' =>
      cases denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) a with
      | none => rfl
      | some a' =>
        dsimp only; congr 1; exact denote_swapVarTFlat V L v₁ v₂ k vsPre vsPost ls
  | .call f bs args k _, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_call_eq, denote_call_eq, denoteArgs_swapVarArgs]
    cases denoteArgs (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) args with
    | none => rfl
    | some args' =>
      dsimp only; congr 1; funext res
      have ih := denote_swapVarTFlat V L v₁ v₂ k (pushTup res vsPre) vsPost ls
      rw [pushTup_length, ← pushTup_append, ← pushTup_append] at ih
      exact ih
  | .callTable tbl bs idx args k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]
    rw [denote_callTable_eq, denote_callTable_eq, denoteArg_swapVarArg, denoteArgs_swapVarArgs]
    cases denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) idx with
    | none => rfl
    | some idx' =>
      cases denoteArgs (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) args with
      | none => rfl
      | some args' =>
        dsimp only; congr 1; funext res
        have ih := denote_swapVarTFlat V L v₁ v₂ k (pushTup res vsPre) vsPost ls
        rw [pushTup_length, ← pushTup_append, ← pushTup_append] at ih
        exact ih
  | .callInd fn bs args k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]
    rw [denote_callInd_eq, denote_callInd_eq, denoteArg_swapVarArg, denoteArgs_swapVarArgs]
    cases denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) fn with
    | none => rfl
    | some fn' =>
      cases denoteArgs (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) args with
      | none => rfl
      | some args' =>
        dsimp only; congr 1; funext res
        have ih := denote_swapVarTFlat V L v₁ v₂ k (pushTup res vsPre) vsPost ls
        rw [pushTup_length, ← pushTup_append, ← pushTup_append] at ih
        exact ih
  | .jnz c t e, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_jnz_eq, denote_jnz_eq, denoteArg_swapVarArg]
    cases denoteArg (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) c with
    | none => rfl
    | some c' =>
      dsimp only
      rw [denote_swapVarTFlat V L v₁ v₂ t vsPre vsPost ls,
        denote_swapVarTFlat V L v₁ v₂ e vsPre vsPost ls]
  | .jump j args, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_jump_eq, denote_jump_eq, denoteArgs_swapVarArgs]
  | .ret vs, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_ret_eq, denote_ret_eq, denoteArgs_swapVarArgs]
  | .exit f args, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_exit_eq, denote_exit_eq, denoteArgs_swapVarArgs]
  | .hlt, _, _, _ => rfl
  | .group bs k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_group_eq, denote_group_eq]
    congr 1
    · funext Js; exact denoteB_swapVarTBlocks V L v₁ v₂ bs vsPre vsPost (pushTup Js ls)
    · funext Js; exact denote_swapVarTFlat V L v₁ v₂ k vsPre vsPost (pushTup Js ls)
  | .stackalloc _ _ ts b k, vsPre, vsPost, ls => by
    dsimp only [swapVarTFlat]; rw [denote_stackalloc_eq, denote_stackalloc_eq]
    congr 1
    · funext p d
      have ihb := denote_swapVarTFlat V L v₁ v₂ b (⟨i64, p⟩ :: vsPre) vsPost [⟨ts, d⟩]
      rw [List.length_cons] at ihb; exact ihb
    · funext xs
      have ihk := denote_swapVarTFlat V L v₁ v₂ k (pushTup xs vsPre) vsPost ls
      rw [pushTup_length, ← pushTup_append, ← pushTup_append] at ihk; exact ihk

private theorem denoteB_swapVarTBlocks (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    {t₁ t₂ : Ty} (v₁ : V t₁) (v₂ : V t₂) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (vsPre vsPost : List ((u : Ty) × V u)) → (ls : List ((ts : List Ty) × L ts)) →
    denoteB V L (swapVarTBlocks vsPre.length bs) (vsPre ++ ⟨t₂, v₂⟩ :: ⟨t₁, v₁⟩ :: vsPost) ls =
      denoteB V L bs (vsPre ++ ⟨t₁, v₁⟩ :: ⟨t₂, v₂⟩ :: vsPost) ls
  | _, .nil, _, _, _ => rfl
  | _, .cons (ts := ts) b bs, vsPre, vsPost, ls => by
    dsimp only [swapVarTBlocks]; rw [denoteB_cons_eq, denoteB_cons_eq]
    congr 1
    · funext xs
      have ih := denote_swapVarTFlat V L v₁ v₂ b (pushTup xs vsPre) vsPost ls
      rw [pushTup_length, ← pushTup_append, ← pushTup_append] at ih
      exact ih
    · exact denoteB_swapVarTBlocks V L v₁ v₂ bs vsPre vsPost ls
end

private theorem callsOk_swapVarTFlat {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (d : Nat) : (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (swapVarTFlat d tf)
  | .let_ (ts := ts) _ k, h => callsOk_swapVarTFlat (d + ts.length) k h
  | .roAddr _ k, h => callsOk_swapVarTFlat (d + 1) k h
  | .fnAddr _ k, h => callsOk_swapVarTFlat (d + 1) k h
  | .load _ _ k, h => callsOk_swapVarTFlat (d + 1) k h
  | .store _ _ k, h => callsOk_swapVarTFlat d k h
  | .call _ bs _ k _, h => ⟨h.1, callsOk_swapVarTFlat (d + bs.length) k h.2⟩
  | .callTable _ bs _ _ k, h => ⟨h.1, callsOk_swapVarTFlat (d + bs.length) k h.2⟩
  | .callInd _ bs _ k, h => callsOk_swapVarTFlat (d + bs.length) k h
  | .jnz _ t e, h => ⟨callsOk_swapVarTFlat d t h.1, callsOk_swapVarTFlat d e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bs k, h => ⟨callsOkB_swapVarTBlocks d bs h.1, callsOk_swapVarTFlat d k h.2⟩
  | .stackalloc _ _ ts b k, h =>
    ⟨callsOk_swapVarTFlat (d + 1) b h.1, callsOk_swapVarTFlat (d + ts.length) k h.2⟩
where
  callsOkB_swapVarTBlocks (d : Nat) : {sig : List (List Ty)} → (bs : TBlocks rs sig) →
      PassFlatKit.callsOkBs allowed exits bs →
      PassFlatKit.callsOkBs allowed exits (swapVarTBlocks d bs)
    | _, .nil, _ => trivial
    | _, .cons (ts := ts) b bs, h =>
      ⟨callsOk_swapVarTFlat (d + ts.length) b h.1, callsOkB_swapVarTBlocks d bs h.2⟩

/-! ## 4. `isDetTotalOp` & `asBoolOrAnd?` Lemmas -/

private theorem isDetTotalOp_wp_iff {sig ts : List Ty} (c : OpCode sig ts)
    (hdet : isDetTotalOp c = true) (args : Tup Val sig) :
    ∃ r : Tup Val ts, ∀ P : Tup Val ts → Prop, c.wp args P ↔ P r := by
  cases c with
  | copy t => exact ⟨(args.1, ()), fun _ => Iff.rfl⟩
  | add t =>
    exact ⟨(lift2 (· + ·) (· ^^ ·) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_add]⟩
  | sub t =>
    exact ⟨(lift2 (· - ·) (· ^^ ·) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_sub]⟩
  | mul t =>
    exact ⟨(lift2 (· * ·) (· && ·) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_mul]⟩
  | neg t =>
    exact ⟨(lift1 (- ·) id t args.1, ()),
      fun _ => by simp only [OpCode.wp_neg]⟩
  | and t => exact ⟨(lift2 (· &&& ·) (· && ·) t args.1 args.2.1, ()), fun _ => Iff.rfl⟩
  | or t => exact ⟨(lift2 (· ||| ·) (· || ·) t args.1 args.2.1, ()), fun _ => Iff.rfl⟩
  | xor t => exact ⟨(lift2 (· ^^^ ·) (· ^^ ·) t args.1 args.2.1, ()), fun _ => Iff.rfl⟩
  | not t => exact ⟨(lift1 (~~~ ·) (! ·) t args.1, ()), fun _ => Iff.rfl⟩
  | shl t =>
    exact ⟨(lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_shl]⟩
  | lshr t =>
    exact ⟨(lift2 (fun {n} x y => x >>> (y.toNat % n)) (fun x _ => x) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_lshr]⟩
  | ashr t =>
    exact ⟨(lift2 (fun {n} x y => x.sshiftRight (y.toNat % n))
        (fun x _ => x) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_ashr]⟩
  | rotl t =>
    exact ⟨(lift2 (fun {n} x y => x.rotateLeft (y.toNat % n)) (fun x _ => x) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_rotl]⟩
  | rotr t =>
    exact ⟨(lift2 (fun {n} x y => x.rotateRight (y.toNat % n))
        (fun x _ => x) t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_rotr]⟩
  | cmp o t m h =>
    subst h
    exact ⟨(liftCmp o.evalBits o.evalBool t args.1 args.2.1, ()),
      fun _ => by simp only [OpCode.wp_cmp]; exact Iff.rfl⟩
  | select t => exact ⟨(if args.1 then args.2.1 else args.2.2.1, ()), fun _ => Iff.rfl⟩
  | ofBool n => exact ⟨(BitVec.ofNat n args.1.toNat, ()), fun _ => Iff.rfl⟩
  | zext m n =>
    exact ⟨(args.1.setWidth n, ()), fun _ => by simp only [OpCode.wp_zext]⟩
  | sext m n =>
    exact ⟨(args.1.signExtend n, ()), fun _ => by simp only [OpCode.wp_sext]⟩
  | trunc m n =>
    exact ⟨(args.1.setWidth n, ()), fun _ => by simp only [OpCode.wp_trunc]⟩
  | _ => cases hdet

private theorem asBoolOrAnd?_spec : {t : Ty} → (op : Op K [t]) →
    {isOr : Bool} → {a b : Arg K .bool} →
    asBoolOrAnd? op = some (isOr, a, b) →
    t = .bool ∧
      (∀ G, checkArgs G op.args = true → checkArg G .bool a = true ∧ checkArg G .bool b = true) ∧
      (∀ {Γ_env : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
         (vs : List ((u : Ty) × Val u)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64)
         (T F : TFlat rs),
         hasVarTFlat 0 T = false → hasVarTFlat 0 F = false →
         wp Γ_env Q X (denote Val Cont (.let_ op (.jnz (.var 0) T F)) vs ls) m →
         ∃ va vb : Arg Val .bool, denoteArg vs a = some va ∧ denoteArg vs b = some vb ∧
           ((if isOr then (va.val || vb.val) else (va.val && vb.val)) = true →
              wp Γ_env Q X (denote Val Cont (unshiftTFlat 0 T) vs ls) m) ∧
           ((if isOr then (va.val || vb.val) else (va.val && vb.val)) = false →
              wp Γ_env Q X (denote Val Cont (unshiftTFlat 0 F) vs ls) m))
  | .bool, ⟨.or .bool, (a', b', ())⟩, _, _, _, h => by
    dsimp only [asBoolOrAnd?] at h
    injection h with h; injection h with h1 h2; injection h2 with h2 h3
    subst h1; subst h2; subst h3
    refine ⟨rfl, fun G hg => ?_, fun vs ls m T F hT0 hF0 hwp => ?_⟩
    · simp only [checkArgs, Bool.and_eq_true] at hg; exact ⟨hg.1, hg.2.1⟩
    · rw [denote_let_eq] at hwp; dsimp only [denoteArgs] at hwp
      cases ha : denoteArg vs a' with
      | none => rw [ha] at hwp; exact False.elim hwp
      | some va =>
        cases hb : denoteArg vs b' with
        | none => rw [ha, hb] at hwp; exact False.elim hwp
        | some vb =>
          rw [ha, hb] at hwp
          dsimp only [wp, Op.wp, vals, OpCode.wp, lift2, pushTup] at hwp
          rw [denote_jnz_eq] at hwp
          dsimp only [denoteArg, lookupV, listGet?, castTy, wp] at hwp
          rw [← denote_unshiftTFlat Val Cont (t0 := .bool) (va.val || vb.val) vs ls T hT0,
              ← denote_unshiftTFlat Val Cont (t0 := .bool) (va.val || vb.val) vs ls F hF0] at hwp
          exact ⟨va, vb, rfl, rfl, hwp⟩
  | .bool, ⟨.and .bool, (a', b', ())⟩, _, _, _, h => by
    dsimp only [asBoolOrAnd?] at h
    injection h with h; injection h with h1 h2; injection h2 with h2 h3
    subst h1; subst h2; subst h3
    refine ⟨rfl, fun G hg => ?_, fun vs ls m T F hT0 hF0 hwp => ?_⟩
    · simp only [checkArgs, Bool.and_eq_true] at hg; exact ⟨hg.1, hg.2.1⟩
    · rw [denote_let_eq] at hwp; dsimp only [denoteArgs] at hwp
      cases ha : denoteArg vs a' with
      | none => rw [ha] at hwp; exact False.elim hwp
      | some va =>
        cases hb : denoteArg vs b' with
        | none => rw [ha, hb] at hwp; exact False.elim hwp
        | some vb =>
          rw [ha, hb] at hwp
          dsimp only [wp, Op.wp, vals, OpCode.wp, lift2, pushTup] at hwp
          rw [denote_jnz_eq] at hwp
          dsimp only [denoteArg, lookupV, listGet?, castTy, wp] at hwp
          rw [← denote_unshiftTFlat Val Cont (t0 := .bool) (va.val && vb.val) vs ls T hT0,
              ← denote_unshiftTFlat Val Cont (t0 := .bool) (va.val && vb.val) vs ls F hF0] at hwp
          exact ⟨va, vb, rfl, rfl, hwp⟩
  | .bool, ⟨.cmp _ u _ _, _⟩, _, _, _, h
  | .bool, ⟨.fcmp _ u _ _, _⟩, _, _, _, h
  | .bool, ⟨.blend _ u _, _⟩, _, _, _, h
  | .bool, ⟨.bitcast u _ _, _⟩, _, _, _, h
  | .bool, ⟨.splat u _, _⟩, _, _, _, h | .bool, ⟨.insertLane _ u _, _⟩, _, _, _, h
  | .bool, ⟨.extractLane u _ _, _⟩, _, _, _, h | .bool, ⟨.permd u _, _⟩, _, _, _, h => by
    cases u <;> cases h
  | .bool, ⟨.copy _, _⟩, _, _, _, h | .bool, ⟨.add _, _⟩, _, _, _, h
  | .bool, ⟨.sub _, _⟩, _, _, _, h | .bool, ⟨.mul _, _⟩, _, _, _, h
  | .bool, ⟨.neg _, _⟩, _, _, _, h | .bool, ⟨.xor _, _⟩, _, _, _, h
  | .bool, ⟨.not _, _⟩, _, _, _, h | .bool, ⟨.ternlog _ _, _⟩, _, _, _, h
  | .bool, ⟨.shl _, _⟩, _, _, _, h | .bool, ⟨.lshr _, _⟩, _, _, _, h
  | .bool, ⟨.ashr _, _⟩, _, _, _, h | .bool, ⟨.rotl _, _⟩, _, _, _, h
  | .bool, ⟨.rotr _, _⟩, _, _, _, h | .bool, ⟨.bswap _, _⟩, _, _, _, h
  | .bool, ⟨.select _, _⟩, _, _, _, h
  | .bool, ⟨.shufd _ _, _⟩, _, _, _, h | .bool, ⟨.shufb _, _⟩, _, _, _, h
  | .bool, ⟨.alignr _ _, _⟩, _, _, _, h | .bool, ⟨.blendw _ _, _⟩, _, _, _, h
  | .bool, ⟨.fadd _, _⟩, _, _, _, h | .bool, ⟨.fsub _, _⟩, _, _, _, h
  | .bool, ⟨.fmul _, _⟩, _, _, _, h | .bool, ⟨.fdiv _, _⟩, _, _, _, h
  | .bool, ⟨.ffma _, _⟩, _, _, _, h | .bool, ⟨.fsqrt _, _⟩, _, _, _, h
  | .bool, ⟨.fneg _, _⟩, _, _, _, h | .bool, ⟨.fabs _, _⟩, _, _, _, h
  | .bool, ⟨.pcmpMask _ _, _⟩, _, _, _, h | .bool, ⟨.perm128 _ _, _⟩, _, _, _, h
  | .bits _, _, _, _, _, h | .float _, _, _, _, _, h | .pair _ _, _, _, _, _, h => by
    cases h

/-! ## 5. `mkShortcircuit` Preservation (`wfCheck`, `callsOk`, `wp`) -/

private def mkShortcircuitBody {rs : List Ty} (isOr : Bool) (c1 c2 : Arg K .bool)
    (T F : TFlat rs) : TFlat rs :=
  if isOr then
    if isSmallArm T then
      .jnz c1 T (.jnz c2 T F)
    else
      .group (sig := [[]]) (.cons (shiftLabelsTFlat 0 1 T) .nil)
        (.jnz c1 (.jump (ts := []) 0 ())
          (.jnz c2 (.jump (ts := []) 0 ()) (shiftLabelsTFlat 0 1 F)))
  else
    if isSmallArm F then
      .jnz c1 (.jnz c2 T F) F
    else
      .group (sig := [[]]) (.cons (shiftLabelsTFlat 0 1 F) .nil)
        (.jnz c1 (.jnz c2 (shiftLabelsTFlat 0 1 T) (.jump (ts := []) 0 ()))
          (.jump (ts := []) 0 ()))

private theorem mkShortcircuit_eq {rs : List Ty} (isOr : Bool) (a b : Arg K .bool)
    (T F : TFlat rs) :
    mkShortcircuit isOr a b T F =
      match a, b with
      | .var i, .var j =>
        if i < j then mkShortcircuitBody isOr b a T F else mkShortcircuitBody isOr a b T F
      | _, _ => mkShortcircuitBody isOr a b T F := by
  unfold mkShortcircuit mkShortcircuitBody
  cases a with
  | imm _ => cases b <;> rfl
  | var i =>
    cases b with
    | imm _ => rfl
    | var j =>
      dsimp only
      by_cases hlt : i < j <;> simp [hlt]

private theorem mkShortcircuitBody_wfCheck {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (isOr : Bool) (c1 c2 : Arg K .bool) (T F : TFlat rs)
    (hc1 : checkArg G .bool c1 = true) (hc2 : checkArg G .bool c2 = true)
    (hT : T.wfCheck G D = true) (hF : F.wfCheck G D = true) :
    (mkShortcircuitBody isOr c1 c2 T F).wfCheck G D = true := by
  unfold mkShortcircuitBody
  have hTsh : (shiftLabelsTFlat 0 1 T).wfCheck G ([] :: D) = true := by
    simpa using (wfCheck_shiftLabelsTFlat G [] [[]] D T).trans hT
  have hFsh : (shiftLabelsTFlat 0 1 F).wfCheck G ([] :: D) = true := by
    simpa using (wfCheck_shiftLabelsTFlat G [] [[]] D F).trans hF
  cases isOr
  · cases isSmallArm F
    · simp only [Bool.false_eq_true, ↓reduceIte, wfCheck_group_eq, wfCheckB_cons_eq,
        wfCheckB_nil_eq, wfCheck_jnz_eq, wfCheck_jump_eq, pushTypes, checkArgs, hc1, hc2,
        hTsh, hFsh, Bool.and_true]
      rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, wfCheck_jnz_eq, hc1, hc2, hT, hF, Bool.and_self]
  · cases isSmallArm T
    · simp only [Bool.false_eq_true, ↓reduceIte, wfCheck_group_eq, wfCheckB_cons_eq,
        wfCheckB_nil_eq, wfCheck_jnz_eq, wfCheck_jump_eq, pushTypes, checkArgs, hc1, hc2,
        hTsh, hFsh, Bool.and_true]
      rfl
    · simp only [↓reduceIte, wfCheck_jnz_eq, hc1, hc2, hT, hF, Bool.and_self]

private theorem mkShortcircuit_wfCheck {rs : List Ty} (G : List Ty) (D : List (List Ty))
    (isOr : Bool) (a b : Arg K .bool) (T F : TFlat rs)
    (ha : checkArg G .bool a = true) (hb : checkArg G .bool b = true)
    (hT : T.wfCheck G D = true) (hF : F.wfCheck G D = true) :
    (mkShortcircuit isOr a b T F).wfCheck G D = true := by
  rw [mkShortcircuit_eq]
  cases a with
  | imm _ => exact mkShortcircuitBody_wfCheck G D isOr _ _ T F ha hb hT hF
  | var i =>
    cases b with
    | imm _ => exact mkShortcircuitBody_wfCheck G D isOr _ _ T F ha hb hT hF
    | var j =>
      dsimp only
      by_cases hlt : i < j <;> simp only [hlt, ↓reduceIte]
      · exact mkShortcircuitBody_wfCheck G D isOr _ _ T F hb ha hT hF
      · exact mkShortcircuitBody_wfCheck G D isOr _ _ T F ha hb hT hF

private theorem mkShortcircuit_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (isOr : Bool) (a b : Arg K .bool) (T F : TFlat rs)
    (hT : PassFlatKit.callsOkTF allowed exits T)
    (hF : PassFlatKit.callsOkTF allowed exits F) :
    PassFlatKit.callsOkTF allowed exits (mkShortcircuit isOr a b T F) := by
  have hTsh := callsOk_shiftLabelsTFlat 0 1 T hT
  have hFsh := callsOk_shiftLabelsTFlat 0 1 F hF
  have hbody : ∀ c1 c2,
      PassFlatKit.callsOkTF allowed exits (mkShortcircuitBody isOr c1 c2 T F) := by
    intro c1 c2; unfold mkShortcircuitBody
    cases isOr
    · cases isSmallArm F
      · exact ⟨⟨hFsh, trivial⟩, ⟨hTsh, trivial⟩, trivial⟩
      · exact ⟨⟨hT, hF⟩, hF⟩
    · cases isSmallArm T
      · exact ⟨⟨hTsh, trivial⟩, trivial, trivial, hFsh⟩
      · exact ⟨hT, hT, hF⟩
  rw [mkShortcircuit_eq]
  cases a with
  | imm _ => exact hbody _ _
  | var i =>
    cases b with
    | imm _ => exact hbody _ _
    | var j => dsimp only; by_cases hlt : i < j <;> simp only [hlt, ↓reduceIte] <;> exact hbody _ _

private theorem mkShortcircuitBody_wp {Γ_env : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (vs : List ((u : Ty) × Val u)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64)
    (isOr : Bool) (c1 c2 : Arg K .bool) {v1 v2 : Arg Val .bool}
    (hc1 : denoteArg vs c1 = some v1) (hc2 : denoteArg vs c2 = some v2)
    (T F : TFlat rs)
    (hwp : ((if isOr then (v1.val || v2.val) else (v1.val && v2.val)) = true →
              wp Γ_env Q X (denote Val Cont T vs ls) m) ∧
           ((if isOr then (v1.val || v2.val) else (v1.val && v2.val)) = false →
              wp Γ_env Q X (denote Val Cont F vs ls) m)) :
    wp Γ_env Q X (denote Val Cont (mkShortcircuitBody isOr c1 c2 T F) vs ls) m := by
  unfold mkShortcircuitBody
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte] at hwp ⊢
    cases isSmallArm F
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [denote_group_eq]; dsimp only [wp]
      intro (jF, ()) ⟨hCl, _⟩
      have hFsh : denote Val Cont (shiftLabelsTFlat 0 1 F) vs (⟨[], jF⟩ :: ls) =
          denote Val Cont F vs ls :=
        denote_shiftLabelsTFlat Val Cont F vs [] [⟨[], jF⟩] ls
      have hTsh : denote Val Cont (shiftLabelsTFlat 0 1 T) vs (⟨[], jF⟩ :: ls) =
          denote Val Cont T vs ls :=
        denote_shiftLabelsTFlat Val Cont T vs [] [⟨[], jF⟩] ls
      have hj : lookupL (pushTup (as := [[]]) (jF, ()) ls) [] 0 = some jF := by
        dsimp only [pushTup, lookupL, listGet?]; exact PassFlatKit.castListTy_self [] jF
      rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2, denote_jump_eq, hj, denoteArgs_nil_eq]
      dsimp only [pushTup] at hCl ⊢
      rw [hTsh]
      rw [hFsh] at hCl
      dsimp only [wp]
      cases hv1 : v1.val <;> cases hv2 : v2.val <;> simp_all
    · simp only [↓reduceIte]
      rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2]; dsimp only [wp]
      cases hv1 : v1.val <;> cases hv2 : v2.val <;> simp_all
  · simp only [↓reduceIte] at hwp ⊢
    cases isSmallArm T
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [denote_group_eq]; dsimp only [wp]
      intro (jT, ()) ⟨hCl, _⟩
      have hTsh : denote Val Cont (shiftLabelsTFlat 0 1 T) vs (⟨[], jT⟩ :: ls) =
          denote Val Cont T vs ls :=
        denote_shiftLabelsTFlat Val Cont T vs [] [⟨[], jT⟩] ls
      have hFsh : denote Val Cont (shiftLabelsTFlat 0 1 F) vs (⟨[], jT⟩ :: ls) =
          denote Val Cont F vs ls :=
        denote_shiftLabelsTFlat Val Cont F vs [] [⟨[], jT⟩] ls
      have hj : lookupL (pushTup (as := [[]]) (jT, ()) ls) [] 0 = some jT := by
        dsimp only [pushTup, lookupL, listGet?]; exact PassFlatKit.castListTy_self [] jT
      rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2, denote_jump_eq, hj, denoteArgs_nil_eq]
      dsimp only [pushTup] at hCl ⊢
      rw [hFsh]
      rw [hTsh] at hCl
      dsimp only [wp]
      cases hv1 : v1.val <;> cases hv2 : v2.val <;> simp_all
    · simp only [↓reduceIte]
      rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2]; dsimp only [wp]
      cases hv1 : v1.val <;> cases hv2 : v2.val <;> simp_all

private theorem mkShortcircuit_wp {Γ_env : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (vs : List ((u : Ty) × Val u)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64)
    (isOr : Bool) (a b : Arg K .bool) {va vb : Arg Val .bool}
    (ha : denoteArg vs a = some va) (hb : denoteArg vs b = some vb)
    (T F : TFlat rs)
    (hwp : ((if isOr then (va.val || vb.val) else (va.val && vb.val)) = true →
              wp Γ_env Q X (denote Val Cont T vs ls) m) ∧
           ((if isOr then (va.val || vb.val) else (va.val && vb.val)) = false →
              wp Γ_env Q X (denote Val Cont F vs ls) m)) :
    wp Γ_env Q X (denote Val Cont (mkShortcircuit isOr a b T F) vs ls) m := by
  rw [mkShortcircuit_eq]
  cases a with
  | imm _ => exact mkShortcircuitBody_wp vs ls m isOr _ _ ha hb T F hwp
  | var i =>
    cases b with
    | imm _ => exact mkShortcircuitBody_wp vs ls m isOr _ _ ha hb T F hwp
    | var j =>
      dsimp only
      by_cases hlt : i < j <;> simp only [hlt, ↓reduceIte]
      · refine mkShortcircuitBody_wp vs ls m isOr _ _ hb ha T F ?_
        have hcomm : (if isOr then (vb.val || va.val) else (vb.val && va.val)) =
            (if isOr then (va.val || vb.val) else (va.val && vb.val)) := by
          cases isOr <;> simp [Bool.or_comm, Bool.and_comm]
        rwa [hcomm]
      · exact mkShortcircuitBody_wp vs ls m isOr _ _ ha hb T F hwp

/-! ## 6. `sinkLet?` Preservation (`wfCheck`, `callsOk`, `wp`) -/

private theorem sinkLet?_wfCheck {rs : List Ty} (addSubOnly : Bool) :
    (fuel dupB : Nat) → (moved : Bool) → {t : Ty} → (op : Op K [t]) → (k res : TFlat rs) →
    {G : List Ty} → {D : List (List Ty)} →
    sinkLet? addSubOnly fuel dupB moved op k = some res →
    (TFlat.let_ op k).wfCheck G D = true →
    res.wfCheck G D = true
  | 0, _, _, _, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, dupB, moved, t, op, k, res, G, D, h, hwf => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at hwf
    rcases hwf with ⟨hop, hk⟩
    dsimp only [pushTypes] at hk
    unfold sinkLet? at h
    cases k with
    | jnz c T F =>
      rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨⟨hc, hT⟩, hF⟩
      cases hc0 : hasVarArg 0 c with
      | true =>
        simp only [hc0, ↓reduceIte] at h
        split at h
        · cases hbo : asBoolOrAnd? op with
          | none =>
            rw [hbo] at h; dsimp only at h
            split at h
            · injection h with h; subst h
              simp [TFlat.wfCheck, pushTypes, hop, hc, hT, hF]
            · cases h
          | some p =>
            rcases p with ⟨isOr, a, b⟩
            rw [hbo] at h; dsimp only at h
            split at h
            · rename_i hnv
              injection h with h; subst h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnv
              obtain ⟨htb, hargs, _⟩ := asBoolOrAnd?_spec op hbo
              subst htb
              obtain ⟨ha, hb⟩ := hargs G hop
              exact mkShortcircuit_wfCheck G D isOr a b _ _ ha hb
                ((wfCheck_unshiftTFlat .bool G D T hnv.1).trans hT)
                ((wfCheck_unshiftTFlat .bool G D F hnv.2).trans hF)
            · cases h
        · cases h
      | false =>
        simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
        have hc' : checkArg G .bool (unshiftArg 0 c) = true :=
          (checkArg_unshiftArg t G c hc0).trans hc
        cases hT0 : hasVarTFlat 0 T <;> cases hF0 : hasVarTFlat 0 F <;>
          simp only [hT0, hF0, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
            ↓reduceIte, Bool.false_eq_true] at h
        · split at h
          · injection h with h; subst h
            rw [wfCheck_jnz_eq, hc', (wfCheck_unshiftTFlat t G D T hT0).trans hT,
              (wfCheck_unshiftTFlat t G D F hF0).trans hF]; rfl
          · cases h
        · split at h
          · injection h with h; subst h
            have hF' :
                ((sinkLet? addSubOnly fuel dupB false op F).getD (.let_ op F)).wfCheck G D =
                  true := by
              cases hs : sinkLet? addSubOnly fuel dupB false op F with
              | none => simp [TFlat.wfCheck, pushTypes, hop, hF]
              | some r =>
                exact sinkLet?_wfCheck addSubOnly fuel dupB false op F r hs
                  (by simp [TFlat.wfCheck, pushTypes, hop, hF])
            rw [wfCheck_jnz_eq, hc', (wfCheck_unshiftTFlat t G D T hT0).trans hT, hF']; rfl
          · cases h
        · split at h
          · injection h with h; subst h
            have hT' :
                ((sinkLet? addSubOnly fuel dupB false op T).getD (.let_ op T)).wfCheck G D =
                  true := by
              cases hs : sinkLet? addSubOnly fuel dupB false op T with
              | none => simp [TFlat.wfCheck, pushTypes, hop, hT]
              | some r =>
                exact sinkLet?_wfCheck addSubOnly fuel dupB false op T r hs
                  (by simp [TFlat.wfCheck, pushTypes, hop, hT])
            rw [wfCheck_jnz_eq, hc', hT', (wfCheck_unshiftTFlat t G D F hF0).trans hF]; rfl
          · cases h
        · split at h
          · cases hbase : baseVarOfAddSub? op.code op.args with
            | none => rw [hbase] at h; cases h
            | some p =>
              rw [hbase] at h; dsimp only at h
              split at h
              · injection h with h; subst h
                have hT' :
                    ((sinkLet? addSubOnly fuel (dupB - 1) false op T).getD
                      (.let_ op T)).wfCheck G D = true := by
                  cases hs : sinkLet? addSubOnly fuel (dupB - 1) false op T with
                  | none => simp [TFlat.wfCheck, pushTypes, hop, hT]
                  | some r =>
                    exact sinkLet?_wfCheck addSubOnly fuel (dupB - 1) false op T r hs
                      (by simp [TFlat.wfCheck, pushTypes, hop, hT])
                have hF' :
                    ((sinkLet? addSubOnly fuel (dupB - 1) false op F).getD
                      (.let_ op F)).wfCheck G D = true := by
                  cases hs : sinkLet? addSubOnly fuel (dupB - 1) false op F with
                  | none => simp [TFlat.wfCheck, pushTypes, hop, hF]
                  | some r =>
                    exact sinkLet?_wfCheck addSubOnly fuel (dupB - 1) false op F r hs
                      (by simp [TFlat.wfCheck, pushTypes, hop, hF])
                rw [wfCheck_jnz_eq, hc', hT', hF']; rfl
              · cases h
          · cases h
    | group bs k_in =>
      rename_i sig
      rw [wfCheck_group_eq, Bool.and_eq_true] at hk
      rcases hk with ⟨hbs, hkin⟩
      dsimp only at h
      split at h
      · rename_i hnbs
        simp only [Bool.not_eq_true'] at hnbs
        have hbs' := (wfCheck_unshiftTBlocks t G (pushTypes sig D) bs hnbs).trans hbs
        cases hs : sinkLet? addSubOnly fuel dupB moved op k_in with
        | some k_in' =>
          rw [hs] at h; injection h with h; subst h
          rw [wfCheck_group_eq, hbs',
            sinkLet?_wfCheck addSubOnly fuel dupB moved op k_in k_in' hs
              (by simp [TFlat.wfCheck, pushTypes, hop, hkin])]; rfl
        | none =>
          rw [hs] at h; dsimp only at h
          split at h
          · cases k_in with
            | jnz c' T' F' =>
              dsimp only at h
              split at h
              · injection h with h; subst h
                rw [wfCheck_group_eq, hbs', wfCheck_let_eq, hop]
                dsimp only [pushTypes]; rw [hkin]; rfl
              · cases h
            | _ => cases h
          · cases h
      · cases h
    | let_ op2 k_in =>
      rename_i ts2
      cases ts2 with
      | nil => cases h
      | cons t2 tl2 =>
        cases tl2 with
        | cons _ _ => cases h
        | nil =>
          rw [wfCheck_let_eq, Bool.and_eq_true] at hk
          rcases hk with ⟨hop2, hkin⟩
          dsimp only [pushTypes] at hkin
          dsimp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            have hop2' : checkArgs G (unshiftArgs 0 op2.args) = true :=
              (checkArgs_unshiftArgs t G op2.args hcond.1.2).trans hop2
            have hop1' : checkArgs (t2 :: G) (shiftTupAbove 0 1 op.args) = true := by
              simpa using (checkArgs_shiftTupAbove [] [t2] G op.args).trans hop
            have hkin' : (swapVarTFlat 0 k_in).wfCheck (t :: t2 :: G) D = true := by
              simpa using (wfCheck_swapVarTFlat [] t2 t G D k_in).trans hkin
            cases hs : sinkLet? addSubOnly fuel dupB true ⟨op.code, shiftTupAbove 0 1 op.args⟩
                (swapVarTFlat 0 k_in) with
            | none => rw [hs] at h; cases h
            | some k_in' =>
              rw [hs] at h; injection h with h; subst h
              rw [wfCheck_let_eq, hop2']
              dsimp only [pushTypes]
              exact sinkLet?_wfCheck addSubOnly fuel dupB true _ _ k_in' hs
                (by simp [TFlat.wfCheck, pushTypes, hop1', hkin'])
          · cases h
    | _ => cases h

private theorem sinkLet?_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (addSubOnly : Bool) :
    (fuel dupB : Nat) → (moved : Bool) → {t : Ty} → (op : Op K [t]) → (k res : TFlat rs) →
    sinkLet? addSubOnly fuel dupB moved op k = some res →
    PassFlatKit.callsOkTF allowed exits k →
    PassFlatKit.callsOkTF allowed exits res
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, dupB, moved, t, op, k, res, h, hc => by
    unfold sinkLet? at h
    cases k with
    | jnz c T F =>
      rcases hc with ⟨hcT, hcF⟩
      cases hc0 : hasVarArg 0 c with
      | true =>
        simp only [hc0, ↓reduceIte] at h
        split at h
        · cases hbo : asBoolOrAnd? op with
          | none =>
            rw [hbo] at h; dsimp only at h
            split at h
            · injection h with h; subst h; exact ⟨hcT, hcF⟩
            · cases h
          | some p =>
            rcases p with ⟨isOr, a, b⟩
            rw [hbo] at h; dsimp only at h
            split at h
            · injection h with h; subst h
              exact mkShortcircuit_callsOk isOr a b _ _
                (callsOk_unshiftTFlat 0 T hcT) (callsOk_unshiftTFlat 0 F hcF)
            · cases h
        · cases h
      | false =>
        simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
        cases hT0 : hasVarTFlat 0 T <;> cases hF0 : hasVarTFlat 0 F <;>
          simp only [hT0, hF0, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
            ↓reduceIte, Bool.false_eq_true] at h
        · split at h
          · injection h with h; subst h
            exact ⟨callsOk_unshiftTFlat 0 T hcT, callsOk_unshiftTFlat 0 F hcF⟩
          · cases h
        · split at h
          · injection h with h; subst h
            refine ⟨callsOk_unshiftTFlat 0 T hcT, ?_⟩
            cases hs : sinkLet? addSubOnly fuel dupB false op F with
            | none => exact hcF
            | some r => exact sinkLet?_callsOk addSubOnly fuel dupB false op F r hs hcF
          · cases h
        · split at h
          · injection h with h; subst h
            refine ⟨?_, callsOk_unshiftTFlat 0 F hcF⟩
            cases hs : sinkLet? addSubOnly fuel dupB false op T with
            | none => exact hcT
            | some r => exact sinkLet?_callsOk addSubOnly fuel dupB false op T r hs hcT
          · cases h
        · split at h
          · cases hbase : baseVarOfAddSub? op.code op.args with
            | none => rw [hbase] at h; cases h
            | some p =>
              rw [hbase] at h; dsimp only at h
              split at h
              · injection h with h; subst h
                refine ⟨?_, ?_⟩
                · cases hs : sinkLet? addSubOnly fuel (dupB - 1) false op T with
                  | none => exact hcT
                  | some r => exact sinkLet?_callsOk addSubOnly fuel (dupB - 1) false op T r hs hcT
                · cases hs : sinkLet? addSubOnly fuel (dupB - 1) false op F with
                  | none => exact hcF
                  | some r => exact sinkLet?_callsOk addSubOnly fuel (dupB - 1) false op F r hs hcF
              · cases h
          · cases h
    | group bs k_in =>
      rcases hc with ⟨hcbs, hck⟩
      dsimp only at h
      split at h
      · cases hs : sinkLet? addSubOnly fuel dupB moved op k_in with
        | some k_in' =>
          rw [hs] at h; injection h with h; subst h
          exact ⟨callsOk_unshiftTFlat.callsOkB_unshiftTBlocks 0 bs hcbs,
            sinkLet?_callsOk addSubOnly fuel dupB moved op k_in k_in' hs hck⟩
        | none =>
          rw [hs] at h; dsimp only at h
          split at h
          · cases k_in with
            | jnz c' T' F' =>
              dsimp only at h
              split at h
              · injection h with h; subst h
                exact ⟨callsOk_unshiftTFlat.callsOkB_unshiftTBlocks 0 bs hcbs, hck⟩
              · cases h
            | _ => cases h
          · cases h
      · cases h
    | let_ op2 k_in =>
      rename_i ts2
      cases ts2 with
      | nil => cases h
      | cons t2 tl2 =>
        cases tl2 with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          split at h
          · cases hs : sinkLet? addSubOnly fuel dupB true ⟨op.code, shiftTupAbove 0 1 op.args⟩
                (swapVarTFlat 0 k_in) with
            | none => rw [hs] at h; cases h
            | some k_in' =>
              rw [hs] at h; injection h with h; subst h
              exact sinkLet?_callsOk addSubOnly fuel dupB true _ _ k_in' hs
                (callsOk_swapVarTFlat 0 k_in hc)
          · cases h
    | _ => cases h

private theorem sinkLet?_wp {Γ_env : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (addSubOnly : Bool) :
    (fuel dupB : Nat) → (moved : Bool) → {t : Ty} → (op : Op K [t]) → (k res : TFlat rs) →
    (vs : List ((u : Ty) × Val u)) → (ls : List ((ts : List Ty) × Cont ts)) → (m : Mem 64) →
    sinkLet? addSubOnly fuel dupB moved op k = some res →
    wp Γ_env Q X (denote Val Cont (.let_ op k) vs ls) m →
    wp Γ_env Q X (denote Val Cont res vs ls) m
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, dupB, moved, t, op, k, res, vs, ls, m, h, hwp => by
    unfold sinkLet? at h
    cases k with
    | jnz c T F =>
      cases hc0 : hasVarArg 0 c with
      | true =>
        simp only [hc0, ↓reduceIte] at h
        have hceq : c = .var 0 := hasVarArg_zero_eq_true hc0
        subst hceq
        split at h
        · cases hbo : asBoolOrAnd? op with
          | none =>
            rw [hbo] at h; dsimp only at h
            split at h
            · injection h with h; subst h; exact hwp
            · cases h
          | some p =>
            rcases p with ⟨isOr, a, b⟩
            rw [hbo] at h; dsimp only at h
            split at h
            · rename_i hnv
              injection h with h; subst h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnv
              obtain ⟨_, _, hspec⟩ := asBoolOrAnd?_spec op hbo
              obtain ⟨va, vb, ha, hb, hT', hF'⟩ := hspec vs ls m T F hnv.1 hnv.2 hwp
              exact mkShortcircuit_wp vs ls m isOr a b ha hb _ _ ⟨hT', hF'⟩
            · cases h
        · cases h
      | false =>
        simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h
        rw [denote_let_eq] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some args' =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          have hex := OpCode.wp_exists op.code (vals args') hwp
          rcases hex with ⟨⟨v0, ⟨⟩⟩, hv0⟩
          have hc_some : ∃ vc, denoteArg vs (unshiftArg 0 c) = some vc := by
            dsimp only [pushTup] at hv0
            rw [denote_jnz_eq] at hv0
            cases hcv : denoteArg (⟨t, v0⟩ :: vs) c with
            | none => rw [hcv] at hv0; exact False.elim hv0
            | some vc => exact ⟨vc, (denoteArg_unshiftArg v0 vs c hc0).trans hcv⟩
          rcases hc_some with ⟨vc, hvc⟩
          have hvc_eq : ∀ v : Val t, denoteArg (⟨t, v⟩ :: vs) c = some vc := fun v =>
            (denoteArg_unshiftArg v vs c hc0).symm.trans hvc
          have hwp' : Op.wp ⟨op.code, args'⟩ (fun r =>
              (vc.val = true → wp Γ_env Q X (denote Val Cont T (⟨t, r.1⟩ :: vs) ls) m) ∧
              (vc.val = false → wp Γ_env Q X (denote Val Cont F (⟨t, r.1⟩ :: vs) ls) m)) := by
            refine Op.wp_mono (fun r hr => ?_) hwp
            rcases r with ⟨rv, ⟨⟩⟩
            dsimp only [pushTup] at hr
            rw [denote_jnz_eq, hvc_eq rv] at hr
            exact hr
          have hletT :
              vc.val = true → wp Γ_env Q X (denote Val Cont (.let_ op T) vs ls) m := fun hct => by
            rw [denote_let_eq, hargs]; dsimp only [wp]
            exact Op.wp_mono (fun r hr => by rcases r with ⟨rv, ⟨⟩⟩; exact hr.1 hct) hwp'
          have hletF :
              vc.val = false → wp Γ_env Q X (denote Val Cont (.let_ op F) vs ls) m := fun hcf => by
            rw [denote_let_eq, hargs]; dsimp only [wp]
            exact Op.wp_mono (fun r hr => by rcases r with ⟨rv, ⟨⟩⟩; exact hr.2 hcf) hwp'
          have hdropT : hasVarTFlat 0 T = false → vc.val = true →
              wp Γ_env Q X (denote Val Cont (unshiftTFlat 0 T) vs ls) m := fun hT0 hct => by
            obtain ⟨⟨rv, ⟨⟩⟩, hr⟩ := OpCode.wp_exists op.code (vals args') hwp'
            rw [denote_unshiftTFlat Val Cont rv vs ls T hT0]
            exact hr.1 hct
          have hdropF : hasVarTFlat 0 F = false → vc.val = false →
              wp Γ_env Q X (denote Val Cont (unshiftTFlat 0 F) vs ls) m := fun hF0 hcf => by
            obtain ⟨⟨rv, ⟨⟩⟩, hr⟩ := OpCode.wp_exists op.code (vals args') hwp'
            rw [denote_unshiftTFlat Val Cont rv vs ls F hF0]
            exact hr.2 hcf
          cases hT0 : hasVarTFlat 0 T <;> cases hF0 : hasVarTFlat 0 F <;>
            simp only [hT0, hF0, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
              ↓reduceIte, Bool.false_eq_true] at h
          · split at h
            · injection h with h; subst h
              rw [denote_jnz_eq, hvc]; exact ⟨hdropT hT0, hdropF hF0⟩
            · cases h
          · split at h
            · injection h with h; subst h
              rw [denote_jnz_eq, hvc]
              refine ⟨hdropT hT0, fun hcf => ?_⟩
              cases hs : sinkLet? addSubOnly fuel dupB false op F with
              | none => exact hletF hcf
              | some r => exact sinkLet?_wp addSubOnly fuel dupB false op F r vs ls m hs (hletF hcf)
            · cases h
          · split at h
            · injection h with h; subst h
              rw [denote_jnz_eq, hvc]
              refine ⟨fun hct => ?_, hdropF hF0⟩
              cases hs : sinkLet? addSubOnly fuel dupB false op T with
              | none => exact hletT hct
              | some r => exact sinkLet?_wp addSubOnly fuel dupB false op T r vs ls m hs (hletT hct)
            · cases h
          · split at h
            · cases hbase : baseVarOfAddSub? op.code op.args with
              | none => rw [hbase] at h; cases h
              | some p =>
                rw [hbase] at h; dsimp only at h
                split at h
                · injection h with h; subst h
                  rw [denote_jnz_eq, hvc]
                  refine ⟨fun hct => ?_, fun hcf => ?_⟩
                  · cases hs : sinkLet? addSubOnly fuel (dupB - 1) false op T with
                    | none => exact hletT hct
                    | some r =>
                      exact sinkLet?_wp addSubOnly fuel (dupB - 1) false op T r vs ls m hs
                        (hletT hct)
                  · cases hs : sinkLet? addSubOnly fuel (dupB - 1) false op F with
                    | none => exact hletF hcf
                    | some r =>
                      exact sinkLet?_wp addSubOnly fuel (dupB - 1) false op F r vs ls m hs
                        (hletF hcf)
                · cases h
            · cases h
    | group bs k_in =>
      dsimp only at h
      split at h
      · rename_i hnbs
        simp only [Bool.not_eq_true'] at hnbs
        rw [denote_let_eq] at hwp
        cases hargs : denoteArgs vs op.args with
        | none => rw [hargs] at hwp; exact False.elim hwp
        | some args' =>
          rw [hargs] at hwp; dsimp only [wp] at hwp
          have hpush : ∀ Js, Closed Γ_env Q X
              (denoteB Val Cont (unshiftTBlocks 0 bs) vs (pushTup Js ls)) Js →
              wp Γ_env Q X (denote Val Cont (.let_ op k_in) vs (pushTup Js ls)) m := by
            intro Js hCl
            rw [denote_let_eq, hargs]; dsimp only [wp]
            refine Op.wp_mono (fun r hr => ?_) hwp
            rcases r with ⟨rv, ⟨⟩⟩
            dsimp only [pushTup] at hr
            rw [denote_group_eq] at hr; dsimp only [wp] at hr
            have hCl' :
                Closed Γ_env Q X (denoteB Val Cont bs (⟨t, rv⟩ :: vs) (pushTup Js ls)) Js := by
              rwa [denoteB_unshiftTBlocks Val Cont rv vs (pushTup Js ls) bs hnbs] at hCl
            exact hr Js hCl'
          cases hs : sinkLet? addSubOnly fuel dupB moved op k_in with
          | some k_in' =>
            rw [hs] at h; injection h with h; subst h
            rw [denote_group_eq]; dsimp only [wp]
            intro Js hCl
            exact sinkLet?_wp addSubOnly fuel dupB moved op k_in k_in' vs (pushTup Js ls) m hs
              (hpush Js hCl)
          | none =>
            rw [hs] at h; dsimp only at h
            split at h
            · cases k_in with
              | jnz c' T' F' =>
                dsimp only at h
                split at h
                · injection h with h; subst h
                  rw [denote_group_eq]; dsimp only [wp]
                  exact hpush
                · cases h
              | _ => cases h
            · cases h
      · cases h
    | let_ op2 k_in =>
      rename_i ts2
      cases ts2 with
      | nil => cases h
      | cons t2 tl2 =>
        cases tl2 with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            cases hs : sinkLet? addSubOnly fuel dupB true ⟨op.code, shiftTupAbove 0 1 op.args⟩
                (swapVarTFlat 0 k_in) with
            | none => rw [hs] at h; cases h
            | some k_in' =>
              rw [hs] at h; injection h with h; subst h
              rw [denote_let_eq] at hwp
              cases hargs1 : denoteArgs vs op.args with
              | none => rw [hargs1] at hwp; exact False.elim hwp
              | some args1' =>
                rw [hargs1] at hwp; dsimp only [wp] at hwp
                obtain ⟨⟨v1, ⟨⟩⟩, hv1⟩ := OpCode.wp_exists op.code (vals args1') hwp
                dsimp only [pushTup] at hv1
                rw [denote_let_eq] at hv1
                have hargs2_ex :
                    ∃ args2', denoteArgs vs (unshiftArgs 0 op2.args) = some args2' := by
                  cases ha2 : denoteArgs (⟨t, v1⟩ :: vs) op2.args with
                  | none => rw [ha2] at hv1; exact False.elim hv1
                  | some a2 =>
                    exact ⟨a2, (denoteArgs_unshiftArgs v1 vs op2.args hcond.1.2).trans ha2⟩
                rcases hargs2_ex with ⟨args2', hargs2⟩
                have hargs2_eq :
                    ∀ v : Val t, denoteArgs (⟨t, v⟩ :: vs) op2.args = some args2' := fun v =>
                  (denoteArgs_unshiftArgs v vs op2.args hcond.1.2).symm.trans hargs2
                obtain ⟨⟨v2, ⟨⟩⟩, hv2⟩ := isDetTotalOp_wp_iff op2.code hcond.1.1 (vals args2')
                rw [denote_let_eq, hargs2]; dsimp only [wp, Op.wp]
                rw [hv2]
                dsimp only [pushTup]
                refine sinkLet?_wp addSubOnly fuel dupB true _ _ k_in' (⟨t2, v2⟩ :: vs) ls m hs ?_
                have hargs1_sh :
                    denoteArgs (⟨t2, v2⟩ :: vs) (shiftTupAbove 0 1 op.args) = some args1' := by
                  simpa using (denoteArgs_shiftTupAbove [] [⟨t2, v2⟩] vs op.args).trans hargs1
                rw [denote_let_eq, hargs1_sh]; dsimp only [wp]
                refine Op.wp_mono (fun r1 hr1 => ?_) hwp
                rcases r1 with ⟨rv1, ⟨⟩⟩
                dsimp only [pushTup] at hr1 ⊢
                rw [denote_let_eq, hargs2_eq rv1] at hr1
                dsimp only [wp] at hr1
                have hr2 := (hv2 _).mp hr1
                dsimp only [pushTup] at hr2
                have hsw := denote_swapVarTFlat Val Cont v2 rv1 k_in [] vs ls
                simpa using hsw.symm ▸ hr2
          · cases h
    | _ => cases h

/-! ## 7. `scWalkTFlat` and `boolShortcircuitFlat` Top-Level Soundness (`<= std3`) -/

mutual
private theorem scWalkTFlat_wfCheck (addSubOnly : Bool) (dupB : Nat) {rs : List Ty} :
    (tf : TFlat rs) → {G : List Ty} → {D : List (List Ty)} →
    tf.wfCheck G D = true → (scWalkTFlat addSubOnly dupB tf).wfCheck G D = true
  | .let_ (ts := []) op k, G, D, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_let_eq, h.1, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .let_ (ts := [_]) op k, G, D, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    have hk' := scWalkTFlat_wfCheck addSubOnly dupB k h.2
    have hlet : (TFlat.let_ op (scWalkTFlat addSubOnly dupB k)).wfCheck G D = true := by
      rw [wfCheck_let_eq, h.1, hk']; rfl
    cases hs : sinkLet? addSubOnly 8 dupB false op (scWalkTFlat addSubOnly dupB k) with
    | none => exact hlet
    | some r => exact sinkLet?_wfCheck addSubOnly 8 dupB false op _ r hs hlet
  | .let_ (ts := _ :: _ :: _) op k, G, D, h => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_let_eq, h.1, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .roAddr _ k, G, D, h => scWalkTFlat_wfCheck addSubOnly dupB k h
  | .fnAddr _ k, G, D, h => scWalkTFlat_wfCheck addSubOnly dupB k h
  | .load t a k, G, D, h => by
    rw [wfCheck_load_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_load_eq, h.1, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .store v a k, G, D, h => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_store_eq, h.1.1, h.1.2, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .call f bs args k _, G, D, h => by
    rw [wfCheck_call_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_call_eq, h.1, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .callTable tbl bs idx args k, G, D, h => by
    rw [wfCheck_callTable_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_callTable_eq, h.1.1, h.1.2, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .callInd fn bs args k, G, D, h => by
    rw [wfCheck_callInd_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_callInd_eq, h.1.1, h.1.2, scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .jnz c t e, G, D, h => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_jnz_eq, h.1.1, scWalkTFlat_wfCheck addSubOnly dupB t h.1.2,
      scWalkTFlat_wfCheck addSubOnly dupB e h.2]; rfl
  | .jump _ _, _, _, h => h
  | .ret _, _, _, h => h
  | .exit _ _, _, _, h => h
  | .hlt, _, _, h => h
  | .group bs k, G, D, h => by
    rw [wfCheck_group_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_group_eq, scWalkTBlocks_wfCheck addSubOnly dupB bs h.1,
      scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl
  | .stackalloc _ _ _ b k, G, D, h => by
    rw [wfCheck_stackalloc_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTFlat]
    rw [wfCheck_stackalloc_eq, scWalkTFlat_wfCheck addSubOnly dupB b h.1,
      scWalkTFlat_wfCheck addSubOnly dupB k h.2]; rfl

private theorem scWalkTBlocks_wfCheck (addSubOnly : Bool) (dupB : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → {G : List Ty} → {D : List (List Ty)} →
    bs.wfCheck G D = true → (scWalkTBlocks addSubOnly dupB bs).wfCheck G D = true
  | _, .nil, _, _, _ => rfl
  | _, .cons b bs, _, _, h => by
    rw [wfCheckB_cons_eq, Bool.and_eq_true] at h
    dsimp only [scWalkTBlocks]
    rw [wfCheckB_cons_eq, scWalkTFlat_wfCheck addSubOnly dupB b h.1,
      scWalkTBlocks_wfCheck addSubOnly dupB bs h.2]; rfl
end

mutual
private theorem scWalkTFlat_callsOk {allowed : List SigEntry} {exits : List Sym}
    (addSubOnly : Bool) (dupB : Nat) {rs : List Ty} :
    (tf : TFlat rs) → PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (scWalkTFlat addSubOnly dupB tf)
  | .let_ (ts := []) _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .let_ (ts := [_]) op k, h => by
    dsimp only [scWalkTFlat]
    have hk' := scWalkTFlat_callsOk addSubOnly dupB k h
    cases hs : sinkLet? addSubOnly 8 dupB false op (scWalkTFlat addSubOnly dupB k) with
    | none => exact hk'
    | some r => exact sinkLet?_callsOk addSubOnly 8 dupB false op _ r hs hk'
  | .let_ (ts := _ :: _ :: _) _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .roAddr _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .fnAddr _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .load _ _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .store _ _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .call _ _ _ k _, h => ⟨h.1, scWalkTFlat_callsOk addSubOnly dupB k h.2⟩
  | .callTable _ _ _ _ k, h => ⟨h.1, scWalkTFlat_callsOk addSubOnly dupB k h.2⟩
  | .callInd _ _ _ k, h => scWalkTFlat_callsOk addSubOnly dupB k h
  | .jnz _ t e, h =>
    ⟨scWalkTFlat_callsOk addSubOnly dupB t h.1, scWalkTFlat_callsOk addSubOnly dupB e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bs k, h =>
    ⟨scWalkTBlocks_callsOk addSubOnly dupB bs h.1, scWalkTFlat_callsOk addSubOnly dupB k h.2⟩
  | .stackalloc _ _ _ b k, h =>
    ⟨scWalkTFlat_callsOk addSubOnly dupB b h.1, scWalkTFlat_callsOk addSubOnly dupB k h.2⟩

private theorem scWalkTBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    (addSubOnly : Bool) (dupB : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (scWalkTBlocks addSubOnly dupB bs)
  | _, .nil, _ => trivial
  | _, .cons b bs, h =>
    ⟨scWalkTFlat_callsOk addSubOnly dupB b h.1, scWalkTBlocks_callsOk addSubOnly dupB bs h.2⟩
end

mutual
private theorem scWalkTFlat_wp {Γ_env : Env} {rs : List Ty}
    (addSubOnly : Bool) (dupB : Nat) :
    (tf : TFlat rs) → (vs : List ((u : Ty) × Val u)) → (ls : List ((ts : List Ty) × Cont ts)) →
    (m : Mem 64) → ∀ {Q : Post rs} {X : XPost},
    wp Γ_env Q X (denote Val Cont tf vs ls) m →
    wp Γ_env Q X (denote Val Cont (scWalkTFlat addSubOnly dupB tf) vs ls) m
  | .let_ (ts := []) op k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_let_eq] at h ⊢
    cases hargs : denoteArgs vs op.args with
    | none => rw [hargs] at h; exact h
    | some args' =>
      rw [hargs] at h; dsimp only [wp] at h ⊢
      exact Op.wp_mono (fun r hr => scWalkTFlat_wp addSubOnly dupB k (pushTup r vs) ls m hr) h
  | .let_ (ts := [_]) op k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]
    cases hs : sinkLet? addSubOnly 8 dupB false op (scWalkTFlat addSubOnly dupB k) with
    | none =>
      dsimp only [Option.getD]
      rw [denote_let_eq] at h ⊢
      cases hargs : denoteArgs vs op.args with
      | none => rw [hargs] at h; exact h
      | some args' =>
        rw [hargs] at h; dsimp only [wp] at h ⊢
        exact Op.wp_mono (fun r hr => scWalkTFlat_wp addSubOnly dupB k (pushTup r vs) ls m hr) h
    | some r =>
      dsimp only [Option.getD]
      refine sinkLet?_wp addSubOnly 8 dupB false op _ r vs ls m hs ?_
      rw [denote_let_eq] at h ⊢
      cases hargs : denoteArgs vs op.args with
      | none => rw [hargs] at h; exact h
      | some args' =>
        rw [hargs] at h; dsimp only [wp] at h ⊢
        exact Op.wp_mono (fun r hr => scWalkTFlat_wp addSubOnly dupB k (pushTup r vs) ls m hr) h
  | .let_ (ts := _ :: _ :: _) op k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_let_eq] at h ⊢
    cases hargs : denoteArgs vs op.args with
    | none => rw [hargs] at h; exact h
    | some args' =>
      rw [hargs] at h; dsimp only [wp] at h ⊢
      exact Op.wp_mono (fun r hr => scWalkTFlat_wp addSubOnly dupB k (pushTup r vs) ls m hr) h
  | .roAddr _ _, _, _, _ => fun h => False.elim h
  | .fnAddr _ _, _, _, _ => fun h => False.elim h
  | .load t a k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_load_eq] at h ⊢
    cases ha : denoteArg vs a with
    | none => rw [ha] at h; exact h
    | some a' =>
      rw [ha] at h; dsimp only [wp] at h ⊢
      rcases h with ⟨v, hv, hk⟩
      exact ⟨v, hv, scWalkTFlat_wp addSubOnly dupB k (⟨t, v⟩ :: vs) ls m hk⟩
  | .store v a k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_store_eq] at h ⊢
    cases hv : denoteArg vs v with
    | none => rw [hv] at h; exact h
    | some v' =>
      cases ha : denoteArg vs a with
      | none => rw [hv, ha] at h; exact h
      | some a' =>
        rw [hv, ha] at h; dsimp only [wp] at h ⊢
        exact ⟨h.1, scWalkTFlat_wp addSubOnly dupB k vs ls _ h.2⟩
  | .call f bs args k _, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_call_eq] at h ⊢
    cases ha : denoteArgs vs args with
    | none => rw [ha] at h; exact h
    | some args' =>
      rw [ha] at h; dsimp only [wp] at h ⊢
      rcases h with ⟨P, E, hcall, hk, hx⟩
      exact ⟨P, E, hcall,
        fun r m' hp => scWalkTFlat_wp addSubOnly dupB k (pushTup r vs) ls m' (hk r m' hp), hx⟩
  | .callTable tbl bs idx args k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_callTable_eq] at h ⊢
    cases hi : denoteArg vs idx with
    | none => rw [hi] at h; exact h
    | some idx' =>
      cases ha : denoteArgs vs args with
      | none => rw [hi, ha] at h; exact h
      | some args' =>
        rw [hi, ha] at h; dsimp only [wp] at h ⊢
        rcases h with ⟨f, hf, P, E, hcall, hk, hx⟩
        exact ⟨f, hf, P, E, hcall,
          fun r m' hp => scWalkTFlat_wp addSubOnly dupB k (pushTup r vs) ls m' (hk r m' hp), hx⟩
  | .callInd fn _ args _, vs, ls, _ => by
    intro h
    rw [denote_callInd_eq] at h
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at h <;> exact False.elim h
  | .jnz c t e, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_jnz_eq] at h ⊢
    cases hc : denoteArg vs c with
    | none => rw [hc] at h; exact h
    | some c' =>
      rw [hc] at h; dsimp only [wp] at h ⊢
      exact ⟨fun ht => scWalkTFlat_wp addSubOnly dupB t vs ls m (h.1 ht),
        fun hf => scWalkTFlat_wp addSubOnly dupB e vs ls m (h.2 hf)⟩
  | .jump _ _, _, _, _ => fun h => h
  | .ret _, _, _, _ => fun h => h
  | .exit _ _, _, _, _ => fun h => h
  | .hlt, _, _, _ => fun h => h
  | .group bs k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_group_eq] at h ⊢; dsimp only [wp] at h ⊢
    intro Js hCl'
    have hCl := scWalkTBlocks_closed addSubOnly dupB bs vs (pushTup Js ls) Js hCl'
    exact scWalkTFlat_wp addSubOnly dupB k vs (pushTup Js ls) m (h Js hCl)
  | .stackalloc _ _ ts b k, vs, ls, m => by
    intro h
    dsimp only [scWalkTFlat]; rw [denote_stackalloc_eq] at h ⊢; dsimp only [wp] at h ⊢
    refine ⟨h.1, fun p bs hal hlen m_all hsep done hdone => ?_⟩
    exact scWalkTFlat_wp addSubOnly dupB b (⟨i64, p⟩ :: vs) [⟨ts, done⟩] m_all
      (h.2 p bs hal hlen m_all hsep done fun res m_out ⟨m', hsep', hwp'⟩ =>
        hdone res m_out ⟨m', hsep', scWalkTFlat_wp addSubOnly dupB k (pushTup res vs) ls m' hwp'⟩)

private theorem scWalkTBlocks_closed {Γ_env : Env} {rs : List Ty}
    (addSubOnly : Bool) (dupB : Nat) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    (vs : List ((u : Ty) × Val u)) → (ls : List ((ts : List Ty) × Cont ts)) →
    (Js : Tup Cont sig) → ∀ {Q : Post rs} {X : XPost},
    Closed Γ_env Q X (denoteB Val Cont (scWalkTBlocks addSubOnly dupB bs) vs ls) Js →
    Closed Γ_env Q X (denoteB Val Cont bs vs ls) Js
  | _, .nil, _, _, () => fun _ => trivial
  | _, .cons b bs, vs, ls, (j, Js) => by
    intro h
    dsimp only [scWalkTBlocks, denoteB, Closed] at h ⊢
    exact ⟨fun xs m hb => h.1 xs m (scWalkTFlat_wp addSubOnly dupB b (pushTup xs vs) ls m hb),
      scWalkTBlocks_closed addSubOnly dupB bs vs ls Js h.2⟩
end

/-- `boolShortcircuitFlat` preserves `TFlat.wfCheck`. -/
public theorem boolShortcircuitFlat_wfCheck {rs : List Ty} {G : List Ty} {D : List (List Ty)}
    (tf : TFlat rs) (hwf : tf.wfCheck G D = true) :
    (boolShortcircuitFlat tf).wfCheck G D = true :=
  scWalkTFlat_wfCheck false 0 _ (scWalkTFlat_wfCheck true 1 tf hwf)

/-- `boolShortcircuitFlat` preserves `Expr.callsOk` on `denoteFunc`. -/
public theorem boolShortcircuitFlat_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true)
    (hc : (denoteFunc (as := as) tf (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits) :
    (denoteFunc (as := as) (boolShortcircuitFlat tf) (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  have hwf' := boolShortcircuitFlat_wfCheck tf hwf
  rw [PassFlatKit.denoteFunc_callsOk_iff hwf] at hc
  rw [PassFlatKit.denoteFunc_callsOk_iff hwf']
  exact scWalkTFlat_callsOk false 0 _ (scWalkTFlat_callsOk true 1 tf hc)

/-- `boolShortcircuitFlat` preserves `Func.wp` on `denoteFunc`. -/
public theorem boolShortcircuitFlat_spec {Γ : Env} {as rs : List Ty} (tf : TFlat rs)
    (xs : Tup Val as) (m : Mem 64) (Q : Post rs) (X : XPost)
    (hwp : Func.wp Γ (denoteFunc (as := as) tf) xs m Q X) :
    Func.wp Γ (denoteFunc (as := as) (boolShortcircuitFlat tf)) xs m Q X :=
  scWalkTFlat_wp false 0 _ (pushTup xs []) [] m (scWalkTFlat_wp true 1 tf (pushTup xs []) [] m hwp)

end OptFlatBranch

/-- `Func.boolShortcircuit` produces a well-formed PHOAS function. -/
public theorem Func.boolShortcircuit_wf {as rs : List Ty} (f : Func as rs) :
    (Func.boolShortcircuit f).Wf :=
  Func.wf_of_denote _ rfl

/-- `Func.boolShortcircuit` refines `Func.spec` for any well-formed function. -/
public theorem Func.boolShortcircuit_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.boolShortcircuit f) xs m Q X :=
  OptFlatBranch.boolShortcircuitFlat_spec (reifyFunc f) xs m Q X (Func.renorm_spec hf h)

/-- `Func.boolShortcircuit` preserves `Expr.callsOk` for any well-formed function. -/
public theorem Func.boolShortcircuit_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.boolShortcircuit f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits :=
  OptFlatBranch.boolShortcircuitFlat_callsOk (reifyFunc f) (PassFlatKit.reifyFunc_wfCheck hf)
    ((PassFlatKit.Func.renorm_callsOk hf).mpr hc)

end LeanQbe.T
