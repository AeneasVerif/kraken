/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proof: `Core/Level.lean:lk_level_finish_max` (`ProofsCoreAlgLevel5.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proof for
`Core/Level.lean:lk_level_finish_max` against `lkFinishMaxLex` (matching `Spec.lean:lkFinishMax`
with `lkLevelNormLtLex` from `ProofsCoreAlgLevelNormLt.lean`), preserving the in-place `lvls` array
footprint `bytes lvlsPtr (bytes64 ptrs')` with `ptrs'.Perm ptrs` on both success and OOM.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_xor_eq, wp_let_not_eq, wp_let_shl_eq, wp_let_lshr_eq,
  wp_let_cmp_eq, wp_let_select_eq, wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq,
  evalBits_ugt_eq, evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne,
  lift1, lift2, liftCmp, shl_three, cast_eq, ite_self,
  Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true, Bool.not_true, Bool.not_false,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, true_and, and_true,
  false_implies, true_implies, Option.some.injEq, exists_eq_left', decide_eq_true_eq,
  decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff]

public section

/-! ## 1. Pure Model (`lkInsertSortedLex`, `lkSortLevelsLex`, `lkFinishMaxLex`) & World Preds -/

/-- Insertion into a sorted level list using `lkLevelNormLtLex`. -/
@[expose] def lkInsertSortedLex (x : LkLevel) : List LkLevel → List LkLevel
  | [] => [x]
  | y :: ys => if lkLevelNormLtLex x y then x :: y :: ys else y :: lkInsertSortedLex x ys

/-- Insertion sort on universe levels using `lkLevelNormLtLex`. -/
@[expose] def lkSortLevelsLex : List LkLevel → List LkLevel
  | [] => []
  | x :: xs => lkInsertSortedLex x (lkSortLevelsLex xs)

/-- Pure model matching `Core/Level.lean:lk_level_finish_max`: sorts with `lkLevelNormLtLex`,
deduplicates equal-base runs keeping maximal offset, drops subsumed explicit constants, and builds
the left-associative n-ary `max` shifted by `k` (returning `zero.addOffset k` on empty input). -/
@[expose] def lkFinishMaxLex (args : List LkLevel) (k : Nat) : LkLevel :=
  match lkDropSubsumedExplicit (lkDedupMaxArgs (lkSortLevelsLex args)) with
  | [] => LkLevel.zero.addOffset k
  | d :: ds => lkMkNaryMax ((d :: ds).map (fun x => x.addOffset k))

/-- Capability predicate certifying `lk_level_norm_lt` on an `LkBaseWorld` against
`lkLevelNormLtLex` (matching the pattern of `LkLevelWorldOps.level_eq_ok`). -/
@[expose] def LkLevelNormLtOk {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) : Prop :=
  ∀ {s ext u v up vp F m Q X},
    W.RealL s u up → W.RealL s v vp → (W.Inv s ext ⋆ F) m →
    (∀ res m', (W.Inv s ext ⋆ F) m' →
      (res = (if lkLevelNormLtLex u v then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m') →
    lkLevelNormLtSpec (rt, pool, up, vp, ()) m Q X

/-- Element-wise realization of a `List LkLevel` by a pointer list in `W` at state `s`. -/
@[expose] def LkLevelListReal {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (s : σ) : List LkLevel → List (BitVec 64) → Prop
  | [], [] => True
  | u :: us, p :: ps => W.RealL s u p ∧ LkLevelListReal W s us ps
  | _, _ => False

theorem lkFinishMaxLex_nil (k : Nat) : lkFinishMaxLex [] k = LkLevel.zero.addOffset k := rfl

theorem lkDedupMaxArgs_ne_nil : ∀ {xs : List LkLevel}, xs ≠ [] → lkDedupMaxArgs xs ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [lkDedupMaxArgs]
  | x :: y :: rest, _ => by
    unfold lkDedupMaxArgs
    split
    · exact lkDedupMaxArgs_ne_nil (by simp)
    · simp

theorem lkDropSubsumedExplicit_ne_nil :
    ∀ {xs : List LkLevel}, xs ≠ [] → lkDropSubsumedExplicit xs ≠ []
  | [], h => absurd rfl h
  | x :: rest, _ => by
    unfold lkDropSubsumedExplicit
    dsimp only
    split
    · rename_i hcond
      intro hnil; subst hnil; simp at hcond
    · simp

theorem lkInsertSortedLex_length (x : LkLevel) (xs : List LkLevel) :
    (lkInsertSortedLex x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold lkInsertSortedLex
    split <;> simp [ih]

theorem lkSortLevelsLex_length (xs : List LkLevel) :
    (lkSortLevelsLex xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lkSortLevelsLex, lkInsertSortedLex_length, ih]

theorem lkFinishMaxLex_eq_of_ne_nil {args : List LkLevel} (hne : args ≠ []) (k : Nat) :
    lkFinishMaxLex args k =
      lkMkNaryMax
        ((lkDropSubsumedExplicit (lkDedupMaxArgs (lkSortLevelsLex args))).map
          (fun x => x.addOffset k)) := by
  have hsort : lkSortLevelsLex args ≠ [] := fun h =>
    hne (List.eq_nil_of_length_eq_zero (by rw [← lkSortLevelsLex_length, h]; rfl))
  have hdd := lkDropSubsumedExplicit_ne_nil (lkDedupMaxArgs_ne_nil hsort)
  unfold lkFinishMaxLex
  cases h : lkDropSubsumedExplicit (lkDedupMaxArgs (lkSortLevelsLex args)) with
  | nil => exact absurd h hdd
  | cons d ds => rfl

theorem LkLevelListReal.length_eq {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} :
    ∀ {us : List LkLevel} {ps : List (BitVec 64)},
      LkLevelListReal W s us ps → us.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, htl⟩ => congrArg Nat.succ (LkLevelListReal.length_eq htl)
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem LkLevelListReal.mono {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s1 s2 : σ} (hst : W.Step s1 s2) :
    ∀ {us : List LkLevel} {ps : List (BitVec 64)},
      LkLevelListReal W s1 us ps → LkLevelListReal W s2 us ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hh, htl⟩ => ⟨W.realL_mono hst hh, LkLevelListReal.mono hst htl⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

theorem LkLevelListReal.of_zip_all {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} :
    ∀ (pairs : List (LkLevel × BitVec 64)),
      (∀ e ∈ pairs, W.RealL s e.1 e.2) →
      LkLevelListReal W s (pairs.map Prod.fst) (pairs.map Prod.snd)
  | [], _ => trivial
  | e :: es, hall =>
    ⟨hall e (List.mem_cons_self),
      LkLevelListReal.of_zip_all es (fun x hx => hall x (List.mem_cons_of_mem _ hx))⟩

theorem LkLevelListReal.to_zip_all {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} :
    ∀ {us : List LkLevel} {ps : List (BitVec 64)},
      LkLevelListReal W s us ps → ∀ e ∈ us.zip ps, W.RealL s e.1 e.2
  | [], [], _, _, h => by simp at h
  | _ :: _, _ :: _, ⟨hh, htl⟩, e, he => by
    simp only [List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hh
    · exact LkLevelListReal.to_zip_all htl e he'
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => False.elim h

/-! ## 2. Strict Total Order of `lkLevelNormLtLex` -/

private theorem lkBytesCmp_eq_iff : ∀ (xs ys : List UInt8), lkBytesCmp xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs, y :: ys => by
    unfold lkBytesCmp
    by_cases hlt : x < y
    · simp only [hlt, ↓reduceIte]
      exact ⟨(fun h => by cases h), fun h => by
        injection h with hxy; subst hxy; exact absurd hlt (Nat.lt_irrefl _)⟩
    · simp only [hlt, ↓reduceIte]
      by_cases hgt : y < x
      · simp only [hgt, ↓reduceIte]
        exact ⟨(fun h => by cases h), fun h => by
          injection h with hxy; subst hxy; exact absurd hgt (Nat.lt_irrefl _)⟩
      · simp only [hgt, ↓reduceIte]
        have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          have : ¬ x.toNat < y.toNat := hlt
          have : ¬ y.toNat < x.toNat := hgt
          change x.toNat = y.toNat; omega))
        subst hxy; rw [lkBytesCmp_eq_iff xs ys]
        exact ⟨fun h => congrArg (x :: ·) h, (fun h => by injection h)⟩

private theorem lkBytesCmp_swap : ∀ (xs ys : List UInt8), lkBytesCmp xs ys = (lkBytesCmp ys xs).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold lkBytesCmp
    by_cases hlt : x < y
    · have hgt : ¬ y < x := by change ¬ y.toNat < x.toNat; change x.toNat < y.toNat at hlt; omega
      simp [hlt, hgt]
    · by_cases hgt : y < x
      · simp [hlt, hgt]
      · simp [hlt, hgt, lkBytesCmp_swap xs ys]

private theorem lkBytesCmp_trans_lt :
    ∀ (xs ys zs : List UInt8),
      lkBytesCmp xs ys = .lt → lkBytesCmp ys zs = .lt → lkBytesCmp xs zs = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold lkBytesCmp at h1 h2 ⊢
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · have hxz : x < z := by
          change x.toNat < z.toNat; change x.toNat < y.toNat at hxy
          change y.toNat < z.toNat at hyz; omega
        simp [hxz]
      · simp only [hyz, ↓reduceIte] at h2
        by_cases hzy : z < y
        · simp [hzy] at h2
        · have hyzeq : y.toNat = z.toNat := by
            have : ¬ y.toNat < z.toNat := hyz; have : ¬ z.toNat < y.toNat := hzy; omega
          have hxz : x < z := by change x.toNat < z.toNat; change x.toNat < y.toNat at hxy; omega
          simp [hxz]
    · simp only [hxy, ↓reduceIte] at h1
      by_cases hyx : y < x
      · simp [hyx] at h1
      · simp only [hyx, ↓reduceIte] at h1
        have hxyeq : x.toNat = y.toNat := by
          have : ¬ x.toNat < y.toNat := hxy; have : ¬ y.toNat < x.toNat := hyx; omega
        by_cases hyz : y < z
        · have hxz : x < z := by
            change x.toNat < z.toNat; change y.toNat < z.toNat at hyz; omega
          simp [hxz]
        · simp only [hyz, ↓reduceIte] at h2
          by_cases hzy : z < y
          · simp [hzy] at h2
          · simp only [hzy, ↓reduceIte] at h2
            have hyzeq : y.toNat = z.toNat := by
              have : ¬ y.toNat < z.toNat := hyz; have : ¬ z.toNat < y.toNat := hzy; omega
            have hxz : ¬ x < z := by change ¬ x.toNat < z.toNat; omega
            have hzx : ¬ z < x := by change ¬ z.toNat < x.toNat; omega
            simp only [hxz, hzx, ↓reduceIte]
            exact lkBytesCmp_trans_lt xs ys zs h1 h2

private theorem lkNameCompCmp_eq_iff (c1 c2 : LkNameComp) :
    lkNameCompCmp c1 c2 = .eq ↔ c1 = c2 := by
  cases c1 <;> cases c2
  · simp only [lkNameCompCmp, compare, compareOfLessAndEq, LkNameComp.num.injEq]
    refine ⟨fun h => ?_, fun h => by subst h; simp⟩
    split at h
    · cases h
    · split at h
      · assumption
      · cases h
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · simp [lkNameCompCmp, lkBytesCmp_eq_iff]

private theorem lkNameCompCmp_swap (c1 c2 : LkNameComp) :
    lkNameCompCmp c1 c2 = (lkNameCompCmp c2 c1).swap := by
  cases c1 with
  | num n1 =>
    cases c2 with
    | num n2 =>
      simp only [lkNameCompCmp, compare, compareOfLessAndEq]
      by_cases h1 : n1 < n2
      · have h2 : ¬ n2 < n1 := by omega
        have h3 : n2 ≠ n1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : n1 = n2
        · subst h2; simp
        · have h3 : n2 < n1 := by omega
          simp [h1, h2, h3]
    | str _ => rfl
  | str s1 =>
    cases c2 with
    | num _ => rfl
    | str s2 => exact lkBytesCmp_swap s1 s2

private theorem lkNameCompCmp_trans_lt (a b c : LkNameComp)
    (h1 : lkNameCompCmp a b = .lt) (h2 : lkNameCompCmp b c = .lt) :
    lkNameCompCmp a c = .lt := by
  cases a with
  | num n1 =>
    cases b with
    | num n2 =>
      cases c with
      | num n3 =>
        simp only [lkNameCompCmp, compare, compareOfLessAndEq] at h1 h2 ⊢
        split at h1
        · split at h2
          · have h13 : n1 < n3 := by omega
            simp [h13]
          · split at h2 <;> cases h2
        · split at h1 <;> cases h1
      | str _ => rfl
    | str _ =>
      cases c with
      | num _ => cases h2
      | str _ => rfl
  | str s1 =>
    cases b with
    | num _ => cases h1
    | str s2 =>
      cases c with
      | num _ => cases h2
      | str s3 => exact lkBytesCmp_trans_lt s1 s2 s3 h1 h2

private theorem lkNameCompListCmp_eq_iff :
    ∀ (xs ys : List LkNameComp), lkNameCompListCmp xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs, y :: ys => by
    unfold lkNameCompListCmp
    cases hc : lkNameCompCmp x y with
    | lt =>
      exact ⟨(fun h => by cases h), fun h => by
        injection h with hxy; subst hxy
        have := (lkNameCompCmp_eq_iff x x).mpr rfl; rw [hc] at this; cases this⟩
    | gt =>
      exact ⟨(fun h => by cases h), fun h => by
        injection h with hxy; subst hxy
        have := (lkNameCompCmp_eq_iff x x).mpr rfl; rw [hc] at this; cases this⟩
    | eq =>
      have hxy := (lkNameCompCmp_eq_iff x y).mp hc
      subst hxy
      rw [lkNameCompListCmp_eq_iff xs ys]
      exact ⟨fun h => congrArg (x :: ·) h, (fun h => by injection h)⟩

private theorem lkNameCompListCmp_swap :
    ∀ (xs ys : List LkNameComp), lkNameCompListCmp xs ys = (lkNameCompListCmp ys xs).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    unfold lkNameCompListCmp
    rw [lkNameCompCmp_swap x y]
    cases lkNameCompCmp y x with
    | lt => rfl
    | gt => rfl
    | eq => exact lkNameCompListCmp_swap xs ys

private theorem lkNameCompListCmp_trans_lt :
    ∀ (xs ys zs : List LkNameComp),
      lkNameCompListCmp xs ys = .lt → lkNameCompListCmp ys zs = .lt →
      lkNameCompListCmp xs zs = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold lkNameCompListCmp at h1 h2 ⊢
    cases hxy : lkNameCompCmp x y with
    | gt => rw [hxy] at h1; cases h1
    | lt =>
      cases hyz : lkNameCompCmp y z with
      | gt => rw [hyz] at h2; cases h2
      | eq =>
        have := (lkNameCompCmp_eq_iff y z).mp hyz; subst this; rw [hxy]
      | lt =>
        rw [lkNameCompCmp_trans_lt x y z hxy hyz]
    | eq =>
      have := (lkNameCompCmp_eq_iff x y).mp hxy; subst this
      rw [hxy] at h1
      cases hyz : lkNameCompCmp x z with
      | gt => rw [hyz] at h2; cases h2
      | lt => rfl
      | eq =>
        rw [hyz] at h2
        exact lkNameCompListCmp_trans_lt xs ys zs h1 h2

private theorem lkNameToComponents_inj :
    ∀ {a b : LkName}, lkNameToComponents a = lkNameToComponents b → a = b
  | .anonymous, .anonymous, _ => rfl
  | .anonymous, .str _ _, h | .anonymous, .num _ _, h => by
    have := congrArg List.length h; simp [lkNameToComponents] at this
  | .str _ _, .anonymous, h | .num _ _, .anonymous, h => by
    have := congrArg List.length h; simp [lkNameToComponents] at this
  | .str pa sa, .str pb sb, h => by
    simp only [lkNameToComponents] at h
    have hp := List.append_inj_left' h rfl
    have hs := List.append_inj_right' h rfl
    injection hs with hs'
    injection hs' with hs''
    rw [lkNameToComponents_inj hp, hs'']
  | .num pa na, .num pb nb, h => by
    simp only [lkNameToComponents] at h
    have hp := List.append_inj_left' h rfl
    have hn := List.append_inj_right' h rfl
    injection hn with hn'
    injection hn' with hn''
    rw [lkNameToComponents_inj hp, hn'']
  | .str _ _, .num _ _, h | .num _ _, .str _ _, h => by
    simp only [lkNameToComponents] at h
    have hne := List.append_inj_right' h rfl
    injection hne with hc
    cases hc

private theorem lkNameLexCmp_eq_iff (a b : LkName) : lkNameLexCmp a b = .eq ↔ a = b := by
  unfold lkNameLexCmp
  rw [lkNameCompListCmp_eq_iff]
  exact ⟨lkNameToComponents_inj, congrArg lkNameToComponents⟩

private theorem lkNameLexCmp_swap (a b : LkName) : lkNameLexCmp a b = (lkNameLexCmp b a).swap :=
  lkNameCompListCmp_swap _ _

private theorem lkNameLexCmp_trans_lt {a b c : LkName}
    (h1 : lkNameLexCmp a b = .lt) (h2 : lkNameLexCmp b c = .lt) : lkNameLexCmp a c = .lt :=
  lkNameCompListCmp_trans_lt _ _ _ h1 h2

private theorem lkLevel_addOffset_getOffset (u : LkLevel) :
    u.getLevelOffset.addOffset u.getOffset = u := by
  induction u with
  | succ v ih => simp only [LkLevel.getLevelOffset, LkLevel.getOffset, LkLevel.addOffset, ih]
  | _ => rfl

private theorem lkLevel_addOffset_add (u : LkLevel) (a b : Nat) :
    (u.addOffset a).addOffset b = u.addOffset (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [LkLevel.addOffset, ih]

private theorem lkLevel_addOffset_base_sum (u : LkLevel) (k : Nat) :
    u.getLevelOffset.addOffset (k + u.getOffset) = u.addOffset k := by
  rw [Nat.add_comm, ← lkLevel_addOffset_add, lkLevel_addOffset_getOffset]

private theorem lkLevel_eq_of_base_offset {u v : LkLevel}
    (hb : u.getLevelOffset = v.getLevelOffset) (ho : u.getOffset = v.getOffset) : u = v := by
  rw [← lkLevel_addOffset_getOffset u, ← lkLevel_addOffset_getOffset v, hb, ho]

private theorem lkLevel_getLevelOffset_sizeOf_le (t : LkLevel) :
    sizeOf t.getLevelOffset ≤ sizeOf t := by
  induction t with
  | succ _ ih => simp [LkLevel.getLevelOffset]; omega
  | _ => simp [LkLevel.getLevelOffset]

private theorem lkLevel_getLevelOffset_ne_succ (t : LkLevel) :
    ∀ x, t.getLevelOffset ≠ .succ x := by
  induction t with
  | succ _ ih => exact ih
  | _ => intro _ h; cases h

private theorem lkLevelNormLtLexCore_irrefl (u : LkLevel) :
    lkLevelNormLtLexCore u u = false := by
  conv => lhs; unfold lkLevelNormLtLexCore
  simp

theorem lkLevelNormLtLex_irrefl (u : LkLevel) : lkLevelNormLtLex u u = false :=
  lkLevelNormLtLexCore_irrefl u

private theorem lkLevelNormLtLexCore_unfold_ne {a b : LkLevel}
    (hne : a.getLevelOffset ≠ b.getLevelOffset) :
    lkLevelNormLtLexCore a b =
      match a.getLevelOffset, b.getLevelOffset with
      | .param na, .param nb => lkNameLexCmp na nb == .lt
      | .mvar na, .mvar nb => lkNameLexCmp na nb == .lt
      | .max a1 a2, .max b1 b2 =>
        if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1
      | .imax a1 a2, .imax b1 b2 =>
        if a1 == b1 then lkLevelNormLtLexCore a2 b2 else lkLevelNormLtLexCore a1 b1
      | bu, bv => decide (lkLevelCtorRank bu < lkLevelCtorRank bv) := by
  conv => lhs; unfold lkLevelNormLtLexCore
  dsimp only; rw [beq_false_of_ne hne]
  cases a.getLevelOffset <;> cases b.getLevelOffset <;> rfl

private theorem lkLevelNormLtLexCore_rank_ne {a b : LkLevel}
    (hrne : lkLevelCtorRank a.getLevelOffset ≠ lkLevelCtorRank b.getLevelOffset) :
    lkLevelNormLtLexCore a b =
      decide (lkLevelCtorRank a.getLevelOffset < lkLevelCtorRank b.getLevelOffset) := by
  have hne : a.getLevelOffset ≠ b.getLevelOffset := fun h => hrne (congrArg lkLevelCtorRank h)
  rw [lkLevelNormLtLexCore_unfold_ne hne]
  cases ha : a.getLevelOffset <;> cases hb : b.getLevelOffset <;>
    simp [ha, hb, lkLevelCtorRank] at hrne ⊢

private theorem lkLevelNormLtLexCore_rank_le {a b : LkLevel}
    (hlt : lkLevelNormLtLexCore a b = true) :
    lkLevelCtorRank a.getLevelOffset ≤ lkLevelCtorRank b.getLevelOffset := by
  by_cases hr : lkLevelCtorRank a.getLevelOffset = lkLevelCtorRank b.getLevelOffset
  · omega
  · rw [lkLevelNormLtLexCore_rank_ne hr] at hlt
    have : lkLevelCtorRank a.getLevelOffset < lkLevelCtorRank b.getLevelOffset := by
      simpa using hlt
    omega

private theorem lkLevelNormLtLexCore_base_congr {u u' v v' : LkLevel}
    (hu : u.getLevelOffset = u'.getLevelOffset) (hv : v.getLevelOffset = v'.getLevelOffset)
    (hne : u.getLevelOffset ≠ v.getLevelOffset) :
    lkLevelNormLtLexCore u v = lkLevelNormLtLexCore u' v' := by
  have hne' : u'.getLevelOffset ≠ v'.getLevelOffset := by rw [← hu, ← hv]; exact hne
  rw [lkLevelNormLtLexCore_unfold_ne hne, lkLevelNormLtLexCore_unfold_ne hne', hu, hv]

private theorem lkLevelNormLtLexCore_asymm_total :
    ∀ n (u v : LkLevel), sizeOf u + sizeOf v ≤ n →
      (lkLevelNormLtLexCore u v = true → lkLevelNormLtLexCore v u = false) ∧
      (u ≠ v → lkLevelNormLtLexCore u v = true ∨ lkLevelNormLtLexCore v u = true)
  | n, u, v, hsz => by
    have ih : ∀ u' v', sizeOf u' + sizeOf v' < sizeOf u + sizeOf v →
        (lkLevelNormLtLexCore u' v' = true → lkLevelNormLtLexCore v' u' = false) ∧
        (u' ≠ v' → lkLevelNormLtLexCore u' v' = true ∨ lkLevelNormLtLexCore v' u' = true) := by
      intro u' v' hlt
      cases n with
      | zero => omega
      | succ n' => exact lkLevelNormLtLexCore_asymm_total n' u' v' (by omega)
    have hlu := lkLevel_getLevelOffset_sizeOf_le u
    have hlv := lkLevel_getLevelOffset_sizeOf_le v
    by_cases hbb : u.getLevelOffset = v.getLevelOffset
    · have h1 : lkLevelNormLtLexCore u v = decide (u.getOffset < v.getOffset) := by
        conv => lhs; unfold lkLevelNormLtLexCore; simp [hbb]
      have h2 : lkLevelNormLtLexCore v u = decide (v.getOffset < u.getOffset) := by
        conv => lhs; unfold lkLevelNormLtLexCore; simp [hbb]
      rw [h1, h2]
      refine ⟨fun hlt => by simp at hlt ⊢; omega, fun hne => ?_⟩
      have hone : u.getOffset ≠ v.getOffset := fun h => hne (lkLevel_eq_of_base_offset hbb h)
      by_cases hlt : u.getOffset < v.getOffset
      · exact Or.inl (by simp [hlt])
      · exact Or.inr (by simp; omega)
    · by_cases hr : lkLevelCtorRank u.getLevelOffset ≠ lkLevelCtorRank v.getLevelOffset
      · rw [lkLevelNormLtLexCore_rank_ne hr, lkLevelNormLtLexCore_rank_ne (Ne.symm hr)]
        refine ⟨fun hlt => by simp at hlt ⊢; omega, fun _ => ?_⟩
        by_cases hlt : lkLevelCtorRank u.getLevelOffset < lkLevelCtorRank v.getLevelOffset
        · exact Or.inl (by simp [hlt])
        · exact Or.inr (by simp; omega)
      · have hreq : lkLevelCtorRank u.getLevelOffset = lkLevelCtorRank v.getLevelOffset :=
          Classical.not_not.mp hr
        rw [lkLevelNormLtLexCore_unfold_ne hbb, lkLevelNormLtLexCore_unfold_ne (Ne.symm hbb)]
        cases hu : u.getLevelOffset <;> cases hv : v.getLevelOffset
        all_goals
          try (rw [hu, hv] at hreq; simp [lkLevelCtorRank] at hreq)
          try (exact absurd hu (lkLevel_getLevelOffset_ne_succ u _))
          try (exact absurd hv (lkLevel_getLevelOffset_ne_succ v _))
        case zero.zero => rw [hu, hv] at hbb; exact absurd rfl hbb
        case max.max a1 a2 b1 b2 =>
          rw [hu] at hlu; rw [hv] at hlv
          simp only [LkLevel.max.sizeOf_spec] at hlu hlv
          by_cases h1 : a1 = b1
          · subst h1
            have h2ne : a2 ≠ b2 := fun h => by rw [hu, hv, h] at hbb; exact hbb rfl
            simp only [beq_self_eq_true, ↓reduceIte]
            have hih := ih a2 b2 (by omega)
            exact ⟨hih.1, fun _ => hih.2 h2ne⟩
          · simp only [beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1),
              Bool.false_eq_true, ↓reduceIte]
            have hih := ih a1 b1 (by omega)
            exact ⟨hih.1, fun _ => hih.2 h1⟩
        case imax.imax a1 a2 b1 b2 =>
          rw [hu] at hlu; rw [hv] at hlv
          simp only [LkLevel.imax.sizeOf_spec] at hlu hlv
          by_cases h1 : a1 = b1
          · subst h1
            have h2ne : a2 ≠ b2 := fun h => by rw [hu, hv, h] at hbb; exact hbb rfl
            simp only [beq_self_eq_true, ↓reduceIte]
            have hih := ih a2 b2 (by omega)
            exact ⟨hih.1, fun _ => hih.2 h2ne⟩
          · simp only [beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1),
              Bool.false_eq_true, ↓reduceIte]
            have hih := ih a1 b1 (by omega)
            exact ⟨hih.1, fun _ => hih.2 h1⟩
        case param.param na nb =>
          dsimp only
          have hnab : na ≠ nb := fun h => by rw [hu, hv, h] at hbb; exact hbb rfl
          refine ⟨fun hlt => ?_, fun _ => ?_⟩
          · simp only [beq_iff_eq] at hlt; rw [lkNameLexCmp_swap, hlt]; rfl
          · cases hc : lkNameLexCmp na nb with
            | eq => exact absurd ((lkNameLexCmp_eq_iff na nb).mp hc) hnab
            | lt => exact Or.inl rfl
            | gt => exact Or.inr (by rw [lkNameLexCmp_swap, hc]; rfl)
        case mvar.mvar na nb =>
          dsimp only
          have hnab : na ≠ nb := fun h => by rw [hu, hv, h] at hbb; exact hbb rfl
          refine ⟨fun hlt => ?_, fun _ => ?_⟩
          · simp only [beq_iff_eq] at hlt; rw [lkNameLexCmp_swap, hlt]; rfl
          · cases hc : lkNameLexCmp na nb with
            | eq => exact absurd ((lkNameLexCmp_eq_iff na nb).mp hc) hnab
            | lt => exact Or.inl rfl
            | gt => exact Or.inr (by rw [lkNameLexCmp_swap, hc]; rfl)

theorem lkLevelNormLtLex_asymm {u v : LkLevel}
    (h : lkLevelNormLtLex u v = true) : lkLevelNormLtLex v u = false :=
  (lkLevelNormLtLexCore_asymm_total (sizeOf u + sizeOf v) u v (Nat.le_refl _)).1 h

theorem lkLevelNormLtLex_total {u v : LkLevel} (hne : u ≠ v) :
    lkLevelNormLtLex u v = true ∨ lkLevelNormLtLex v u = true :=
  (lkLevelNormLtLexCore_asymm_total (sizeOf u + sizeOf v) u v (Nat.le_refl _)).2 hne

private theorem lkLevelNormLtLexCore_trans :
    ∀ n (u v w : LkLevel), sizeOf u + sizeOf v + sizeOf w ≤ n →
      lkLevelNormLtLexCore u v = true → lkLevelNormLtLexCore v w = true →
      lkLevelNormLtLexCore u w = true
  | n, u, v, w, hsz, huv, hvw => by
    have ih : ∀ u' v' w', sizeOf u' + sizeOf v' + sizeOf w' < sizeOf u + sizeOf v + sizeOf w →
        lkLevelNormLtLexCore u' v' = true → lkLevelNormLtLexCore v' w' = true →
        lkLevelNormLtLexCore u' w' = true := by
      intro u' v' w' hlt h1 h2
      cases n with
      | zero => omega
      | succ n' => exact lkLevelNormLtLexCore_trans n' u' v' w' (by omega) h1 h2
    have hlu := lkLevel_getLevelOffset_sizeOf_le u
    have hlv := lkLevel_getLevelOffset_sizeOf_le v
    have hlw := lkLevel_getLevelOffset_sizeOf_le w
    by_cases huvB : u.getLevelOffset = v.getLevelOffset
    · by_cases hvwB : v.getLevelOffset = w.getLevelOffset
      · have huwB : u.getLevelOffset = w.getLevelOffset := huvB.trans hvwB
        have h1 : u.getOffset < v.getOffset := by
          conv at huv => lhs; unfold lkLevelNormLtLexCore
          simpa [huvB] using huv
        have h2 : v.getOffset < w.getOffset := by
          conv at hvw => lhs; unfold lkLevelNormLtLexCore
          simpa [hvwB] using hvw
        conv => lhs; unfold lkLevelNormLtLexCore
        simp [huwB]; omega
      · rw [lkLevelNormLtLexCore_base_congr huvB rfl (huvB.symm ▸ hvwB)]
        exact hvw
    · by_cases hvwB : v.getLevelOffset = w.getLevelOffset
      · rw [lkLevelNormLtLexCore_base_congr rfl hvwB.symm (hvwB ▸ huvB)]
        exact huv
      · have hru := lkLevelNormLtLexCore_rank_le huv
        have hrv := lkLevelNormLtLexCore_rank_le hvw
        by_cases hruw : lkLevelCtorRank u.getLevelOffset < lkLevelCtorRank w.getLevelOffset
        · rw [lkLevelNormLtLexCore_rank_ne (by omega)]; simp [hruw]
        · have hreq1 : lkLevelCtorRank u.getLevelOffset = lkLevelCtorRank v.getLevelOffset := by
            omega
          have hreq2 : lkLevelCtorRank v.getLevelOffset = lkLevelCtorRank w.getLevelOffset := by
            omega
          rw [lkLevelNormLtLexCore_unfold_ne huvB] at huv
          rw [lkLevelNormLtLexCore_unfold_ne hvwB] at hvw
          cases hu : u.getLevelOffset <;> cases hv : v.getLevelOffset <;>
            cases hw : w.getLevelOffset
          all_goals
            try (rw [hu, hv] at hreq1; simp [lkLevelCtorRank] at hreq1)
            try (rw [hv, hw] at hreq2; simp [lkLevelCtorRank] at hreq2)
            try (exact absurd hu (lkLevel_getLevelOffset_ne_succ u _))
          case zero.zero.zero => rw [hu, hv] at huvB; exact absurd rfl huvB
          case max.max.max a1 a2 b1 b2 c1 c2 =>
            rw [hu, hv] at huv; rw [hv, hw] at hvw
            rw [hu] at hlu; rw [hv] at hlv; rw [hw] at hlw
            simp only [LkLevel.max.sizeOf_spec] at hlu hlv hlw
            by_cases hab : a1 = b1
            · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at huv
              by_cases hbc : a1 = c1
              · subst hbc; simp only [beq_self_eq_true, ↓reduceIte] at hvw
                have h2 := ih a2 b2 c2 (by omega) huv hvw
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with _ h2eq; subst h2eq
                  rw [lkLevelNormLtLexCore_irrefl] at h2; cases h2
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]; simp [h2]
              · simp only [beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte] at hvw
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with h1eq _; exact hbc h1eq
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]
                simp [beq_false_of_ne hbc, hvw]
            · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at huv
              by_cases hbc : b1 = c1
              · subst hbc
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with h1eq _; exact hab h1eq
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]
                simp [beq_false_of_ne hab, huv]
              · simp only [beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte] at hvw
                have h1 := ih a1 b1 c1 (by omega) huv hvw
                have hac : a1 ≠ c1 := fun h => by
                  subst h; rw [lkLevelNormLtLexCore_irrefl] at h1; cases h1
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with h1eq _; exact hac h1eq
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]
                simp [beq_false_of_ne hac, h1]
          case imax.imax.imax a1 a2 b1 b2 c1 c2 =>
            rw [hu, hv] at huv; rw [hv, hw] at hvw
            rw [hu] at hlu; rw [hv] at hlv; rw [hw] at hlw
            simp only [LkLevel.imax.sizeOf_spec] at hlu hlv hlw
            by_cases hab : a1 = b1
            · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at huv
              by_cases hbc : a1 = c1
              · subst hbc; simp only [beq_self_eq_true, ↓reduceIte] at hvw
                have h2 := ih a2 b2 c2 (by omega) huv hvw
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with _ h2eq; subst h2eq
                  rw [lkLevelNormLtLexCore_irrefl] at h2; cases h2
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]; simp [h2]
              · simp only [beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte] at hvw
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with h1eq _; exact hbc h1eq
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]
                simp [beq_false_of_ne hbc, hvw]
            · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at huv
              by_cases hbc : b1 = c1
              · subst hbc
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with h1eq _; exact hab h1eq
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]
                simp [beq_false_of_ne hab, huv]
              · simp only [beq_false_of_ne hbc, Bool.false_eq_true, ↓reduceIte] at hvw
                have h1 := ih a1 b1 c1 (by omega) huv hvw
                have hac : a1 ≠ c1 := fun h => by
                  subst h; rw [lkLevelNormLtLexCore_irrefl] at h1; cases h1
                have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
                  rw [hu, hw] at h; injection h with h1eq _; exact hac h1eq
                rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]
                simp [beq_false_of_ne hac, h1]
          case param.param.param na nb nc =>
            rw [hu, hv] at huv; rw [hv, hw] at hvw
            simp only [beq_iff_eq] at huv hvw
            have hlt := lkNameLexCmp_trans_lt huv hvw
            have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
              rw [hu, hw] at h; injection h with heq; subst heq
              rw [lkNameLexCmp_refl] at hlt; cases hlt
            rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]; simp [hlt]
          case mvar.mvar.mvar na nb nc =>
            rw [hu, hv] at huv; rw [hv, hw] at hvw
            simp only [beq_iff_eq] at huv hvw
            have hlt := lkNameLexCmp_trans_lt huv hvw
            have hne : u.getLevelOffset ≠ w.getLevelOffset := fun h => by
              rw [hu, hw] at h; injection h with heq; subst heq
              rw [lkNameLexCmp_refl] at hlt; cases hlt
            rw [lkLevelNormLtLexCore_unfold_ne hne, hu, hw]; simp [hlt]

theorem lkLevelNormLtLex_trans {u v w : LkLevel}
    (h1 : lkLevelNormLtLex u v = true) (h2 : lkLevelNormLtLex v w = true) :
    lkLevelNormLtLex u w = true :=
  lkLevelNormLtLexCore_trans (sizeOf u + sizeOf v + sizeOf w) u v w (Nat.le_refl _) h1 h2

private theorem lkLevelNormLtLex_zero_lt {u v : LkLevel}
    (hu : u.getLevelOffset = .zero) (hv : v.getLevelOffset ≠ .zero) :
    lkLevelNormLtLex u v = true := by
  unfold lkLevelNormLtLex
  rw [lkLevelNormLtLexCore_unfold_ne (by rw [hu]; exact hv.symm), hu]
  cases hvb : v.getLevelOffset with
  | zero => exact absurd hvb hv
  | succ _ => exact absurd hvb (lkLevel_getLevelOffset_ne_succ v _)
  | param _ | mvar _ | max _ _ | imax _ _ => simp [lkLevelCtorRank]

private theorem lkLevelNormLtLex_eq_base {u v : LkLevel}
    (hb : u.getLevelOffset = v.getLevelOffset) :
    lkLevelNormLtLex u v = decide (u.getOffset < v.getOffset) := by
  unfold lkLevelNormLtLex lkLevelNormLtLexCore
  simp [hb]

/-! ## 3. Insertion Sort, Subsumption, & Dedup-Fold Equivalence -/

private def LkSorted (xs : List LkLevel) : Prop :=
  xs.Pairwise (fun a b => lkLevelNormLtLex b a = false)

private theorem lkInsertSortedLex_mem {x y : LkLevel} {xs : List LkLevel} :
    y ∈ lkInsertSortedLex x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [lkInsertSortedLex]
  | cons z zs ih =>
    unfold lkInsertSortedLex
    split
    · simp
    · simp only [List.mem_cons, ih]
      exact or_left_comm

private theorem lkInsertSortedLex_sorted {x : LkLevel} {xs : List LkLevel}
    (hs : LkSorted xs) : LkSorted (lkInsertSortedLex x xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rw [LkSorted, List.pairwise_cons] at hs
    unfold lkInsertSortedLex
    split
    · rename_i hlt
      rw [LkSorted, List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hs⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact lkLevelNormLtLex_asymm hlt
      · by_cases hzx : lkLevelNormLtLex z x = true
        · have hzyt := lkLevelNormLtLex_trans hzx hlt
          rw [hs.1 z hzy] at hzyt; cases hzyt
        · exact Bool.eq_false_iff.mpr hzx
    · rename_i hge
      have hgef : lkLevelNormLtLex x y = false := Bool.eq_false_iff.mpr hge
      rw [LkSorted, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hs.2⟩
      rcases lkInsertSortedLex_mem.mp hz with rfl | hzy
      · exact hgef
      · exact hs.1 z hzy

private theorem lkSortLevelsLex_sorted (xs : List LkLevel) : LkSorted (lkSortLevelsLex xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons _ _ ih => exact lkInsertSortedLex_sorted ih

private theorem lkInsertSortedLex_comm (x y : LkLevel) (zs : List LkLevel) :
    lkInsertSortedLex x (lkInsertSortedLex y zs) =
      lkInsertSortedLex y (lkInsertSortedLex x zs) := by
  induction zs with
  | nil =>
    by_cases hxy : x = y
    · subst hxy; rfl
    · rcases lkLevelNormLtLex_total hxy with hlt | hgt
      · simp only [lkInsertSortedLex, hlt, lkLevelNormLtLex_asymm hlt,
          ↓reduceIte, Bool.false_eq_true]
      · simp only [lkInsertSortedLex, hgt, lkLevelNormLtLex_asymm hgt,
          ↓reduceIte, Bool.false_eq_true]
  | cons z zs ih =>
    unfold lkInsertSortedLex
    by_cases hxz : lkLevelNormLtLex x z = true
    · by_cases hyz : lkLevelNormLtLex y z = true
      · simp only [hxz, hyz, ↓reduceIte, lkInsertSortedLex]
        by_cases hxy : x = y
        · subst hxy; rfl
        · rcases lkLevelNormLtLex_total hxy with hlt | hgt
          · simp only [hlt, lkLevelNormLtLex_asymm hlt, ↓reduceIte, Bool.false_eq_true]
          · simp only [hgt, lkLevelNormLtLex_asymm hgt, ↓reduceIte, Bool.false_eq_true]
      · have hyzf : lkLevelNormLtLex y z = false := Bool.eq_false_iff.mpr hyz
        have hxy : lkLevelNormLtLex x y = true := by
          by_cases heq : y = z
          · subst heq; exact hxz
          · rcases lkLevelNormLtLex_total heq with h1 | h2
            · rw [hyzf] at h1; cases h1
            · exact lkLevelNormLtLex_trans hxz h2
        simp [hxz, hyzf, lkLevelNormLtLex_asymm hxy, lkInsertSortedLex]
    · have hxzf : lkLevelNormLtLex x z = false := Bool.eq_false_iff.mpr hxz
      by_cases hyz : lkLevelNormLtLex y z = true
      · have hyx : lkLevelNormLtLex y x = true := by
          by_cases heq : x = z
          · subst heq; exact hyz
          · rcases lkLevelNormLtLex_total heq with h1 | h2
            · rw [hxzf] at h1; cases h1
            · exact lkLevelNormLtLex_trans hyz h2
        simp [hxzf, hyz, lkLevelNormLtLex_asymm hyx, lkInsertSortedLex]
      · have hyzf : lkLevelNormLtLex y z = false := Bool.eq_false_iff.mpr hyz
        simp [hxzf, hyzf, lkInsertSortedLex, ih]

private theorem lkSortLevelsLex_append_singleton (xs : List LkLevel) (x : LkLevel) :
    lkSortLevelsLex (xs ++ [x]) = lkInsertSortedLex x (lkSortLevelsLex xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, lkSortLevelsLex, ih]
    exact lkInsertSortedLex_comm y x (lkSortLevelsLex ys)

private theorem lkInsertSortedLex_eq_split (x : LkLevel) :
    ∀ (pref suff : List LkLevel),
      (∀ y ∈ pref, lkLevelNormLtLex x y = false) →
      (∀ y ∈ suff, lkLevelNormLtLex x y = true) →
      lkInsertSortedLex x (pref ++ suff) = pref ++ x :: suff
  | [], [], _, _ => rfl
  | [], s :: ss, _, hsuff => by
    simp [lkInsertSortedLex, hsuff s List.mem_cons_self]
  | p :: ps, suff, hpref, hsuff => by
    simp only [List.cons_append, lkInsertSortedLex, hpref p List.mem_cons_self,
      Bool.false_eq_true, ↓reduceIte]
    exact congrArg (p :: ·)
      (lkInsertSortedLex_eq_split x ps suff
        (fun y hy => hpref y (List.mem_cons_of_mem _ hy)) hsuff)

private theorem lkSorted_le_of_last {pref : List LkLevel} {last x : LkLevel}
    (hs : LkSorted (pref ++ [last])) (hx : lkLevelNormLtLex x last = false) :
    ∀ y ∈ pref ++ [last], lkLevelNormLtLex x y = false := by
  intro y hy
  rcases List.mem_append.mp hy with h1 | h2
  · have hly : lkLevelNormLtLex last y = false := by
      rw [LkSorted, List.pairwise_append] at hs
      exact hs.2.2 y h1 last (List.mem_singleton_self last)
    by_cases hxy : lkLevelNormLtLex x y = true
    · by_cases hxl : x = last
      · subst hxl; rw [hly] at hxy; cases hxy
      · rcases lkLevelNormLtLex_total hxl with hlt | hgt
        · rw [hx] at hlt; cases hlt
        · have := lkLevelNormLtLex_trans hgt hxy
          rw [hly] at this; cases this
    · exact Bool.eq_false_iff.mpr hxy
  · simp at h2; subst h2; exact hx

private theorem lkDedupMaxArgs_zero_prefix :
    ∀ (zs : List LkLevel) (zLast : LkLevel) (rest : List LkLevel),
      (∀ a ∈ zs, a.getLevelOffset = .zero) →
      zLast.getLevelOffset = .zero →
      (∀ b ∈ rest, b.getLevelOffset ≠ .zero) →
      lkDedupMaxArgs (zs ++ zLast :: rest) = zLast :: lkDedupMaxArgs rest
  | [], zLast, [], _, _, _ => rfl
  | [], zLast, r :: rs, _, hz, hrest => by
    have hne : zLast.getLevelOffset ≠ r.getLevelOffset := by
      rw [hz]; exact (hrest r List.mem_cons_self).symm
    simp [lkDedupMaxArgs, beq_false_of_ne hne]
  | z :: zs, zLast, rest, hzs, hz, hrest => by
    have hza : z.getLevelOffset = .zero := hzs z List.mem_cons_self
    cases zs with
    | nil =>
      simp only [List.nil_append, List.cons_append, lkDedupMaxArgs, hza, hz,
        beq_self_eq_true, ↓reduceIte]
      exact lkDedupMaxArgs_zero_prefix [] zLast rest (fun _ h => by simp at h) hz hrest
    | cons z2 zs' =>
      have hz2 : z2.getLevelOffset = .zero :=
        hzs z2 (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.cons_append, lkDedupMaxArgs, hza, hz2, beq_self_eq_true, ↓reduceIte]
      exact lkDedupMaxArgs_zero_prefix (z2 :: zs') zLast rest
        (fun a ha => hzs a (List.mem_cons_of_mem _ ha)) hz hrest

private theorem lkDedupMaxArgs_any_offset_ge :
    ∀ (xs : List LkLevel) (k : Nat), LkSorted xs →
      (lkDedupMaxArgs xs).any (fun y => decide (y.getOffset ≥ k)) =
        xs.any (fun y => decide (y.getOffset ≥ k))
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: rest, k, hs => by
    have hs2 : LkSorted (y :: rest) := (List.pairwise_cons.mp hs).2
    have hyx : lkLevelNormLtLex y x = false :=
      (List.pairwise_cons.mp hs).1 y List.mem_cons_self
    unfold lkDedupMaxArgs
    by_cases hbb : x.getLevelOffset = y.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte]
      rw [lkDedupMaxArgs_any_offset_ge (y :: rest) k hs2]
      rw [lkLevelNormLtLex_eq_base hbb.symm] at hyx
      have hle : x.getOffset ≤ y.getOffset := by simp at hyx; omega
      simp only [List.any_cons]
      by_cases hxk : k ≤ x.getOffset
      · have hyk : k ≤ y.getOffset := Nat.le_trans hxk hle
        simp [hxk, hyk]
      · simp [hxk]
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte, List.any_cons]
      rw [lkDedupMaxArgs_any_offset_ge (y :: rest) k hs2]; rfl

private theorem lkDedupMaxArgs_head_base :
    ∀ (x : LkLevel) (xs : List LkLevel),
      ∃ h tl, lkDedupMaxArgs (x :: xs) = h :: tl ∧ h.getLevelOffset = x.getLevelOffset
  | x, [] => ⟨x, [], rfl, rfl⟩
  | x, y :: rest => by
    unfold lkDedupMaxArgs
    by_cases hbb : x.getLevelOffset = y.getLevelOffset
    · simp only [hbb, beq_self_eq_true, ↓reduceIte]
      obtain ⟨h, tl, heq, hbase⟩ := lkDedupMaxArgs_head_base y rest
      exact ⟨h, tl, heq, hbase⟩
    · simp only [beq_false_of_ne hbb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨x, lkDedupMaxArgs (y :: rest), rfl, rfl⟩

private theorem lkSorted_drop {xs : List LkLevel} (hs : LkSorted xs) (k : Nat) :
    LkSorted (xs.drop k) := by
  have h := List.take_append_drop k xs
  rw [← h, LkSorted, List.pairwise_append] at hs
  exact hs.2.1

private theorem lkSorted_nonZero_from {ys : List LkLevel} {fn : Nat}
    (hs : LkSorted ys) (hfn : fn < ys.length) (hne : ys[fn].getLevelOffset ≠ .zero) :
    ∀ y ∈ ys.drop fn, y.getLevelOffset ≠ .zero := by
  have hs' := lkSorted_drop hs fn
  rw [List.drop_eq_getElem_cons hfn, LkSorted, List.pairwise_cons] at hs'
  intro y hy
  rw [List.drop_eq_getElem_cons hfn, List.mem_cons] at hy
  rcases hy with rfl | hy'
  · exact hne
  · intro hz
    have hlt := lkLevelNormLtLex_zero_lt hz hne
    rw [hs'.1 y hy'] at hlt; cases hlt

private theorem lkDropSubsumed_eq_dedup_drop {ys : List LkLevel} {fn : Nat} {subsumed : Bool}
    (hs : LkSorted ys) (hfnLe : fn ≤ ys.length)
    (hzeros : ∀ k (hk : k < fn), (ys[k]'(by omega)).getLevelOffset = .zero)
    (hfirstNon : ∀ (h : fn < ys.length), ys[fn].getLevelOffset ≠ .zero)
    (hsub : subsumed =
      if hpos : 0 < fn then
        (ys.drop fn).any (fun y => decide (y.getOffset ≥ (ys[fn - 1]'(by omega)).getOffset))
      else false) :
    let start := if subsumed then fn else if 0 < fn then fn - 1 else 0
    lkDropSubsumedExplicit (lkDedupMaxArgs ys) = lkDedupMaxArgs (ys.drop start) ∧
    (start + 1 < ys.length → ∀ k, start ≤ k → ∀ (hk2 : k < ys.length), ys[k] ≠ .zero) := by
  dsimp only
  by_cases hfn0 : fn = 0
  · subst hfn0
    have hsubF : subsumed = false := by simpa using hsub
    subst hsubF; simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl, List.drop_zero]
    cases ys with
    | nil => exact ⟨rfl, fun h => by simp at h⟩
    | cons y rest =>
      have hyne : y.getLevelOffset ≠ .zero := hfirstNon (Nat.zero_lt_succ _)
      obtain ⟨h, tl, hdd, hhb⟩ := lkDedupMaxArgs_head_base y rest
      have hne0 : (h.getLevelOffset == .zero) = false := beq_false_of_ne (hhb.symm ▸ hyne)
      refine ⟨by rw [hdd]; simp [lkDropSubsumedExplicit, hne0], fun _ k _ hk2 => ?_⟩
      have hall := lkSorted_nonZero_from hs (Nat.zero_lt_succ _) hyne
      have hmem : (y :: rest)[k] ∈ (y :: rest).drop 0 := by simp [List.getElem_mem]
      intro hz; exact hall _ hmem (by rw [hz]; rfl)
  · have hpos : 0 < fn := Nat.pos_of_ne_zero hfn0
    have hfn1Lt : fn - 1 < ys.length := by omega
    let zLast := ys[fn - 1]'hfn1Lt
    have hzLast : zLast.getLevelOffset = .zero := hzeros (fn - 1) (by omega)
    have hrestNZ : ∀ b ∈ ys.drop fn, b.getLevelOffset ≠ .zero := by
      by_cases hlt : fn < ys.length
      · exact lkSorted_nonZero_from hs hlt (hfirstNon hlt)
      · rw [List.drop_eq_nil_of_le (by omega)]; intro _ h; simp at h
    have hsplit : ys = ys.take (fn - 1) ++ zLast :: ys.drop fn := by
      have h1 := (List.take_append_drop (fn - 1) ys).symm
      rw [List.drop_eq_getElem_cons hfn1Lt, show fn - 1 + 1 = fn by omega] at h1
      exact h1
    have hzs : ∀ a ∈ ys.take (fn - 1), a.getLevelOffset = .zero := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have hk1 : k < fn - 1 := by rw [List.length_take] at hk; omega
      rw [List.getElem_take]; exact hzeros k (by omega)
    have hddAll : lkDedupMaxArgs ys = zLast :: lkDedupMaxArgs (ys.drop fn) := by
      conv => lhs; rw [hsplit]
      exact lkDedupMaxArgs_zero_prefix (ys.take (fn - 1)) zLast (ys.drop fn) hzs hzLast hrestNZ
    have hany : (lkDedupMaxArgs (ys.drop fn)).any
          (fun y => decide (y.getOffset ≥ zLast.getOffset)) =
        (ys.drop fn).any (fun y => decide (y.getOffset ≥ zLast.getOffset)) :=
      lkDedupMaxArgs_any_offset_ge (ys.drop fn) zLast.getOffset (lkSorted_drop hs fn)
    have hsubEq : subsumed =
        (ys.drop fn).any (fun y => decide (y.getOffset ≥ zLast.getOffset)) := by
      simpa [hpos, zLast] using hsub
    cases hsb : subsumed with
    | true =>
      simp only [↓reduceIte]
      have hanyT : (lkDedupMaxArgs (ys.drop fn)).any
          (fun y => decide (y.getOffset ≥ zLast.getOffset)) = true := by
        rw [hany, ← hsubEq, hsb]
      refine ⟨by rw [hddAll]; simp [lkDropSubsumedExplicit, hzLast, hanyT], fun _ k hk1 hk2 => ?_⟩
      have hmem : ys[k] ∈ ys.drop fn := by
        have hk' : k - fn < (ys.drop fn).length := by rw [List.length_drop]; omega
        have heq : (ys.drop fn)[k - fn]'hk' = ys[k]'hk2 := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← heq]; exact List.getElem_mem hk'
      intro hz; exact hrestNZ _ hmem (by rw [hz]; rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hpos]
      have hanyF : (lkDedupMaxArgs (ys.drop fn)).any
          (fun y => decide (y.getOffset ≥ zLast.getOffset)) = false := by
        rw [hany, ← hsubEq, hsb]
      have hdrop1 : ys.drop (fn - 1) = zLast :: ys.drop fn := by
        rw [List.drop_eq_getElem_cons hfn1Lt, show fn - 1 + 1 = fn by omega]
      have hdd1 : lkDedupMaxArgs (ys.drop (fn - 1)) = zLast :: lkDedupMaxArgs (ys.drop fn) := by
        rw [hdrop1]
        exact lkDedupMaxArgs_zero_prefix [] zLast (ys.drop fn) (fun _ h => by simp at h) hzLast
          hrestNZ
      refine ⟨by rw [hddAll, hdd1]; simp [lkDropSubsumedExplicit, hzLast, hanyF],
        fun hgt k hk1 hk2 => ?_⟩
      by_cases hkf : fn ≤ k
      · have hmem : ys[k] ∈ ys.drop fn := by
          have hk' : k - fn < (ys.drop fn).length := by rw [List.length_drop]; omega
          have heq : (ys.drop fn)[k - fn]'hk' = ys[k]'hk2 := by
            rw [List.getElem_drop]; congr 1; omega
          rw [← heq]; exact List.getElem_mem hk'
        intro hz; exact hrestNZ _ hmem (by rw [hz]; rfl)
      · have hkeq : k = fn - 1 := by omega
        subst hkeq
        have hfnLt : fn < ys.length := by omega
        have hmem : ys[fn] ∈ ys.drop fn := by
          have hk' : 0 < (ys.drop fn).length := by rw [List.length_drop]; omega
          have heq : (ys.drop fn)[0]'hk' = ys[fn]'hfnLt := by rw [List.getElem_drop]; simp
          rw [← heq]; exact List.getElem_mem hk'
        have hnotge : ¬ ys[fn].getOffset ≥ zLast.getOffset := by
          have hfa : (ys.drop fn).any (fun y => decide (y.getOffset ≥ zLast.getOffset)) = false :=
            hsubEq.symm.trans hsb
          have := List.any_eq_false.mp hfa ys[fn] hmem
          simpa using this
        intro hz
        have hzo : zLast.getOffset = 0 := by change (ys[fn - 1]).getOffset = 0; rw [hz]; rfl
        omega

private def lkOptMax : Option LkLevel → LkLevel → LkLevel
  | none, t => t
  | some a, t => .max a t

private def lkFoldOpt : Option LkLevel → List LkLevel → LkLevel
  | none, xs => lkMkNaryMax xs
  | some a, xs => xs.foldl LkLevel.max a

private theorem lkFoldOpt_singleton (acc : Option LkLevel) (t : LkLevel) :
    lkFoldOpt acc [t] = lkOptMax acc t := by
  cases acc <;> rfl

private theorem lkFoldOpt_cons_ne_nil (acc : Option LkLevel) (t : LkLevel) {xs : List LkLevel}
    (_hne : xs ≠ []) :
    lkFoldOpt acc (t :: xs) = lkFoldOpt (some (lkOptMax acc t)) xs := by
  cases acc <;> rfl

private theorem lkLevel_addOffset_ne_zero {u : LkLevel} (h : u ≠ .zero) (k : Nat) :
    u.addOffset k ≠ .zero := by
  cases k with
  | zero => exact h
  | succ _ => intro hc; cases hc

/-! ## 4. Word-Array Step Helpers & `lkLevelFinishMaxSpec` -/

private theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => by rw [hb] at h; cases h⟩

private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨(fun h => by rw [hb] at h; cases h), fun _ => hq⟩

private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬ P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩

private theorem jnz_np {P A B : Prop} (hp : ¬ P) (hb : B) : (P → A) ∧ (¬ P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem jnz_ne_t {α : Type} {a b : α} {A B : Prop} (h : a ≠ b) (ha : A) :
    (¬ a = b → A) ∧ (a = b → B) := ⟨fun _ => ha, fun heq => absurd heq h⟩

private theorem jnz_ne_f {α : Type} {a b : α} {A B : Prop} (h : a = b) (hb : B) :
    (¬ a = b → A) ∧ (a = b → B) := ⟨fun hn => absurd h hn, fun _ => hb⟩

private theorem bv64_ult_t {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true := by
  unfold BitVec.ult; simp [h]

private theorem bv64_ult_f {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by
  unfold BitVec.ult; simp [h]

private theorem bv64_ule_t {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a.ule b = true := by
  unfold BitVec.ule; simp [h]

private theorem bv64_ule_f {a b : BitVec 64} (h : ¬ a.toNat ≤ b.toNat) : a.ule b = false := by
  unfold BitVec.ule; simp [h]

private theorem bv64_add1 {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_sub1 {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ a.toNat; omega)),
    show (1#64 : BitVec 64).toNat = 1 from rfl]

private theorem load_word_step {base idx : BitVec 64} {ws : List (BitVec 64)}
    {A B : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 → Prop}
    (hk : idx.toNat < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (A ⋆ bytes base (bytes64 ws) ⋆ B) m)
    (hQ : Q (ws[idx.toNat]'hk)) :
    ∃ x, loadVal m i64 (base + idx * 8#64) = some x ∧ Q x := by
  have hm0 : (bytes base (bytes64 ws ++ []) ⋆ (A ⋆ B)) m := by
    rw [List.append_nil]; fperm hm
  have hsp := bytes64_split_word (tail := []) hk (by simpa using hfit) hm0
  have hsp' : (cell64 (base + BitVec.ofNat 64 (8 * idx.toNat)) (ws[idx.toNat]'hk) ⋆
      (bytes base (bytes64 (ws.take idx.toNat)) ⋆
        bytes (base + BitVec.ofNat 64 (8 * (idx.toNat + 1)))
          (bytes64 (ws.drop (idx.toNat + 1)) ++ []) ⋆ (A ⋆ B))) m := by fperm hsp
  have haddr : base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    change base + idx * (8 : BitVec 64) = _
    rw [bv64_mul8_eq idx (by omega)]
  exact load_cell64_step (base + BitVec.ofNat 64 (8 * idx.toNat)) hsp' haddr hQ

private theorem store_word_step {base idx v : BitVec 64} {ws : List (BitVec 64)}
    {A B : Mem 64 → Prop} {m : Mem 64} {Q : Mem 64 → Prop}
    (hk : idx.toNat < ws.length) (hfit : 8 * ws.length < 2 ^ 64)
    (hm : (A ⋆ bytes base (bytes64 ws) ⋆ B) m)
    (hQ : ∀ m', (A ⋆ bytes base (bytes64 (ws.set idx.toNat v)) ⋆ B) m' → Q m') :
    storeOk m i64 (base + idx * 8#64) ∧ Q (storeMem m i64 (base + idx * 8#64) v) := by
  have hm0 : (bytes base (bytes64 ws ++ []) ⋆ (A ⋆ B)) m := by
    rw [List.append_nil]; fperm hm
  have hsp := bytes64_split_word (tail := []) hk (by simpa using hfit) hm0
  have hsp' : (cell64 (base + BitVec.ofNat 64 (8 * idx.toNat)) (ws[idx.toNat]'hk) ⋆
      (bytes base (bytes64 (ws.take idx.toNat)) ⋆
        bytes (base + BitVec.ofNat 64 (8 * (idx.toNat + 1)))
          (bytes64 (ws.drop (idx.toNat + 1)) ++ []) ⋆ (A ⋆ B))) m := by fperm hsp
  have haddr : base + idx * 8#64 = base + BitVec.ofNat 64 (8 * idx.toNat) := by
    change base + idx * (8 : BitVec 64) = _
    rw [bv64_mul8_eq idx (by omega)]
  refine store_cell64_step (base + BitVec.ofNat 64 (8 * idx.toNat)) v hsp' haddr fun m' hm' => ?_
  have hm1 := bytes64_merge_word (base := base) (ws := ws) (tail := []) (v := v) (F := A ⋆ B)
    hk (by simpa using hfit) (by fperm hm')
  rw [List.append_nil] at hm1
  exact hQ m' (by fperm hm1)

private theorem sep_assoc3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by fperm h

private theorem sep_unassoc3 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by fperm h

private theorem list_set_middle {α : Type} (l : List α) (x y : α) (r : List α) :
    (l ++ x :: r).set l.length y = l ++ y :: r := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

private theorem list_perm_split_insert {α : Type} (pL pR s : List α) (k : α) :
    (pL ++ k :: pR ++ s).Perm (pL ++ pR ++ k :: s) := by
  have h1 : (k :: pR).Perm (pR ++ [k]) := (List.perm_append_singleton k pR).symm
  have h2 : (pL ++ (k :: pR) ++ s).Perm (pL ++ (pR ++ [k]) ++ s) :=
    (h1.append_left pL).append_right s
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

private theorem lkSortLevelsLex_take_step {lvls : List LkLevel} {i : Nat}
    (hi : i < lvls.length) :
    lkSortLevelsLex (lvls.take (i + 1)) =
      lkInsertSortedLex lvls[i] (lkSortLevelsLex (lvls.take i)) := by
  rw [List.take_succ_eq_append_getElem hi, lkSortLevelsLex_append_singleton]

private theorem lkLevel_take1_sort (lvls : List LkLevel) :
    lkSortLevelsLex (lvls.take 1) ++ lvls.drop 1 = lvls := by
  cases lvls with
  | nil => rfl
  | cons x xs => rfl

/-- FrameCalc WP specification of `Core/Level.lean:lk_level_finish_max`. Preserves the in-place
`lvls` pointer array footprint `bytes lvlsPtr (bytes64 ptrs')` with `ptrs'.Perm ptrs` and
element-wise realization on both success (`r ≠ 0`) and OOM (`r = 0`). -/
@[expose] def lkLevelFinishMaxSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, pool, lvlsPtr, n, extraK, ()) m Q _ =>
    ∃ (σ : Type) (W : LkBaseWorld rt pool σ) (_ : LkLevelWorldOps W) (_ : LkLevelNormLtOk W)
      (s : σ) (ext : AllocMap) (lvls : List LkLevel) (ptrs : List (BitVec 64))
      (F : Mem 64 → Prop),
      ptrs.length = n.toNat ∧
      8 * ptrs.length < 2 ^ 64 ∧
      (∀ u ∈ lvls, extraK.toNat + u.getOffset < 2 ^ 64) ∧
      LkLevelListReal W s lvls ptrs ∧
      (W.Inv s ext ⋆ bytes lvlsPtr (bytes64 ptrs) ⋆ F) m ∧
      ∀ r s' ptrs' m',
        W.Step s s' →
        ptrs'.length = ptrs.length →
        ptrs'.Perm ptrs →
        (∃ lvls', lvls'.Perm lvls ∧ LkLevelListReal W s' lvls' ptrs') →
        (W.Inv s' ext ⋆ bytes lvlsPtr (bytes64 ptrs') ⋆ F) m' →
        (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkFinishMaxLex lvls extraK.toNat) r)) →
        Q (r, ()) m'

/-! ## 5. Modular Sub-Expression Selectors & WP Proof of `lk_level_finish_max` -/

private def fmKLet {ts : List Ty} (v : Tup Val ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := s) _ k => if h : s = ts then k (h ▸ v) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())

private def fmKJnzE : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ f => f
  | _ => .ret (.imm 0, ())

private def fmKGrpB0 {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())

private def fmPostSortExpr (rt pool lvlsPtr n extraK : BitVec 64) : Expr Val Cont [i64] :=
  lk_level_finish_max_body Val Cont (rt, pool, lvlsPtr, n, extraK, ())
  |> fmKGrpB0 (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> fmKLet (ts := [Ty.bool]) (false, ())
  |> fmKJnzE

private def fmDedupExpr (rt pool lvlsPtr n extraK start : BitVec 64) : Expr Val Cont [i64] :=
  fmPostSortExpr rt pool lvlsPtr n extraK
  |> fmKGrpB0 (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> fmKGrpB0 (ts := []) (fun _ _ => True) ()
  |> fmKGrpB0 (ts := [i32]) (fun _ _ => True) (0#32, ())
  |> fmKGrpB0 (ts := [i64]) (fun _ _ => True) (start, ())

private theorem lk_level_finish_max_dedup_wp {Γ : Env}
    {rt pool lvlsPtr n extraK start : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    (ops : LkLevelWorldOps W) {s0 : σ} {ext : AllocMap} {lvls ys : List LkLevel}
    {ptrsS : List (BitVec 64)} {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec)
    (hllen0 : lvls.length = n.toNat) (hysEq : ys = lkSortLevelsLex lvls)
    (hysLen : ys.length = n.toNat) (hptrsSLen : ptrsS.length = n.toNat)
    (hfitS : 8 * ptrsS.length < 2 ^ 64)
    (hysOff : ∀ u ∈ ys, extraK.toNat + u.getOffset < 2 ^ 64)
    (hysRealAt : ∀ k (hk : k < n.toNat), W.RealL s0 (ys[k]'(by omega)) (ptrsS[k]'(by omega)))
    (hdropEq : lkDropSubsumedExplicit (lkDedupMaxArgs ys) = lkDedupMaxArgs (ys.drop start.toNat))
    (hdropNz : start.toNat + 1 < ys.length →
      ∀ k, start.toNat ≤ k → ∀ (hk : k < ys.length), ys[k] ≠ .zero)
    (hgeZero : n.toNat ≤ start.toNat → n.toNat = 0)
    (hm1 : (W.Inv s0 ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m1)
    (hFinishQ : ∀ r s' m', W.Step s0 s' →
      (W.Inv s' ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkFinishMaxLex lvls extraK.toNat) r)) →
      Q (r, ()) m') :
    wp Γ Q X (fmDedupExpr rt pool lvlsPtr n extraK start) m1 := by
  dsimp only [fmDedupExpr, fmPostSortExpr, fmKGrpB0, fmKLet, fmKJnzE,
    lk_level_finish_max_body, Blocks.get, ↓reduceDIte]
  by_cases hstGe : n.toNat ≤ start.toNat
  · have hn0 : n.toNat = 0 := hgeZero hstGe
    have hlvlsNil : lvls = [] := List.eq_nil_of_length_eq_zero (by omega)
    fsimp [wpU]; refine jnz_t (bv64_ule_t hstGe) ?_
    refine wpCall hAddOff ⟨pool, σ, W, ops, s0, ext, .zero,
      bytes lvlsPtr (bytes64 ptrsS) ⋆ F, sep_assoc3 hm1, ops.level_zero_ok s0,
      fun r s' m' hst hm' hr => ?_⟩
    exact hFinishQ r s' m' hst (sep_unassoc3 hm') (by
      dsimp only [Arg.val] at hr; simpa [hlvlsNil, lkFinishMaxLex_nil] using hr)
  · have hstLt : start.toNat < n.toNat := by omega
    have hst1 := bv64_add1 (a := start) (by omega)
    have hlvlsNe : lvls ≠ [] := fun h => by subst h; simp at hllen0; omega
    have hstartOff : extraK.toNat + (ys[start.toNat]'(by omega)).getOffset < 2 ^ 64 :=
      hysOff _ (List.getElem_mem (by omega))
    fsimp [wpU]; refine jnz_f (bv64_ule_f hstGe) ?_
    refine load_word_step (idx := start) (by omega) hfitS hm1 ?_
    refine wpCall hGLOff <| ops.level_get_level_offset_ok (hysRealAt start.toNat hstLt)
      (sep_assoc3 hm1) fun prev0 hprev0 => ?_
    refine load_word_step (idx := start) (by omega) hfitS hm1 ?_
    refine wpCall hGOff <| ops.level_get_offset_ok (hysRealAt start.toNat hstLt)
      (sep_assoc3 hm1) (by omega) ?_
    refine wp_while_record (ts := [i64, i64, i64, i64])
      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkLevel × Option LkLevel × σ)
      (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
      (fun st => n.toNat - st.2.2.2.1.toNat)
      (fun st =>
        let (prev, prevK, res, idx, prevLvl, accOpt, s) := st
        start.toNat + 1 ≤ idx.toNat ∧ idx.toNat ≤ n.toNat ∧ W.Step s0 s ∧
        prevLvl ∈ ys ∧ (start.toNat + 1 < n.toNat → prevLvl ≠ .zero) ∧
        W.RealL s prevLvl.getLevelOffset prev ∧ prevK = BitVec.ofNat 64 prevLvl.getOffset ∧
        (match accOpt with | none => res = 1#64 | some a => a ≠ .zero ∧ W.RealL s a res) ∧
        lkFoldOpt accOpt
          ((lkDedupMaxArgs (prevLvl :: ys.drop idx.toNat)).map
            (fun x => x.addOffset extraK.toNat)) =
          lkFinishMaxLex lvls extraK.toNat)
      (fun st => W.Inv st.2.2.2.2.2.2 ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) emp
      (fun _ hL4 => hL4 (prev0, BitVec.ofNat 64 (ys[start.toNat]'(by omega)).getOffset,
          1#64, start + 1#64, ys[start.toNat]'(by omega), none, s0) m1
        ⟨by rw [hst1]; exact Nat.le_refl _, by rw [hst1]; omega, W.step_refl s0,
          List.getElem_mem (by omega),
          fun hgt => hdropNz (by omega) start.toNat (Nat.le_refl _) (by omega), hprev0, rfl, rfl,
          by
            dsimp only [lkFoldOpt]
            rw [hst1, ← List.drop_eq_getElem_cons (by omega), ← hdropEq, hysEq,
              ← lkFinishMaxLex_eq_of_ne_nil hlvlsNe]⟩
        (by rw [sep_emp]; exact hm1))
      fun _ ⟨prev, prevK, res, idx, prevLvl, accOpt, s⟩ m2
        ⟨hidxGe, hidxLe, hstS, hprevMem, hprevNz, hprevReal, hprevKEq, hresInv, hfoldInv⟩
        hm2 ih4 => ?_
    rw [sep_emp] at hm2; dsimp only at hm2; dsimp only [Blocks.get] at ⊢
    have hprevOff : extraK.toNat + prevLvl.getOffset < 2 ^ 64 := hysOff prevLvl hprevMem
    have htotK : (extraK + prevK).toNat = extraK.toNat + prevLvl.getOffset := by
      rw [hprevKEq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : prevLvl.getOffset < 2 ^ 64), Nat.mod_eq_of_lt hprevOff]
    have hresVal : W.ValidObj s res := by
      cases accOpt with
      | none => rw [hresInv]; exact W.valid_scalar (by decide)
      | some _ => exact W.valid_of_realL hresInv.2
    by_cases hidxLt : idx.toNat < n.toNat
    · let curLvl := ys[idx.toNat]'(by omega)
      have hcurMem : curLvl ∈ ys := List.getElem_mem (by omega)
      have hcurOff : extraK.toNat + (ys[idx.toNat]'(by omega)).getOffset < 2 ^ 64 :=
        hysOff curLvl hcurMem
      have hidx1 := bv64_add1 (a := idx) (by omega)
      have hdropSplit : ys.drop idx.toNat = curLvl :: ys.drop (idx.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      fsimp [wpU]; refine jnz_t (bv64_ult_t hidxLt) ?_
      refine load_word_step (idx := idx) (by omega) hfitS hm2 ?_
      refine wpCall hGLOff <| ops.level_get_level_offset_ok
        (W.realL_mono hstS (hysRealAt idx.toNat hidxLt)) (sep_assoc3 hm2) fun curr hcurr => ?_
      refine wpCall hGOff <| ops.level_get_offset_ok
        (W.realL_mono hstS (hysRealAt idx.toNat hidxLt)) (sep_assoc3 hm2) (by omega) ?_
      refine wpCall hEq <| ops.level_eq_ok hcurr hprevReal (sep_assoc3 hm2)
        fun eq m3 hm3 heq => ?_
      have hm3' : (W.Inv s ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m3 := sep_unassoc3 hm3
      rcases heq with rfl | rfl
      · fsimp [wpU]
        refine jnz_np (by split <;> decide) ?_
        refine wp_join_state (ts := [i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × Option LkLevel × σ)
          (fun st => (st.1, st.2.1, st.2.2.1, ()))
          (fun st m4 =>
            let (pr', prk', r', ao', s') := st
            W.Step s0 s' ∧ W.RealL s' curLvl.getLevelOffset pr' ∧
            prk' = BitVec.ofNat 64 curLvl.getOffset ∧
            (match ao' with | none => r' = 1#64 | some a => a ≠ .zero ∧ W.RealL s' a r') ∧
            lkFoldOpt ao'
              ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                (fun x => x.addOffset extraK.toNat)) =
              lkFinishMaxLex lvls extraK.toNat ∧
            (W.Inv s' ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m4)
          ?_ ?_
        · rintro _ ⟨pr', prk', r', ao', s'⟩ m4 ⟨hst', hpr', hprk', hr', hfl', hm4⟩
          dsimp only [Blocks.get]; fsimp [wpU]
          exact ih4 (pr', prk', r', idx + 1#64, curLvl, ao', s') m4
            (by dsimp only; rw [hidx1]; omega)
            ⟨by rw [hidx1]; omega, by rw [hidx1]; omega, hst', hcurMem,
              fun _ => hdropNz (by omega) idx.toNat (by omega) (by omega),
              hpr', hprk', hr', by rw [hidx1]; exact hfl'⟩
            (by rw [sep_emp]; exact hm4)
        · intro Jstep hJstep
          cases hbe : (curLvl.getLevelOffset == prevLvl.getLevelOffset) with
          | true =>
            have hbeSym : (prevLvl.getLevelOffset == curLvl.getLevelOffset) = true := by
              rw [beq_iff_eq] at hbe ⊢; exact hbe.symm
            have hbeEq : ys[idx.toNat].getLevelOffset = prevLvl.getLevelOffset :=
              beq_iff_eq.mp hbe
            fsimp [wpU]; simp only [hbeEq, ↓reduceIte]
            refine jnz_ne_t (by decide) ?_
            have hfl' : lkFoldOpt accOpt
                ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                  (fun x => x.addOffset extraK.toNat)) =
                lkFinishMaxLex lvls extraK.toNat := by
              rw [hdropSplit] at hfoldInv; simpa [lkDedupMaxArgs, hbeSym] using hfoldInv
            exact hJstep (curr, BitVec.ofNat 64 curLvl.getOffset, res, accOpt, s) m3
              ⟨hstS, hcurr, rfl, hresInv, hfl', hm3'⟩
          | false =>
            have hbeSym : (prevLvl.getLevelOffset == curLvl.getLevelOffset) = false := by
              rw [beq_eq_false_iff_ne] at hbe ⊢; exact Ne.symm hbe
            have hbeNe : ys[idx.toNat].getLevelOffset ≠ prevLvl.getLevelOffset :=
              beq_eq_false_iff_ne.mp hbe
            fsimp [wpU]; simp only [hbeNe, ↓reduceIte]
            refine jnz_ne_f rfl ?_
            refine wpCall hAddOff ⟨pool, σ, W, ops, s, ext, prevLvl.getLevelOffset,
              bytes lvlsPtr (bytes64 ptrsS) ⋆ F, sep_assoc3 hm3', hprevReal,
              fun term s1 m4 hst1 hm4 hterm => ?_⟩
            have hst01 := W.step_trans hstS hst1
            have hm4' : (W.Inv s1 ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m4 := sep_unassoc3 hm4
            rcases hterm with rfl | ⟨hterm0, htermReal⟩
            · clear ih4; fsimp [wpU]
              refine jnz_p rfl <| wpCall hDec <| W.dec_ok (W.valid_mono hst1 hresVal) hm4
                fun _ s2 m5 hst2 hm5 =>
                hFinishQ 0#64 s2 m5 (W.step_trans hst01 hst2) (sep_unassoc3 hm5) (Or.inl rfl)
            · dsimp only [Arg.val] at htermReal
              rw [htotK, lkLevel_addOffset_base_sum] at htermReal
              let termLvl := prevLvl.addOffset extraK.toNat
              have htermNz : termLvl ≠ .zero :=
                lkLevel_addOffset_ne_zero (hprevNz (by omega)) extraK.toNat
              have hflNext : lkFoldOpt (some (lkOptMax accOpt termLvl))
                  ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                    (fun x => x.addOffset extraK.toNat)) =
                  lkFinishMaxLex lvls extraK.toNat := by
                rw [hdropSplit] at hfoldInv
                simp only [lkDedupMaxArgs, hbeSym, Bool.false_eq_true, ↓reduceIte,
                  List.map_cons] at hfoldInv
                have hne : ((lkDedupMaxArgs (curLvl :: ys.drop (idx.toNat + 1))).map
                    (fun x => x.addOffset extraK.toNat)) ≠ [] := by
                  intro h; exact lkDedupMaxArgs_ne_nil (by simp) (List.map_eq_nil_iff.mp h)
                rwa [← lkFoldOpt_cons_ne_nil accOpt termLvl hne]
              fsimp [wpU]; refine jnz_np hterm0 ?_
              refine wp_join_state1 (t := i64) (α := BitVec 64 × σ) (fun st => st.1)
                (fun st m5 =>
                  W.Step s1 st.2 ∧ lkOptMax accOpt termLvl ≠ .zero ∧
                  W.RealL st.2 (lkOptMax accOpt termLvl) st.1 ∧
                  (W.Inv st.2 ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m5)
                (fun _ ⟨r', s'⟩ m5 ⟨hst1', hnz', hr', hm5⟩ =>
                  hJstep (curr, BitVec.ofNat 64 curLvl.getOffset, r',
                      some (lkOptMax accOpt termLvl), s') m5
                    ⟨W.step_trans hst01 hst1', W.realL_mono (W.step_trans hst1 hst1') hcurr,
                      rfl, ⟨hnz', hr'⟩, hflNext, hm5⟩) ?_
              intro Jres hJres
              cases accOpt with
              | none =>
                subst hresInv; fsimp [wpU]
                exact jnz_p rfl (hJres (term, s1) m4 ⟨W.step_refl s1, htermNz, htermReal, hm4'⟩)
              | some a =>
                rcases hresInv with ⟨haNz, haReal⟩
                have hresNe1 : res ≠ 1#64 := fun h => haNz ((ops.level_zero_iff haReal).1.mp h)
                fsimp [wpU]; refine jnz_np hresNe1 ?_
                refine wpCall hMkMax <| ops.level_mk_max_raw_ok
                  (W.realL_mono hst1 haReal) htermReal hm4 fun r s2 m5 hst2 hm5 hres => ?_
                rcases hres with rfl | ⟨hr0, hrReal⟩
                · clear ih4; fsimp [wpU]
                  exact jnz_p rfl (hFinishQ 0#64 s2 m5 (W.step_trans hst01 hst2)
                    (sep_unassoc3 hm5) (Or.inl rfl))
                · fsimp [wpU]
                  exact jnz_np hr0 (hJres (r, s2) m5
                    ⟨hst2, (fun h => by cases h), hrReal, sep_unassoc3 hm5⟩)
      · clear ih4; fsimp [wpU]
        exact jnz_p rfl <| wpCall hDec <| W.dec_ok hresVal hm3 fun _ s1 m4 hst1 hm4 =>
          hFinishQ 0#64 s1 m4 (W.step_trans hstS hst1) (sep_unassoc3 hm4) (Or.inl rfl)
    · clear ih4
      have hdropNil : ys.drop idx.toNat = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdropNil] at hfoldInv
      simp only [lkDedupMaxArgs, List.map_cons, List.map_nil, lkFoldOpt_singleton] at hfoldInv
      fsimp [wpU]; refine jnz_f (bv64_ult_f hidxLt) ?_
      refine wpCall hAddOff ⟨pool, σ, W, ops, s, ext, prevLvl.getLevelOffset,
        bytes lvlsPtr (bytes64 ptrsS) ⋆ F, sep_assoc3 hm2, hprevReal,
        fun lastTerm s1 m3 hst1 hm3 hlt => ?_⟩
      have hst01 := W.step_trans hstS hst1
      rcases hlt with rfl | ⟨hlt0, hltReal⟩
      · fsimp [wpU]
        exact jnz_p rfl <| wpCall hDec <| W.dec_ok (W.valid_mono hst1 hresVal) hm3
          fun _ s2 m4 hst2 hm4 =>
          hFinishQ 0#64 s2 m4 (W.step_trans hst01 hst2) (sep_unassoc3 hm4) (Or.inl rfl)
      · dsimp only [Arg.val] at hltReal
        rw [htotK, lkLevel_addOffset_base_sum] at hltReal
        fsimp [wpU]; refine jnz_np hlt0 ?_
        cases accOpt with
        | none =>
          subst hresInv
          exact jnz_p rfl (hFinishQ lastTerm s1 m3 hst01 (sep_unassoc3 hm3)
            (Or.inr ⟨hlt0, by simpa [lkOptMax, ← hfoldInv] using hltReal⟩))
        | some a =>
          rcases hresInv with ⟨haNz, haReal⟩
          have hresNe1 : res ≠ 1#64 := fun h => haNz ((ops.level_zero_iff haReal).1.mp h)
          refine jnz_np hresNe1 <| wpCall hMkMax <| ops.level_mk_max_raw_ok
            (W.realL_mono hst1 haReal) hltReal hm3 fun r s2 m4 hst2 hm4 hr => ?_
          exact hFinishQ r s2 m4 (W.step_trans hst01 hst2) (sep_unassoc3 hm4)
            (by simpa [lkOptMax, ← hfoldInv] using hr)

private theorem lk_level_finish_max_post_sort_wp {Γ : Env}
    {rt pool lvlsPtr n extraK : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
    (ops : LkLevelWorldOps W) {s0 : σ} {ext : AllocMap} {lvls ys : List LkLevel}
    {ptrsS : List (BitVec 64)} {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec)
    (hllen0 : lvls.length = n.toNat) (hysEq : ys = lkSortLevelsLex lvls)
    (hysLen : ys.length = n.toNat) (hptrsSLen : ptrsS.length = n.toNat)
    (hfitS : 8 * ptrsS.length < 2 ^ 64) (hysSorted : LkSorted ys)
    (hysOff : ∀ u ∈ ys, extraK.toNat + u.getOffset < 2 ^ 64)
    (hysRealAt : ∀ k (hk : k < n.toNat), W.RealL s0 (ys[k]'(by omega)) (ptrsS[k]'(by omega)))
    (hm1 : (W.Inv s0 ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m1)
    (hFinishQ : ∀ r s' m', W.Step s0 s' →
      (W.Inv s' ext ⋆ bytes lvlsPtr (bytes64 ptrsS) ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (lkFinishMaxLex lvls extraK.toNat) r)) →
      Q (r, ()) m') :
    wp Γ Q X (fmPostSortExpr rt pool lvlsPtr n extraK) m1 := by
  dsimp only [fmPostSortExpr, fmKGrpB0, fmKLet, fmKJnzE, lk_level_finish_max_body,
    Blocks.get, ↓reduceDIte]
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun fn => (fn, ())) (fun fn => n.toNat - fn.toNat)
    (fun fn => fn.toNat ≤ n.toNat ∧
      ∀ k, k < fn.toNat → ∀ (hk : k < ys.length), (ys[k]'hk).getLevelOffset = .zero)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, fun _ hk _ => by simp at hk⟩)
    fun _ fn ⟨hfnLe, hzeros⟩ ihFn => ?_
  dsimp only [Blocks.get]
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m1 = m' ∧
      ∀ (h : fn.toNat < n.toNat), (ys[fn.toNat]'(by omega)).getLevelOffset ≠ .zero)
    ?_ ?_
  · rintro _ _ _ ⟨rfl, hfirstNon⟩
    refine wp_join_state1 (t := i32) (α := Bool) (fun b => if b then 1#32 else 0#32)
      (fun sub m' => m1 = m' ∧
        sub = if hpos : 0 < fn.toNat then
          (ys.drop fn.toNat).any
            (fun y => decide (y.getOffset ≥ (ys[fn.toNat - 1]'(by omega)).getOffset))
        else false) ?_ ?_
    · rintro _ sub _ ⟨rfl, hsubEq⟩
      dsimp only [Blocks.get]
      let startNat := if sub then fn.toNat else if 0 < fn.toNat then fn.toNat - 1 else 0
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
        (fun st m' => m1 = m' ∧ st.toNat = startNat) ?_ ?_
      · rintro _ start _ ⟨rfl, hstartEq⟩
        have hdropSpec := lkDropSubsumed_eq_dedup_drop hysSorted (by omega)
          (fun k hk => hzeros k hk (by omega)) (fun h => hfirstNon (by omega)) hsubEq
        have hdropEq : lkDropSubsumedExplicit (lkDedupMaxArgs ys) =
            lkDedupMaxArgs (ys.drop start.toNat) := by
          rw [hstartEq]; exact hdropSpec.1
        have hdropNz : start.toNat + 1 < ys.length →
            ∀ k, start.toNat ≤ k → ∀ (hk : k < ys.length), ys[k] ≠ .zero := by
          rw [hstartEq]; exact hdropSpec.2
        have hgeZero : n.toNat ≤ start.toNat → n.toNat = 0 := fun hstGe => by
          by_cases hfn0 : fn.toNat = 0
          · have hsubF : sub = false := by simpa [hfn0] using hsubEq
            dsimp [startNat] at hstartEq; simp [hfn0, hsubF] at hstartEq; omega
          · have hpos : 0 < fn.toNat := Nat.pos_of_ne_zero hfn0
            cases hsb : sub
            · dsimp [startNat] at hstartEq; simp [hsb, hpos] at hstartEq; omega
            · have hany : (ys.drop fn.toNat).any
                  (fun y => decide (y.getOffset ≥ (ys[fn.toNat - 1]'(by omega)).getOffset)) =
                  true := by
                simpa [hpos, hsb] using hsubEq.symm
              have hne : ys.drop fn.toNat ≠ [] := fun h => by simp [h] at hany
              have hlt : fn.toNat < ys.length :=
                if h : fn.toNat < ys.length then h
                else absurd (List.drop_eq_nil_of_le (by omega)) hne
              dsimp [startNat] at hstartEq; simp [hsb] at hstartEq; omega
        exact lk_level_finish_max_dedup_wp ops hDec hAddOff hEq hGLOff hGOff hMkMax
          hllen0 hysEq hysLen hptrsSLen hfitS hysOff hysRealAt hdropEq hdropNz hgeZero hm1 hFinishQ
      · intro Jstart hJstart
        cases sub with
        | true =>
          fsimp [wpU]; exact jnz_ne_t (by decide) (hJstart fn m1 ⟨rfl, by simp [startNat]⟩)
        | false =>
          fsimp [wpU]; refine jnz_ne_f rfl ?_
          refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
            (fun st m' => m1 = m' ∧ st.toNat = startNat)
            (fun _ st m' h => hJstart st m' h) fun Jst2 hJst2 => ?_
          by_cases hfnPos : 0 < fn.toNat
          · have hfnm1 := bv64_sub1 hfnPos
            fsimp [wpU]; refine jnz_t (bv64_ult_t (by change 0 < fn.toNat; omega)) ?_
            exact hJst2 (fn - 1#64) m1 ⟨rfl, by simp [startNat, hfnPos, hfnm1]⟩
          · fsimp [wpU]; refine jnz_f (bv64_ult_f (by change ¬ 0 < fn.toNat; omega)) ?_
            exact hJst2 0#64 m1 ⟨rfl, by simp [startNat, hfnPos]⟩
    · intro Jsub hJsub
      by_cases hfnPos : 0 < fn.toNat
      · have hfnm1 := bv64_sub1 hfnPos
        have hfn1Off : extraK.toNat + (ys[fn.toNat - 1]'(by omega)).getOffset < 2 ^ 64 :=
          hysOff _ (List.getElem_mem (by omega))
        let maxExp := (ys[fn.toNat - 1]'(by omega)).getOffset
        fsimp [wpU]; refine jnz_t (bv64_ult_t (by change 0 < fn.toNat; omega)) ?_
        refine load_word_step (idx := fn - 1#64) (by omega) hfitS hm1 ?_
        refine wpCall hGOff <| ops.level_get_offset_ok
          (by simpa [hfnm1] using hysRealAt (fn.toNat - 1) (by omega)) (sep_assoc3 hm1)
          (by omega) ?_
        refine wp_while_record_pure (ts := [i32, i64]) (α := Bool × BitVec 64)
          (fun st => (if st.1 then 1#32 else 0#32, st.2, ()))
          (fun st => n.toNat - st.2.toNat)
          (fun st =>
            fn.toNat ≤ st.2.toNat ∧ st.2.toNat ≤ n.toNat ∧
            (st.1 || (ys.drop st.2.toNat).any (fun y => decide (y.getOffset ≥ maxExp))) =
              (ys.drop fn.toNat).any (fun y => decide (y.getOffset ≥ maxExp)))
          (fun _ hL3 => hL3 (false, fn) ⟨Nat.le_refl _, hfnLe, rfl⟩)
          fun _ ⟨sb, sIdx⟩ ⟨hsGe, hsLe, hsInv⟩ ihS => ?_
        dsimp only [Blocks.get]
        by_cases hsLt : sIdx.toNat < n.toNat
        · cases sb with
          | true =>
            clear ihS; fsimp [wpU]
            refine jnz_t (bv64_ult_t hsLt) (jnz_np (by decide) ?_)
            have hsubT : true = if hpos : 0 < fn.toNat then
                (ys.drop fn.toNat).any (fun y => decide (y.getOffset ≥ maxExp)) else false := by
              simp only [hfnPos, ↓reduceDIte]; simpa using hsInv
            exact hJsub true m1 ⟨rfl, hsubT⟩
          | false =>
            have hs1 := bv64_add1 (a := sIdx) (by omega)
            have hsOff : extraK.toNat + (ys[sIdx.toNat]'(by omega)).getOffset < 2 ^ 64 :=
              hysOff _ (List.getElem_mem (by omega))
            have hdropS : ys.drop sIdx.toNat =
                (ys[sIdx.toNat]'(by omega)) :: ys.drop (sIdx.toNat + 1) :=
              List.drop_eq_getElem_cons (by omega)
            fsimp [wpU]; refine jnz_t (bv64_ult_t hsLt) (jnz_p rfl ?_)
            refine wp_join_state1 (t := i32) (α := Bool) (fun b => if b then 1#32 else 0#32)
              (fun sb' m' => m1 = m' ∧
                (sb' || (ys.drop (sIdx.toNat + 1)).any (fun y => decide (y.getOffset ≥ maxExp))) =
                  (ys.drop fn.toNat).any (fun y => decide (y.getOffset ≥ maxExp)))
              (fun _ sb' _ ⟨rfl, hinv'⟩ => by
                fsimp [wpU]; dsimp only at hsGe hsLe
                exact ihS (sb', sIdx + 1#64) (by dsimp only; rw [hs1]; omega)
                  ⟨by dsimp only; rw [hs1]; omega, by dsimp only; rw [hs1]; omega,
                    by dsimp only; rw [hs1]; exact hinv'⟩)
              fun Jsn hJsn => ?_
            refine load_word_step (idx := sIdx) (by omega) hfitS hm1 ?_
            refine wpCall hGOff <| ops.level_get_offset_ok (hysRealAt sIdx.toNat hsLt)
              (sep_assoc3 hm1) (by omega) ?_
            by_cases hge : maxExp ≤ (ys[sIdx.toNat]'(by omega)).getOffset
            · have hule : (BitVec.ofNat 64 maxExp).ule
                  (BitVec.ofNat 64 (ys[sIdx.toNat]'(by omega)).getOffset) = true :=
                bv64_ule_t (by
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hge)
              fsimp [wpU]; refine jnz_t hule ?_
              exact hJsn true m1 ⟨rfl,
                by rw [hdropS, List.any_cons] at hsInv; simpa [hge] using hsInv⟩
            · have hule : (BitVec.ofNat 64 maxExp).ule
                  (BitVec.ofNat 64 (ys[sIdx.toNat]'(by omega)).getOffset) = false :=
                bv64_ule_f (by
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hge)
              fsimp [wpU]; refine jnz_f hule ?_
              exact hJsn false m1 ⟨rfl,
                by rw [hdropS, List.any_cons] at hsInv; simpa [hge] using hsInv⟩
        · clear ihS
          have hdropNil : ys.drop sIdx.toNat = [] := List.drop_eq_nil_of_le (by omega)
          fsimp [wpU]; refine jnz_f (bv64_ult_f hsLt) ?_
          have hsubEq' : sb = if hpos : 0 < fn.toNat then
              (ys.drop fn.toNat).any (fun y => decide (y.getOffset ≥ maxExp)) else false := by
            simp only [hfnPos, ↓reduceDIte]; simpa [hdropNil] using hsInv
          exact hJsub sb m1 ⟨rfl, hsubEq'⟩
      · fsimp [wpU]; refine jnz_f (bv64_ult_f (by change ¬ 0 < fn.toNat; omega)) ?_
        exact hJsub false m1 ⟨rfl, by simp [hfnPos]⟩
  · intro Jaf hJaf
    by_cases hfnLt : fn.toNat < n.toNat
    · fsimp [wpU]; refine jnz_t (bv64_ult_t hfnLt) ?_
      refine load_word_step (idx := fn) (by omega) hfitS hm1 ?_
      refine wpCall hGLOff <| ops.level_get_level_offset_ok (hysRealAt fn.toNat hfnLt)
        (sep_assoc3 hm1) fun bp hbp => ?_
      by_cases hbp1 : bp = 1#64
      · have hzero := (ops.level_zero_iff hbp).1.mp hbp1
        have hfn1 := bv64_add1 (a := fn) (by omega)
        fsimp [wpU]; refine jnz_p hbp1 ?_
        exact ihFn (fn + 1#64) (by rw [hfn1]; omega)
          ⟨by rw [hfn1]; omega, fun k hk hk2 => by
            rw [hfn1] at hk
            by_cases hklt : k < fn.toNat
            · exact hzeros k hklt hk2
            · have hkeq : k = fn.toNat := by omega
              subst hkeq; exact hzero⟩
      · have hnz : (ys[fn.toNat]'(by omega)).getLevelOffset ≠ .zero := fun h =>
          hbp1 ((ops.level_zero_iff hbp).1.mpr h)
        clear ihFn; fsimp [wpU]
        exact jnz_np hbp1 (hJaf () m1 ⟨rfl, fun _ => hnz⟩)
    · clear ihFn; fsimp [wpU]
      exact jnz_f (bv64_ult_f hfnLt) (hJaf () m1 ⟨rfl, fun h => absurd h hfnLt⟩)

theorem lk_level_finish_max_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetSpec)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hMkMax : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawSpec)
    (hNormLt : Γ.Has "lk_level_norm_lt" lkLevelNormLtSpec) :
    ∀ xs m Q X, lkLevelFinishMaxSpec xs m Q X →
      Func.wp Γ lk_level_finish_max.body xs m Q X := by
  dsimp [lk_level_finish_max]
  rintro ⟨rt, pool, lvlsPtr, n, extraK, ⟨⟩⟩ m0 Q X
    ⟨σ, W, ops, hNormLtOk, s0, ext, lvls, ptrs0, F, hplen0, hfit0, hoff0, hreal0, hm0, hQ0⟩
  unfold Func.wp lk_level_finish_max_body
  have hllen0 : lvls.length = n.toNat := hreal0.length_eq.trans hplen0
  let origPairs := lvls.zip ptrs0
  have horigLen : origPairs.length = n.toNat := by simp [origPairs, hllen0, hplen0]
  have horigFst : origPairs.map Prod.fst = lvls := List.map_fst_zip (by omega)
  have horigSnd : origPairs.map Prod.snd = ptrs0 := List.map_snd_zip (by omega)
  have horigReal : ∀ e ∈ origPairs, W.RealL s0 e.1 e.2 := LkLevelListReal.to_zip_all hreal0
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (LkLevel × BitVec 64))
    (fun st => (st.1, ())) (fun st => n.toNat - st.1.toNat)
    (fun st =>
      let (i, cur) := st
      cur.Perm origPairs ∧
      cur.map Prod.fst = lkSortLevelsLex (lvls.take i.toNat) ++ lvls.drop i.toNat)
    (fun st => W.Inv s0 ext ⋆ bytes lvlsPtr (bytes64 (st.2.map Prod.snd)) ⋆ F) emp
    (fun _ hL => hL (1#64, origPairs) m0
      ⟨List.Perm.refl _, by rw [horigFst]; exact (lkLevel_take1_sort lvls).symm⟩
      (by rw [sep_emp, horigSnd]; exact hm0))
    fun _ ⟨i, cur⟩ m1 ⟨hperm1, hmap1⟩ hm1 ih1 => ?_
  rw [sep_emp] at hm1; dsimp only at hm1; dsimp only [Blocks.get] at ⊢
  have hcurLen : cur.length = n.toNat := hperm1.length_eq.trans horigLen
  have hcurReal : ∀ e ∈ cur, W.RealL s0 e.1 e.2 := fun e he => horigReal e (hperm1.subset he)
  have hfitCur : 8 * (cur.map Prod.snd).length < 2 ^ 64 := by rw [List.length_map, hcurLen]; omega
  by_cases hiLt : i.toNat < n.toNat
  · have hiCur : i.toNat < (cur.map Prod.snd).length := by rw [List.length_map]; omega
    fsimp [wpU]; refine jnz_t (bv64_ult_t hiLt) ?_
    refine load_word_step hiCur hfitCur hm1 ?_
    rw [List.getElem_map]
    let keyPair := cur[i.toNat]'(by omega)
    let pref0 := cur.take i.toNat
    let suff0 := cur.drop (i.toNat + 1)
    have hcurSplit : cur = pref0 ++ keyPair :: suff0 := by
      have h := (List.take_append_drop i.toNat cur).symm
      rw [List.drop_eq_getElem_cons (by omega)] at h; exact h
    have hpref0Len : pref0.length = i.toNat := List.length_take_of_le (by omega)
    have hlenS : (lkSortLevelsLex (lvls.take i.toNat)).length = i.toNat := by
      rw [lkSortLevelsLex_length, List.length_take_of_le (by omega)]
    have hpref0Fst : pref0.map Prod.fst = lkSortLevelsLex (lvls.take i.toNat) := by
      have h1 := congrArg (List.take i.toNat) hmap1
      rw [← List.map_take, List.take_append_of_le_length (by omega)] at h1
      simpa [pref0, List.take_of_length_le (Nat.le_of_eq hlenS)] using h1
    have hkeyFst : keyPair.1 = lvls[i.toNat]'(by omega) := by
      have h1 : (cur.map Prod.fst)[i.toNat]'(by rw [List.length_map]; omega) =
          (lkSortLevelsLex (lvls.take i.toNat) ++ lvls.drop i.toNat)[i.toNat]'(by
            rw [← hmap1, List.length_map]; omega) := by simp only [hmap1]
      rw [List.getElem_map, List.getElem_append_right (by omega), List.getElem_drop] at h1
      have hsub : i.toNat + (i.toNat - (lkSortLevelsLex (lvls.take i.toNat)).length) = i.toNat := by
        omega
      simpa [keyPair, hsub] using h1
    have hsuff0Fst : suff0.map Prod.fst = lvls.drop (i.toNat + 1) := by
      have h1 := congrArg (List.drop (i.toNat + 1)) hmap1
      rw [← List.map_drop, List.drop_append] at h1
      rw [List.drop_eq_nil_of_le (as := lkSortLevelsLex (lvls.take i.toNat)) (by omega),
        List.nil_append, List.drop_drop] at h1
      have hsum : i.toNat + (i.toNat + 1 - (lkSortLevelsLex (lvls.take i.toNat)).length) =
          i.toNat + 1 := by omega
      simpa [suff0, hsum] using h1
    refine wp_join_state1 (t := i64)
      (α := BitVec 64 × List (LkLevel × BitVec 64) × List (LkLevel × BitVec 64) × BitVec 64)
      (fun st => st.1)
      (fun st m2 =>
        let (j, pL, pR, hole) := st
        pL.length = j.toNat ∧ pL ++ pR = pref0 ∧
        (∀ e ∈ pL, lkLevelNormLtLex keyPair.1 e.1 = false) ∧
        (∀ e ∈ pR, lkLevelNormLtLex keyPair.1 e.1 = true) ∧
        (W.Inv s0 ext ⋆
          bytes lvlsPtr
            (bytes64 (pL.map Prod.snd ++ hole :: pR.map Prod.snd ++ suff0.map Prod.snd)) ⋆
          F) m2) ?_ ?_
    · rintro _ ⟨j, pL, pR, hole⟩ m2 ⟨hpLLen, hLR, hAllLe, hAllGt, hm2⟩
      dsimp only [Blocks.get]
      let ws2 := pL.map Prod.snd ++ hole :: pR.map Prod.snd ++ suff0.map Prod.snd
      have hws2Len : ws2.length = n.toNat := by
        have hlen := congrArg List.length hLR
        simp only [List.length_append, hpref0Len] at hlen
        have hcs := congrArg List.length hcurSplit
        simp only [List.length_append, List.length_cons, hpref0Len, hcurLen] at hcs
        simp only [ws2, List.length_append, List.length_cons, List.length_map]; omega
      have hjLt : j.toNat < ws2.length := by
        have hlen := congrArg List.length hLR
        simp only [List.length_append, hpref0Len] at hlen; omega
      have hws2Set : ws2.set j.toNat keyPair.2 =
          (pL ++ keyPair :: pR ++ suff0).map Prod.snd := by
        have h1 : ws2 = pL.map Prod.snd ++ hole :: (pR.map Prod.snd ++ suff0.map Prod.snd) := by
          simp only [ws2, List.append_assoc, List.cons_append]
        rw [h1, show j.toNat = (pL.map Prod.snd).length by rw [List.length_map, hpLLen],
          list_set_middle]
        simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
      fsimp [wpU]
      refine store_word_step hjLt (by omega) hm2 fun m3 hm3 => ?_
      rw [hws2Set] at hm3
      have hi1 := bv64_add1 (a := i) (by omega)
      let cur' := pL ++ keyPair :: pR ++ suff0
      have hperm' : cur'.Perm origPairs := by
        have h1 : cur'.Perm (pL ++ pR ++ keyPair :: suff0) :=
          list_perm_split_insert pL pR suff0 keyPair
        rw [hLR, ← hcurSplit] at h1; exact h1.trans hperm1
      have hmap' : cur'.map Prod.fst =
          lkSortLevelsLex (lvls.take (i + 1#64).toNat) ++ lvls.drop (i + 1#64).toNat := by
        rw [hi1, lkSortLevelsLex_take_step (by omega), ← hpref0Fst, ← hLR, ← hkeyFst, ← hsuff0Fst]
        have hins := lkInsertSortedLex_eq_split keyPair.1 (pL.map Prod.fst) (pR.map Prod.fst)
          (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hAllLe e he)
          (fun y hy => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy; exact hAllGt e he)
        simp only [cur', List.map_append, List.map_cons, List.append_assoc, List.cons_append]
        rw [hins]; simp only [List.append_assoc, List.cons_append]
      exact ih1 (i + 1#64, cur') m3 (by dsimp only; rw [hi1]; omega)
        ⟨hperm', hmap'⟩ (by rw [sep_emp]; exact hm3)
    · intro Jpost hJpost
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × List (LkLevel × BitVec 64) × List (LkLevel × BitVec 64) × BitVec 64)
        (fun st => (st.1, ())) (fun st => st.1.toNat)
        (fun st =>
          let (j, pL, pR, _) := st
          pL.length = j.toNat ∧ pL ++ pR = pref0 ∧
          (∀ e ∈ pR, lkLevelNormLtLex keyPair.1 e.1 = true))
        (fun st =>
          W.Inv s0 ext ⋆
            bytes lvlsPtr
              (bytes64 (st.2.1.map Prod.snd ++ st.2.2.2 :: st.2.2.1.map Prod.snd ++
                suff0.map Prod.snd)) ⋆ F) emp
        (fun _ hL2 => hL2 (i, pref0, [], keyPair.2) m1
          ⟨hpref0Len, List.append_nil _, fun _ h => by simp at h⟩
          (by rw [sep_emp]; simpa [hcurSplit, List.map_append, List.map_cons,
                List.append_assoc] using hm1))
        fun _ ⟨j, pL, pR, hole⟩ m2 ⟨hpLLen, hLR, hAllGt⟩ hm2 ih2 => ?_
      rw [sep_emp] at hm2; dsimp only at hm2; dsimp only [Blocks.get] at ⊢
      let ws2 := pL.map Prod.snd ++ hole :: pR.map Prod.snd ++ suff0.map Prod.snd
      have hws2Len : ws2.length = n.toNat := by
        have hlen := congrArg List.length hLR
        simp only [List.length_append, hpref0Len] at hlen
        have hcs := congrArg List.length hcurSplit
        simp only [List.length_append, List.length_cons, hpref0Len, hcurLen] at hcs
        simp only [ws2, List.length_append, List.length_cons, List.length_map]; omega
      have hjLe : j.toNat ≤ i.toNat := by
        have hlen := congrArg List.length hLR
        simp only [List.length_append, hpref0Len] at hlen; omega
      by_cases hj0 : j.toNat = 0
      · have hpLNil : pL = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hpLNil; clear ih2; fsimp [wpU]
        refine jnz_f (bv64_ult_f (by change ¬ 0 < j.toNat; omega)) ?_
        exact hJpost (j, [], pR, hole) m2 ⟨hpLLen, hLR, fun _ h => by simp at h, hAllGt, hm2⟩
      · have hjPos : 0 < j.toNat := Nat.pos_of_ne_zero hj0
        have hjm1 := bv64_sub1 hjPos
        obtain ⟨pInit, prevPair, hpLEq⟩ :=
          list_exists_snoc (xs := pL) (fun h => by simp [h] at hpLLen; omega)
        have hpInitLen : pInit.length = j.toNat - 1 := by
          rw [hpLEq, List.length_append, List.length_singleton] at hpLLen; omega
        have hprevMem : prevPair ∈ cur := by
          rw [hcurSplit]; apply List.mem_append_left; rw [← hLR, hpLEq]; simp
        have hkeyMem : keyPair ∈ cur := by rw [hcurSplit]; simp
        have hws2Prev : ws2[(j - 1#64).toNat]'(by omega) = prevPair.2 := by
          have h1 : ws2 = pInit.map Prod.snd ++
              prevPair.2 :: (hole :: pR.map Prod.snd ++ suff0.map Prod.snd) := by
            simp only [ws2, hpLEq, List.map_append, List.map_singleton, List.append_assoc,
              List.cons_append, List.nil_append]
          have hidx : (j - 1#64).toNat = (pInit.map Prod.snd).length := by
            rw [hjm1, List.length_map, hpInitLen]
          simp only [h1, hidx, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        fsimp [wpU]; refine jnz_t (bv64_ult_t (by change 0 < j.toNat; omega)) ?_
        have hm2w : (W.Inv s0 ext ⋆ bytes lvlsPtr (bytes64 ws2) ⋆ F) m2 := hm2
        refine load_word_step (ws := ws2) (idx := j - 1#64) (by omega) (by omega) hm2w ?_
        rw [hws2Prev]
        refine wpCall hNormLt <| hNormLtOk (hcurReal keyPair hkeyMem) (hcurReal prevPair hprevMem)
          (sep_assoc3 hm2w) fun lt m3 hm3 hlt => ?_
        have hm3' : (W.Inv s0 ext ⋆ bytes lvlsPtr (bytes64 ws2) ⋆ F) m3 := sep_unassoc3 hm3
        rcases hlt with rfl | rfl
        · cases hcmp : lkLevelNormLtLex keyPair.1 prevPair.1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; clear ih2; fsimp [wpU]
            refine jnz_np (by decide) (jnz_p rfl ?_)
            have hprefSorted : LkSorted (pL.map Prod.fst) := by
              have hs : LkSorted (pref0.map Prod.fst) := by
                rw [hpref0Fst]; exact lkSortLevelsLex_sorted _
              rw [← hLR, List.map_append, LkSorted, List.pairwise_append] at hs; exact hs.1
            have hAllLe : ∀ e ∈ pL, lkLevelNormLtLex keyPair.1 e.1 = false := by
              have h1 := lkSorted_le_of_last (pref := pInit.map Prod.fst) (last := prevPair.1)
                (by simpa [hpLEq, List.map_append] using hprefSorted) hcmp
              intro e he
              exact h1 e.1 (by
                simpa [hpLEq, List.map_append] using List.mem_map_of_mem (f := Prod.fst) he)
            exact hJpost (j, pL, pR, hole) m3 ⟨hpLLen, hLR, hAllLe, hAllGt, hm3'⟩
          | true =>
            simp only [↓reduceIte]; fsimp [wpU]
            refine jnz_np (by decide) (jnz_np (by decide) ?_)
            refine load_word_step (ws := ws2) (idx := j - 1#64) (by omega) (by omega) hm3' ?_
            rw [hws2Prev]
            refine store_word_step (ws := ws2) (idx := j) (by omega) (by omega) hm3'
              fun m4 hm4 => ?_
            have hws2Shift : ws2.set j.toNat prevPair.2 =
                pInit.map Prod.snd ++ prevPair.2 :: (prevPair :: pR).map Prod.snd ++
                  suff0.map Prod.snd := by
              have h1 : ws2 =
                  pL.map Prod.snd ++ hole :: (pR.map Prod.snd ++ suff0.map Prod.snd) := by
                simp only [ws2, List.append_assoc, List.cons_append]
              rw [h1, show j.toNat = (pL.map Prod.snd).length by rw [List.length_map, hpLLen],
                list_set_middle, hpLEq]
              simp only [List.map_append, List.map_cons, List.map_nil,
                List.append_assoc, List.cons_append, List.nil_append]
            rw [hws2Shift] at hm4
            exact ih2 (j - 1#64, pInit, prevPair :: pR, prevPair.2) m4 (by dsimp only; omega)
              ⟨by rw [hjm1]; exact hpInitLen,
                by rw [← hLR, hpLEq]
                   simp only [List.append_assoc, List.cons_append, List.nil_append],
                fun e he => by
                  rcases List.mem_cons.mp he with rfl | he'
                  · exact hcmp
                  · exact hAllGt e he'⟩
              (by rw [sep_emp]; exact hm4)
        · clear ih2 ih1; fsimp [wpU]
          refine jnz_p rfl <| store_word_step (ws := ws2) (idx := j) (by omega) (by omega) hm3'
            fun m4 hm4 => ?_
          let curOom := pL ++ keyPair :: pR ++ suff0
          have hws2Oom : ws2.set j.toNat keyPair.2 = curOom.map Prod.snd := by
            have h1 : ws2 = pL.map Prod.snd ++ hole :: (pR.map Prod.snd ++ suff0.map Prod.snd) := by
              simp only [ws2, List.append_assoc, List.cons_append]
            rw [h1, show j.toNat = (pL.map Prod.snd).length by rw [List.length_map, hpLLen],
              list_set_middle]
            simp only [curOom, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
          rw [hws2Oom] at hm4
          have hpermOom : curOom.Perm origPairs := by
            have h1 : curOom.Perm (pL ++ pR ++ keyPair :: suff0) :=
              list_perm_split_insert pL pR suff0 keyPair
            rw [hLR, ← hcurSplit] at h1; exact h1.trans hperm1
          exact hQ0 0#64 s0 (curOom.map Prod.snd) m4 (W.step_refl s0)
            (by rw [List.length_map, hpermOom.length_eq, horigLen, hplen0])
            (by rw [← horigSnd]; exact hpermOom.map Prod.snd)
            ⟨curOom.map Prod.fst, by rw [← horigFst]; exact hpermOom.map Prod.fst,
              LkLevelListReal.of_zip_all curOom fun e he => horigReal e (hpermOom.subset he)⟩
            hm4 (Or.inl rfl)
  · clear ih1
    have hysEq : cur.map Prod.fst = lkSortLevelsLex lvls := by
      have hge : lvls.length ≤ i.toNat := by omega
      rw [hmap1, List.take_of_length_le hge, List.drop_of_length_le hge, List.append_nil]
    let ys := lkSortLevelsLex lvls
    let ptrsS := cur.map Prod.snd
    have hysLen : ys.length = n.toNat := by dsimp only [ys]; rw [← hysEq, List.length_map, hcurLen]
    have hptrsSLen : ptrsS.length = n.toNat := by rw [List.length_map, hcurLen]
    have hysPerm : ys.Perm lvls := by
      dsimp only [ys]; rw [← hysEq, ← horigFst]; exact hperm1.map Prod.fst
    have hptrsSPerm : ptrsS.Perm ptrs0 := by rw [← horigSnd]; exact hperm1.map Prod.snd
    have hysRealAt : ∀ k (hk : k < n.toNat),
        W.RealL s0 (ys[k]'(by omega)) (ptrsS[k]'(by omega)) := fun k hk => by
      have h1 := hcurReal (cur[k]'(by omega)) (List.getElem_mem (by omega))
      have h2 : ys[k]'(by omega) = (cur[k]'(by omega)).1 := by
        simp only [ys, ← hysEq, List.getElem_map]
      rw [h2]; simpa [ptrsS, List.getElem_map] using h1
    fsimp [wpU]; refine jnz_f (bv64_ult_f hiLt) ?_
    exact lk_level_finish_max_post_sort_wp ops hDec hAddOff hEq hGLOff hGOff hMkMax
      hllen0 rfl hysLen hptrsSLen hfitCur (lkSortLevelsLex_sorted lvls)
      (fun u hu => hoff0 u (hysPerm.subset hu)) hysRealAt hm1
      fun r s' m' hst hm' hr =>
        hQ0 r s' ptrsS m' hst (by omega) hptrsSPerm
          ⟨ys, hysPerm, by
            dsimp only [ys, ptrsS]; rw [← hysEq]
            exact LkLevelListReal.of_zip_all cur fun e he => W.realL_mono hst (hcurReal e he)⟩
          hm' hr

theorem lkLevelFinishMaxSpec_xfree : lkLevelFinishMaxSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
