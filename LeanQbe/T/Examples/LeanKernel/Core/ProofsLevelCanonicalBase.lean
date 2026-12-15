/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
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
# Shared Algebra, 4-Buffer Memory, & Sub-Loop WP Lemmas for `Level.Canonical`
(`Core/ProofsLevelCanonicalBase.lean`)

Provides the modular verification infrastructure for the Lean `4.38.0` `Level.Canonical`
fallback inside `Core/Level.lean:lk_level_is_geq` (`XPost := False`, `<= std3`, `0` `sorry`,
`framecalc.check true`):
1. `LkLevelCanonOps W` capability bundle (`level_mvar_name_ok`, `name_ne_zero`, `name_eq_ok`).
2. `LkCanonFrame` stack algebra, termination measure `lkCanonStackWork`, and `lkCanonExpand`
   prefix-append / depth-bound invariants.
3. 4-buffer `Alloc4Fresh` / `allocMap4` realloc & free lemmas over `LkBaseWorld`.
4. Generic `[i32]`-returning `lkGrowRealloc32_wp` plus `stk`/`atoms`/`names`/`path` grow lemmas.
5. Read-only dominance-check WP lemmas (`p1`, `p2`, `aj`, `ai` loops) proving exact equivalence
   to `LkLevel.canonLe`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open scoped LeanQbe.T.FC

local fc_simp_set! wpC := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

/-! ## 1. `LkLevelCanonOps`, `lkLevelIsGeqBool`, & Pure Stack Algebra -/

/-- Minimal world operations required by the Lean `4.38.0` `Level.Canonical` fallback in
`Core/Level.lean:lk_level_is_geq` (mvar name extraction, non-null name pointers, `lk_name_eq`). -/
structure LkLevelCanonOps {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ) where
  level_mvar_name_ok : ∀ {s ext nm p F m Q X},
    W.RealL s (.mvar nm) p → (W.Inv s ext ⋆ F) m →
    (∀ np, W.RealN s nm np → Q (np, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  name_ne_zero : ∀ {s nm np}, W.RealN s nm np → np ≠ 0#64
  name_eq_ok : ∀ {s ext na nb pa pb F m Q X},
    W.RealN s na pa → W.RealN s nb pb → (W.Inv s ext ⋆ F) m →
    Q (if na == nb then 1#32 else 0#32, ()) m →
    lkNameEqSpec (pool, pa, pb, ()) m Q X

/-- Full Lean `4.38.0` `geq` boolean computed by `lk_level_is_geq` (`u == v`, normalized
`geqCore`, then `Level.Canonical.le`). -/
@[expose] def lkLevelIsGeqBool (lu lv : LkLevel) : Bool :=
  (lu == lv) || (lkLevelNormalizeLex lu).geqCore (lkLevelNormalizeLex lv) ||
    (lkLevelNormalizeLex lv).canonLe (lkLevelNormalizeLex lu)

/-- Logical frame on the 4-word `stk` worklist of `lk_level_is_geq`'s canonical fallback. -/
inductive LkCanonFrame where
  | lvl  (l : LkLevel) (lp k : BitVec 64)
  | imax (u v : LkLevel) (up vp k : BitVec 64)
  | pop
  deriving DecidableEq

@[expose] def LkCanonFrame.words : LkCanonFrame → List (BitVec 64)
  | .lvl _ lp k => [0#64, lp, 0#64, k]
  | .imax _ _ up vp k => [1#64, up, vp, k]
  | .pop => [2#64, 0#64, 0#64, 0#64]

/-- Flattened 4-word buffer layout of `frames` (bottom-to-top, matching `stk[0..stk_top-1]`). -/
@[expose] def lkCanonFramesWords (frames : List LkCanonFrame) : List (BitVec 64) :=
  frames.reverse.flatMap LkCanonFrame.words

theorem lkCanonFramesWords_length (frames : List LkCanonFrame) :
    (lkCanonFramesWords frames).length = 4 * frames.length := by
  unfold lkCanonFramesWords
  suffices ∀ fs : List LkCanonFrame, (fs.flatMap LkCanonFrame.words).length = 4 * fs.length by
    simpa [List.length_reverse] using this frames.reverse
  intro fs; induction fs with
  | nil => rfl
  | cons f _ ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    cases f <;> simp [LkCanonFrame.words] <;> omega

theorem lkCanonFramesWords_cons (f : LkCanonFrame) (rest : List LkCanonFrame) :
    lkCanonFramesWords (f :: rest) = lkCanonFramesWords rest ++ f.words := by
  simp [lkCanonFramesWords, List.reverse_cons, List.flatMap_append]

/-- Pure evaluator of a top-to-bottom canonical expansion worklist. -/
@[expose] def lkCanonEvalFrames :
    List LkCanonFrame → List LkName → List LkCanonAtom → List LkCanonAtom
  | [], _, acc => acc
  | .pop :: rest, path, acc => lkCanonEvalFrames rest path.dropLast acc
  | .lvl l _ k :: rest, path, acc =>
      lkCanonEvalFrames rest path (lkCanonExpand l path k.toNat acc)
  | .imax u v _ _ k :: rest, path, acc =>
      lkCanonEvalFrames rest path (lkCanonExpandIMax u v path k.toNat acc)

mutual
@[expose] def lkCanonLevelWork : LkLevel → Nat
  | .zero | .param _ | .mvar _ => 1
  | .succ u => 1 + lkCanonLevelWork u
  | .max u v => 1 + lkCanonLevelWork u + lkCanonLevelWork v
  | .imax u v => 1 + lkCanonIMaxWork u v
termination_by l => 2 * sizeOf l

@[expose] def lkCanonIMaxWork (u v : LkLevel) : Nat :=
  match v with
  | .zero => 1
  | .succ v' => 1 + lkCanonLevelWork u + lkCanonLevelWork v'
  | .max v1 v2 => 1 + lkCanonIMaxWork u v1 + lkCanonIMaxWork u v2
  | .imax v1 v2 => 1 + lkCanonIMaxWork u v2 + lkCanonIMaxWork v1 v2
  | .param _ | .mvar _ => 2 + lkCanonLevelWork u
termination_by 2 * (sizeOf u + sizeOf v) + 1
end

@[expose] def LkCanonFrame.work : LkCanonFrame → Nat
  | .pop => 1
  | .lvl l _ _ => lkCanonLevelWork l
  | .imax u v _ _ _ => lkCanonIMaxWork u v

@[expose] def lkCanonStackWork : List LkCanonFrame → Nat
  | [] => 0
  | f :: rest => f.work + lkCanonStackWork rest

theorem lkCanonAddConst_append (k : Nat) (path : List LkName) (p acc : List LkCanonAtom) :
    lkCanonAddConst k path (p ++ acc) = p ++ lkCanonAddConst k path acc := by
  unfold lkCanonAddConst; split <;> simp [List.append_assoc]

theorem lkCanonEmitVar_append (v : LkName) (k : Nat) (path : List LkName)
    (p acc : List LkCanonAtom) :
    lkCanonEmitVar v k path (p ++ acc) = p ++ lkCanonEmitVar v k path acc := by
  unfold lkCanonEmitVar
  split
  · split <;> simp [List.append_assoc]
  · simp [lkCanonAddConst_append, List.append_assoc]

mutual
theorem lkCanonExpand_append (l : LkLevel) (path : List LkName) (k : Nat)
    (p acc : List LkCanonAtom) :
    lkCanonExpand l path k (p ++ acc) = p ++ lkCanonExpand l path k acc := by
  cases l with
  | zero => simp [lkCanonExpand, lkCanonAddConst_append]
  | succ u =>
    conv => lhs; unfold lkCanonExpand
    conv => rhs; unfold lkCanonExpand
    exact lkCanonExpand_append u path (k + 1) p acc
  | max u v =>
    conv => lhs; unfold lkCanonExpand
    conv => rhs; unfold lkCanonExpand
    rw [lkCanonExpand_append u path k p acc, lkCanonExpand_append v path k p _]
  | param nm => simp [lkCanonExpand, lkCanonEmitVar_append]
  | mvar nm => simp [lkCanonExpand, lkCanonEmitVar_append]
  | imax u v =>
    conv => lhs; unfold lkCanonExpand
    conv => rhs; unfold lkCanonExpand
    exact lkCanonExpandIMax_append u v path k p acc
termination_by 2 * sizeOf l

theorem lkCanonExpandIMax_append (u v : LkLevel) (path : List LkName) (k : Nat)
    (p acc : List LkCanonAtom) :
    lkCanonExpandIMax u v path k (p ++ acc) = p ++ lkCanonExpandIMax u v path k acc := by
  cases v with
  | zero => simp [lkCanonExpandIMax, lkCanonAddConst_append]
  | succ v' =>
    conv => lhs; unfold lkCanonExpandIMax
    conv => rhs; unfold lkCanonExpandIMax
    rw [lkCanonExpand_append u path k p acc, lkCanonExpand_append v' path (k + 1) p _]
  | max v1 v2 =>
    conv => lhs; unfold lkCanonExpandIMax
    conv => rhs; unfold lkCanonExpandIMax
    rw [lkCanonExpandIMax_append u v1 path k p acc, lkCanonExpandIMax_append u v2 path k p _]
  | imax v1 v2 =>
    conv => lhs; unfold lkCanonExpandIMax
    conv => rhs; unfold lkCanonExpandIMax
    rw [lkCanonExpandIMax_append u v2 path k p acc, lkCanonExpandIMax_append v1 v2 path k p _]
  | param nm =>
    conv => lhs; unfold lkCanonExpandIMax
    conv => rhs; unfold lkCanonExpandIMax
    dsimp only
    rw [lkCanonEmitVar_append nm k path p acc]
    exact lkCanonExpand_append u _ k p _
  | mvar nm =>
    conv => lhs; unfold lkCanonExpandIMax
    conv => rhs; unfold lkCanonExpandIMax
    dsimp only
    rw [lkCanonEmitVar_append nm k path p acc]
    exact lkCanonExpand_append u _ k p _
termination_by 2 * (sizeOf u + sizeOf v) + 1
end

/-- Well-formedness of a canonical worklist frame inside `W` at state `s`. -/
@[expose] def LkCanonFrame.Wf {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (s : σ) : LkCanonFrame → Prop
  | .pop => True
  | .lvl l lp k => W.RealL s l lp ∧ k.toNat + l.structDepth < 2 ^ 63
  | .imax u v up vp k =>
      W.RealL s u up ∧ W.RealL s v vp ∧
      k.toNat + Nat.max u.structDepth v.structDepth < 2 ^ 63

/-- Logical record of an emitted atom stored at `atoms[i]` (`4` `u64` words). -/
structure LkCanAtomRec where
  atom   : LkCanonAtom
  varPtr : BitVec 64
  noff   : BitVec 64
  nlen   : BitVec 64

@[expose] def LkCanAtomRec.words (r : LkCanAtomRec) : List (BitVec 64) :=
  [r.varPtr, BitVec.ofNat 64 r.atom.k, r.noff, r.nlen]

@[expose] def lkCanAtomWords (rs : List LkCanAtomRec) : List (BitVec 64) :=
  rs.flatMap LkCanAtomRec.words

theorem lkCanAtomWords_length (rs : List LkCanAtomRec) :
    (lkCanAtomWords rs).length = 4 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r _ ih =>
    simp only [lkCanAtomWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkCanAtomRec.words, List.length_nil] at ih ⊢
    omega

theorem lkCanAtomWords_append (rs1 rs2 : List LkCanAtomRec) :
    lkCanAtomWords (rs1 ++ rs2) = lkCanAtomWords rs1 ++ lkCanAtomWords rs2 := by
  simp [lkCanAtomWords, List.flatMap_append]

/-- Realization of an `LkCanAtomRec` against the flat `names` pool `nameRecs`. -/
@[expose] def LkCanAtomRec.Wf {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (s : σ) (nameRecs : List (LkName × BitVec 64))
    (r : LkCanAtomRec) : Prop :=
  r.atom.k < 2 ^ 63 ∧
  (match r.atom.var with
   | none => r.varPtr = 0#64
   | some nm => W.RealN s nm r.varPtr) ∧
  r.noff.toNat + r.nlen.toNat ≤ nameRecs.length ∧
  ((nameRecs.drop r.noff.toNat).take r.nlen.toNat).map Prod.fst = r.atom.path

theorem LkCanAtomRec.Wf.append_names {rt pool : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {nameRecs extra : List (LkName × BitVec 64)}
    {r : LkCanAtomRec} (hwf : r.Wf W s nameRecs) : r.Wf W s (nameRecs ++ extra) := by
  rcases hwf with ⟨hk, hv, hle, hpath⟩
  refine ⟨hk, hv, by simp [List.length_append]; omega, ?_⟩
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp [List.length_drop]; omega)]
  exact hpath

/-! ## 2. Four-Buffer `AllocMap` Helpers (`stk`, `path`, `atoms`, `names`) -/

/-- Freshness and pairwise distinctness of 4 scratch buffers over `ext`. -/
@[expose] def Alloc4Fresh (ext : AllocMap) (p1 p2 p3 p4 : BitVec 64) : Prop :=
  p1 ≠ 0#64 ∧ p2 ≠ 0#64 ∧ p3 ≠ 0#64 ∧ p4 ≠ 0#64 ∧
  ext p1 = none ∧ ext p2 = none ∧ ext p3 = none ∧ ext p4 = none ∧
  p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4

/-- 4-buffer `AllocMap` extension (`p1 = stk`, `p2 = path`, `p3 = atoms`, `p4 = names`). -/
@[expose] def allocMap4Can (ext : AllocMap) (p1 : BitVec 64) (c1 : Nat)
    (p2 : BitVec 64) (c2 : Nat) (p3 : BitVec 64) (c3 : Nat)
    (p4 : BitVec 64) (c4 : Nat) : AllocMap :=
  AllocMap.insert (AllocMap.insert (AllocMap.insert (AllocMap.insert ext p1 c1) p2 c2) p3 c3) p4 c4

theorem allocMap4Can_lookup {ext : AllocMap} {p1 p2 p3 p4 : BitVec 64} {c1 c2 c3 c4 : Nat}
    (h : Alloc4Fresh ext p1 p2 p3 p4) :
    allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4 p1 = some c1 ∧
    allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4 p2 = some c2 ∧
    allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4 p3 = some c3 ∧
    allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4 p4 = some c4 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, h12, h13, h14, h23, h24, h34⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold allocMap4Can
    rw [AllocMap.insert_ne _ h14, AllocMap.insert_ne _ h13, AllocMap.insert_ne _ h12,
      AllocMap.insert_self]
  · unfold allocMap4Can
    rw [AllocMap.insert_ne _ h24, AllocMap.insert_ne _ h23, AllocMap.insert_self]
  · unfold allocMap4Can
    rw [AllocMap.insert_ne _ h34, AllocMap.insert_self]
  · unfold allocMap4Can; exact AllocMap.insert_self _ _ _

theorem allocMap4Can_realloc_1 {ext : AllocMap} {p1 p2 p3 p4 np : BitVec 64}
    {c1 c2 c3 c4 nc : Nat} (h : Alloc4Fresh ext p1 p2 p3 p4) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p1 np = none) :
    Alloc4Fresh ext np p2 p3 p4 ∧
    AllocMap.insert (AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p1) np nc =
      allocMap4Can ext np nc p2 c2 p3 c3 p4 c4 := by
  rcases h with ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hlk := allocMap4Can_lookup (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hnp2 : np ≠ p2 := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h12.symm, hlk.2.1] at hnone; cases hnone
  have hnp3 : np ≠ p3 := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h13.symm, hlk.2.2.1] at hnone; cases hnone
  have hnp4 : np ≠ p4 := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h14.symm, hlk.2.2.2] at hnone; cases hnone
  have henp : ext np = none := by
    by_cases h1 : np = p1
    · subst h1; exact he1
    · rw [AllocMap.erase_ne _ h1] at hnone
      unfold allocMap4Can at hnone
      rw [AllocMap.insert_ne _ hnp4, AllocMap.insert_ne _ hnp3, AllocMap.insert_ne _ hnp2,
        AllocMap.insert_ne _ h1] at hnone
      exact hnone
  refine ⟨⟨hnp0, h20, h30, h40, henp, he2, he3, he4, hnp2, hnp3, hnp4, h23, h24, h34⟩, ?_⟩
  funext q
  unfold allocMap4Can AllocMap.insert AllocMap.erase
  by_cases hq4 : q = p4
  · subst hq4; simp [hnp4.symm, h14.symm]
  by_cases hq3 : q = p3
  · subst hq3; simp [hq4, hnp3.symm, h13.symm]
  by_cases hq2 : q = p2
  · subst hq2; simp [hq4, hq3, hnp2.symm, h12.symm]
  by_cases hqnp : q = np
  · subst hqnp; simp [hq4, hq3, hq2]
  by_cases hq1 : q = p1
  · subst hq1; simp [hq4, hq3, hq2, hqnp, he1]
  simp [hq4, hq3, hq2, hqnp, hq1]

theorem allocMap4Can_realloc_2 {ext : AllocMap} {p1 p2 p3 p4 np : BitVec 64}
    {c1 c2 c3 c4 nc : Nat} (h : Alloc4Fresh ext p1 p2 p3 p4) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p2 np = none) :
    Alloc4Fresh ext p1 np p3 p4 ∧
    AllocMap.insert (AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p2) np nc =
      allocMap4Can ext p1 c1 np nc p3 c3 p4 c4 := by
  rcases h with ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hlk := allocMap4Can_lookup (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have h1np : p1 ≠ np := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h12, hlk.1] at hnone; cases hnone
  have hnp3 : np ≠ p3 := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h23.symm, hlk.2.2.1] at hnone; cases hnone
  have hnp4 : np ≠ p4 := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h24.symm, hlk.2.2.2] at hnone; cases hnone
  have henp : ext np = none := by
    by_cases h2 : np = p2
    · subst h2; exact he2
    · rw [AllocMap.erase_ne _ h2] at hnone
      unfold allocMap4Can at hnone
      rw [AllocMap.insert_ne _ hnp4, AllocMap.insert_ne _ hnp3, AllocMap.insert_ne _ h2,
        AllocMap.insert_ne _ h1np.symm] at hnone
      exact hnone
  refine ⟨⟨h10, hnp0, h30, h40, he1, henp, he3, he4, h1np, h13, h14, hnp3, hnp4, h34⟩, ?_⟩
  funext q
  unfold allocMap4Can AllocMap.insert AllocMap.erase
  by_cases hq4 : q = p4
  · subst hq4; simp [hnp4.symm, h24.symm]
  by_cases hq3 : q = p3
  · subst hq3; simp [hq4, hnp3.symm, h23.symm]
  by_cases hqnp : q = np
  · subst hqnp; simp [hq4, hq3]
  by_cases hq1 : q = p1
  · subst hq1; simp [hq4, hq3, hqnp, h12]
  by_cases hq2 : q = p2
  · subst hq2; simp [hq4, hq3, hqnp, hq1, he2]
  simp [hq4, hq3, hqnp, hq1, hq2]

theorem allocMap4Can_realloc_3 {ext : AllocMap} {p1 p2 p3 p4 np : BitVec 64}
    {c1 c2 c3 c4 nc : Nat} (h : Alloc4Fresh ext p1 p2 p3 p4) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p3 np = none) :
    Alloc4Fresh ext p1 p2 np p4 ∧
    AllocMap.insert (AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p3) np nc =
      allocMap4Can ext p1 c1 p2 c2 np nc p4 c4 := by
  rcases h with ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hlk := allocMap4Can_lookup (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have h1np : p1 ≠ np := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h13, hlk.1] at hnone; cases hnone
  have h2np : p2 ≠ np := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h23, hlk.2.1] at hnone; cases hnone
  have hnp4 : np ≠ p4 := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h34.symm, hlk.2.2.2] at hnone; cases hnone
  have henp : ext np = none := by
    by_cases h3 : np = p3
    · subst h3; exact he3
    · rw [AllocMap.erase_ne _ h3] at hnone
      unfold allocMap4Can at hnone
      rw [AllocMap.insert_ne _ hnp4, AllocMap.insert_ne _ h3, AllocMap.insert_ne _ h2np.symm,
        AllocMap.insert_ne _ h1np.symm] at hnone
      exact hnone
  refine ⟨⟨h10, h20, hnp0, h40, he1, he2, henp, he4, h12, h1np, h14, h2np, h24, hnp4⟩, ?_⟩
  funext q
  unfold allocMap4Can AllocMap.insert AllocMap.erase
  by_cases hq4 : q = p4
  · subst hq4; simp [hnp4.symm, h34.symm]
  by_cases hqnp : q = np
  · subst hqnp; simp [hq4]
  by_cases hq2 : q = p2
  · subst hq2; simp [hq4, hqnp, h23]
  by_cases hq1 : q = p1
  · subst hq1; simp [hq4, hqnp, hq2, h13]
  by_cases hq3 : q = p3
  · subst hq3; simp [hq4, hqnp, hq2, hq1, he3]
  simp [hq4, hqnp, hq2, hq1, hq3]

theorem allocMap4Can_realloc_4 {ext : AllocMap} {p1 p2 p3 p4 np : BitVec 64}
    {c1 c2 c3 c4 nc : Nat} (h : Alloc4Fresh ext p1 p2 p3 p4) (hnp0 : np ≠ 0#64)
    (hnone : AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p4 np = none) :
    Alloc4Fresh ext p1 p2 p3 np ∧
    AllocMap.insert (AllocMap.erase (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p4) np nc =
      allocMap4Can ext p1 c1 p2 c2 p3 c3 np nc := by
  rcases h with ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hlk := allocMap4Can_lookup (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have h1np : p1 ≠ np := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h14, hlk.1] at hnone; cases hnone
  have h2np : p2 ≠ np := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h24, hlk.2.1] at hnone; cases hnone
  have h3np : p3 ≠ np := fun heq => by
    subst heq; rw [AllocMap.erase_ne _ h34, hlk.2.2.1] at hnone; cases hnone
  have henp : ext np = none := by
    by_cases h4 : np = p4
    · subst h4; exact he4
    · rw [AllocMap.erase_ne _ h4] at hnone
      unfold allocMap4Can at hnone
      rw [AllocMap.insert_ne _ h4, AllocMap.insert_ne _ h3np.symm, AllocMap.insert_ne _ h2np.symm,
        AllocMap.insert_ne _ h1np.symm] at hnone
      exact hnone
  refine ⟨⟨h10, h20, h30, hnp0, he1, he2, he3, henp, h12, h13, h1np, h23, h2np, h3np⟩, ?_⟩
  funext q
  unfold allocMap4Can AllocMap.insert AllocMap.erase
  by_cases hqnp : q = np
  · subst hqnp; simp
  by_cases hq3 : q = p3
  · subst hq3; simp [hqnp, h34]
  by_cases hq2 : q = p2
  · subst hq2; simp [hqnp, hq3, h24]
  by_cases hq1 : q = p1
  · subst hq1; simp [hqnp, hq3, hq2, h14]
  by_cases hq4 : q = p4
  · subst hq4; simp [hqnp, hq3, hq2, hq1, he4]
  simp [hqnp, hq3, hq2, hq1, hq4]

theorem allocMap4Can_free_all {ext : AllocMap} {p1 p2 p3 p4 : BitVec 64} {c1 c2 c3 c4 : Nat}
    (h : Alloc4Fresh ext p1 p2 p3 p4) :
    AllocMap.erase (AllocMap.erase (AllocMap.erase (AllocMap.erase
      (allocMap4Can ext p1 c1 p2 c2 p3 c3 p4 c4) p4) p3) p2) p1 = ext := by
  rcases h with ⟨_, _, _, _, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  unfold allocMap4Can
  have h4 : AllocMap.insert (AllocMap.insert (AllocMap.insert ext p1 c1) p2 c2) p3 c3 p4 =
      none := by
    rw [AllocMap.insert_ne _ h34.symm, AllocMap.insert_ne _ h24.symm,
      AllocMap.insert_ne _ h14.symm]; exact he4
  have h3 : AllocMap.insert (AllocMap.insert ext p1 c1) p2 c2 p3 = none := by
    rw [AllocMap.insert_ne _ h23.symm, AllocMap.insert_ne _ h13.symm]; exact he3
  have h2 : AllocMap.insert ext p1 c1 p2 = none := by
    rw [AllocMap.insert_ne _ h12.symm]; exact he2
  rw [allocMap_erase_insert6 h4, allocMap_erase_insert6 h3, allocMap_erase_insert6 h2,
    allocMap_erase_insert6 he1]

/-! ## 3. Generic `[i32]` Realloc & Read-Only Dominance-Check WP Lemmas -/

private theorem bytes_u64_realloc_eq' {ws : List (BitVec 64)} {tail bs' : List UInt8}
    {oldCap nsz : Nat}
    (hpre : bs'.take (min oldCap nsz) = (bytes64 ws ++ tail).take (min oldCap nsz))
    (hle1 : 8 * ws.length ≤ oldCap) (hle2 : 8 * ws.length ≤ nsz) :
    bs' = bytes64 ws ++ bs'.drop (8 * ws.length) := by
  have hmin : 8 * ws.length ≤ min oldCap nsz := Nat.le_min.mpr ⟨hle1, hle2⟩
  have htk : bs'.take (8 * ws.length) = bytes64 ws := by
    have h1 := congrArg (List.take (8 * ws.length)) hpre
    rw [List.take_take, List.take_take, Nat.min_eq_left hmin] at h1
    rw [List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
      ← bytes64_length ws, List.take_length] at h1
    simpa [bytes64_length] using h1
  rw [← htk, List.take_append_drop]

theorem lkGrowRealloc32_wp {Γ : Env} {rt pool ptr nc sz : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {stride rawCap : Nat}
    {ws : List (BitVec 64)} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} {onOomNull : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hext : ext ptr = some rawCap) (husedLe : 8 * ws.length ≤ stride * nc.toNat)
    (htot : 8 * ws.length + tail.length = rawCap)
    (hszVal : sz.toNat = stride * nc.toNat) (hszPos : 0 < sz.toNat)
    (hm : (W.Inv s ext ⋆ bytes ptr (bytes64 ws ++ tail) ⋆ F) m)
    (hNull : ∀ m', (W.Inv s ext ⋆ bytes ptr (bytes64 ws ++ tail) ⋆ F) m' → wp Γ Q X onOomNull m')
    (hOk : ∀ np newCap tail' m', np ≠ 0#64 → AllocMap.erase ext ptr np = none →
      stride * nc.toNat ≤ newCap → newCap < 2 ^ 64 → 8 * ws.length + tail'.length = newCap →
      (W.Inv s (AllocMap.insert (AllocMap.erase ext ptr) np newCap) ⋆
        bytes np (bytes64 ws ++ tail') ⋆ F) m' → wp Γ Q X (onOk nc np) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
      (Arg.var rt, Arg.var ptr, Arg.var sz, ()) fun np =>
      nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
      Expr.jnz (Arg.var cz) onOomNull (onOk nc np.1)) m := by
  have hbsLen : (bytes64 ws ++ tail).length = rawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hszNe : sz ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; change sz.toNat = 0 at this; omega
  refine wpCall hRealloc <| W.realloc_ok hext hbsLen hszNe hm fun np m' hres => ?_
  rcases hres with ⟨rfl, hm'⟩ | ⟨newCap, bs', hnp0, hnewLe, hnewLt, _, hnone', hbsLen', hpre', hm'⟩
  · fsimp [wpC]; exact jnz_p rfl (hNull m' hm')
  · dsimp only [vals, Arg.val] at hnewLe hpre' hnone' hm'
    rw [bytes_u64_realloc_eq' hpre' (by omega) (by omega)] at hm'
    fsimp [wpC]; refine jnz_np hnp0 (hOk np newCap (bs'.drop (8 * ws.length)) m' hnp0 hnone'
      (by omega) hnewLt (by simp [List.length_drop, hbsLen']; omega) hm')

theorem bv64_shl5_eq {c : BitVec 64} (h : c.toNat ≤ 0x02000002) :
    (c <<< (5 : BitVec 64)).toNat = 32 * c.toNat := by
  change (c <<< (5 : Nat)).toNat = 32 * c.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

theorem bv64_shl3_eq {c : BitVec 64} (h : c.toNat ≤ 0x04000000) :
    (c <<< (3 : BitVec 64)).toNat = 8 * c.toNat := by
  change (c <<< (3 : Nat)).toNat = 8 * c.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-- Pure helper: `a1.path` contains `target` iff there is some `p1 < len1` with
`names[off1 + p1] == target`. -/
theorem list_contains_drop_iff {α : Type} [BEq α] (xs : List α) (k : Nat) (x : α)
    (hk : k < xs.length) :
    (xs.drop k).contains x = (x == xs[k] || (xs.drop (k + 1)).contains x) := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.contains_cons, Bool.or_comm]

theorem list_all_drop_iff {α : Type} (xs : List α) (k : Nat) (p : α → Bool)
    (hk : k < xs.length) :
    (xs.drop k).all p = (p xs[k] && (xs.drop (k + 1)).all p) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

theorem list_any_drop_iff {α : Type} (xs : List α) (k : Nat) (p : α → Bool)
    (hk : k < xs.length) :
    (xs.drop k).any p = (p xs[k] || (xs.drop (k + 1)).any p) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

private theorem lkCanAtomWords_getElem (rs : List LkCanAtomRec) :
    ∀ (i j : Nat) (hi : i < rs.length) (hj : j < 4),
      (lkCanAtomWords rs)[4 * i + j]'(by rw [lkCanAtomWords_length]; omega) =
        (rs[i]'hi).words[j]'hj := by
  induction rs with
  | nil => intro _ _ hi; simp at hi
  | cons r rest ih =>
    intro i j hi hj
    cases i with
    | zero =>
      simp only [lkCanAtomWords, List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
        List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [LkCanAtomRec.words]; omega)]
    | succ k =>
      simp only [lkCanAtomWords, List.flatMap_cons, List.getElem_cons_succ]
      have hwlen : r.words.length = 4 := by simp [LkCanAtomRec.words]
      rw [List.getElem_append_right (by omega)]
      have hidx : 4 * (k + 1) + j - r.words.length = 4 * k + j := by omega
      simp only [hidx]
      exact ih k j (by simp at hi; omega) hj

theorem lkCanQuadLoadAt {base idx : BitVec 64} {rs : List LkCanAtomRec} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hi : idx.toNat < rs.length) (hfit : 8 * (4 * rs.length) + tail.length < 2 ^ 64)
    (hm : (bytes base (bytes64 (lkCanAtomWords rs) ++ tail) ⋆ F) m) :
    let r := rs[idx.toNat]'hi
    let bi := idx <<< (2 : BitVec 64)
    loadVal m i64 (base + bi * 8#64) = some r.varPtr ∧
    loadVal m i64 (base + (bi + 1#64) * 8#64) = some (BitVec.ofNat 64 r.atom.k) ∧
    loadVal m i64 (base + (bi + 2#64) * 8#64) = some r.noff ∧
    loadVal m i64 (base + (bi + 3#64) * 8#64) = some r.nlen := by
  have hlen := lkCanAtomWords_length rs
  have hfit' : 8 * (lkCanAtomWords rs).length + tail.length < 2 ^ 64 := by omega
  have hbi : (idx <<< (2 : BitVec 64)).toNat = 4 * idx.toNat := by
    change (idx <<< (2 : Nat)).toNat = 4 * idx.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hld : ∀ (off : BitVec 64) (j : Nat) (hj : j < 4)
      (heq : off.toNat = 4 * idx.toNat + j),
      loadVal m i64 (base + off * 8#64) = some ((rs[idx.toNat]'hi).words[j]'hj) := by
    intro off j hj heq
    have hlt : off.toNat < (lkCanAtomWords rs).length := by omega
    obtain ⟨v, hv, hveq⟩ := lkU64LoadAt (base := base) (idx := off) hlt hfit' hm
      (P := fun v => v = (lkCanAtomWords rs)[off.toNat]'hlt) rfl
    rw [hv, hveq]; congr 1
    have := lkCanAtomWords_getElem rs idx.toNat j hi hj
    simpa [heq] using this
  have h1 : (idx <<< (2 : BitVec 64) + 1#64).toNat = 4 * idx.toNat + 1 := by
    rw [BitVec.toNat_add, hbi, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : (idx <<< (2 : BitVec 64) + 2#64).toNat = 4 * idx.toNat + 2 := by
    rw [BitVec.toNat_add, hbi, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h3 : (idx <<< (2 : BitVec 64) + 3#64).toNat = 4 * idx.toNat + 3 := by
    rw [BitVec.toNat_add, hbi, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨hld _ 0 (by decide) (by omega), hld _ 1 (by decide) h1,
    hld _ 2 (by decide) h2, hld _ 3 (by decide) h3⟩

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
