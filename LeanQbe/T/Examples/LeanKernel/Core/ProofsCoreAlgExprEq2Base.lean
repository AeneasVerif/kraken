/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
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
# Shared Base Infrastructure for `lk_expr_eq_core` (`ProofsCoreAlgExprEq2Base.lean`)

Zero-`sorry`, `<= std3`, `framecalc.check true` helper module backing
`ProofsCoreAlgExprEq2.lean`:
1. Pure 3-word stack model (`LkEqItem`, `lkEqPairsOk`, `LkEqMarksOk`, `lkEqStackWeight`) and
   deferred-memoization push/pop soundness lemmas.
2. `LkLevelMemDet` / `LkLiteralMemAt` determinism and framed `wp` call-lift helpers for all
   read-only helpers called by `lk_expr_eq_core`.
3. `EqPsetBuf` + `eqStkLive` + `EqStkWf` + `PsetEqInv` + `lk_pset_{init,contains,insert,destroy}`
   and cleanup/OOM helpers.
4. 3-word (`24` B/entry) stack push, pop, and realloc (`+2`, `+3`, `==`) WP step helpers.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure 3-Word Stack Model & Deferred-Memoization Invariant -/

/-- Ghost entry on `lk_expr_eq_core`'s 3-word (`pa, pb, kind`) worklist stack:
`pair` (`kind = 0`) is a pending comparison pair; `mark` (`kind = 1`) is a deferred memoization
marker to insert `(pa, pb)` into `ps` once all obligations above it succeed. -/
inductive LkEqItem where
  | pair (pa pb : BitVec 64) (ea eb : LkExpr)
  | mark (pa pb : BitVec 64) (ea eb : LkExpr)

@[expose] def LkEqItem.words : LkEqItem → List (BitVec 64)
  | .pair pa pb _ _ => [pa, pb, 0#64]
  | .mark pa pb _ _ => [pa, pb, 1#64]

@[expose] def lkTriWords : List LkEqItem → List (BitVec 64)
  | [] => []
  | x :: xs => x.words ++ lkTriWords xs

theorem lkTriWords_length (st : List LkEqItem) : (lkTriWords st).length = 3 * st.length := by
  induction st with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [lkTriWords, LkEqItem.words, ih] <;> omega

theorem lkTriWords_append (s1 s2 : List LkEqItem) :
    lkTriWords (s1 ++ s2) = lkTriWords s1 ++ lkTriWords s2 := by
  induction s1 with
  | nil => rfl
  | cons x xs ih => simp [lkTriWords, ih, List.append_assoc]

@[expose] def lkEqPairsOk (cmpBi : Bool) : List LkEqItem → Bool
  | [] => true
  | .pair _ _ ea eb :: rest => ea.eqWith cmpBi eb && lkEqPairsOk cmpBi rest
  | .mark _ _ _ _ :: rest => lkEqPairsOk cmpBi rest

theorem lkEqPairsOk_append (cmpBi : Bool) (s1 s2 : List LkEqItem) :
    lkEqPairsOk cmpBi (s1 ++ s2) = (lkEqPairsOk cmpBi s1 && lkEqPairsOk cmpBi s2) := by
  induction s1 with
  | nil => simp [lkEqPairsOk]
  | cons x xs ih => cases x <;> simp [lkEqPairsOk, ih, Bool.and_assoc]

/-- Deferred-memoization soundness invariant on bottom-to-top stack `st` relative to the truth
value `extra` of all work above `st` (e.g. `curA.eqWith cmpBi curB`, or `true` in the pop loop):
every `.mark _ _ ma mb` is implied by `extra = true` and all pending `.pair`s strictly above it. -/
@[expose] def LkEqMarksOk (cmpBi : Bool) (extra : Bool) : List LkEqItem → Prop
  | [] => True
  | .pair _ _ _ _ :: rest => LkEqMarksOk cmpBi extra rest
  | .mark _ _ ma mb :: rest =>
      (extra = true → lkEqPairsOk cmpBi rest = true → ma.eqWith cmpBi mb = true) ∧
      LkEqMarksOk cmpBi extra rest

theorem lkEqMarksOk_append (cmpBi : Bool) (extra : Bool) (s1 s2 : List LkEqItem) :
    LkEqMarksOk cmpBi extra (s1 ++ s2) ↔
      LkEqMarksOk cmpBi (extra && lkEqPairsOk cmpBi s2) s1 ∧ LkEqMarksOk cmpBi extra s2 := by
  induction s1 with
  | nil => simp [LkEqMarksOk]
  | cons x xs ih =>
    cases x with
    | pair _ _ _ _ => exact ih
    | mark _ _ ma mb =>
      simp only [List.cons_append, LkEqMarksOk, lkEqPairsOk_append, ih, Bool.and_eq_true]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨fun ⟨he, h2t⟩ hxt => h1 he ⟨hxt, h2t⟩, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun he ⟨hxt, h2t⟩ => h1 ⟨he, h2t⟩ hxt, h2, h3⟩

theorem lkEqMarksOk_of_no_marks (cmpBi : Bool) (extra : Bool) (xs : List LkEqItem)
    (hno : ∀ x ∈ xs, match x with | .mark _ _ _ _ => False | .pair _ _ _ _ => True) :
    LkEqMarksOk cmpBi extra xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases x with
    | pair _ _ _ _ => exact ih fun y hy => hno y (List.mem_cons_of_mem _ hy)
    | mark _ _ _ _ => exact False.elim (hno _ List.mem_cons_self)

@[expose] def lkEqItemWeight : LkEqItem → Nat
  | .pair _ _ ea eb => lkExprSize ea + lkExprSize eb
  | .mark _ _ _ _ => 1

@[expose] def lkEqStackWeight : List LkEqItem → Nat
  | [] => 0
  | x :: xs => lkEqItemWeight x + lkEqStackWeight xs

theorem lkEqStackWeight_append (s1 s2 : List LkEqItem) :
    lkEqStackWeight (s1 ++ s2) = lkEqStackWeight s1 + lkEqStackWeight s2 := by
  induction s1 with
  | nil => simp [lkEqStackWeight]
  | cons _ _ ih => simp [lkEqStackWeight, ih, Nat.add_assoc]

@[expose] def EqStackMem (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
    (mR : Mem 64) (st : List LkEqItem) : Prop :=
  ∀ item ∈ st, match item with
    | .pair pa pb ea eb | .mark pa pb ea eb =>
      lkExprMemAt NatAt IntAt mR ea pa ∧ lkExprMemAt NatAt IntAt mR eb pb

theorem lkEqStack_push_step {cmpBi target : Bool} {ca cb : BitVec 64}
    {curA curB nextA nextB : LkExpr} {st children : List LkEqItem} (pushMark : Bool)
    (hMarks : LkEqMarksOk cmpBi (curA.eqWith cmpBi curB) st)
    (hInv : (curA.eqWith cmpBi curB && lkEqPairsOk cmpBi st) = target)
    (hDecomp : curA.eqWith cmpBi curB = (nextA.eqWith cmpBi nextB && lkEqPairsOk cmpBi children))
    (hNoMarks : ∀ x ∈ children, match x with | .mark _ _ _ _ => False | .pair _ _ _ _ => True) :
    let st' := st ++ (if pushMark then [.mark ca cb curA curB] else []) ++ children
    LkEqMarksOk cmpBi (nextA.eqWith cmpBi nextB) st' ∧
    (nextA.eqWith cmpBi nextB && lkEqPairsOk cmpBi st') = target := by
  dsimp only
  let optM : List LkEqItem := if pushMark then [.mark ca cb curA curB] else []
  have hOptPairs : lkEqPairsOk cmpBi optM = true := by cases pushMark <;> rfl
  have hOptMarks : LkEqMarksOk cmpBi (curA.eqWith cmpBi curB) optM := by
    cases pushMark
    · trivial
    · exact ⟨fun h _ => h, trivial⟩
  constructor
  · rw [lkEqMarksOk_append]
    refine ⟨?_, lkEqMarksOk_of_no_marks cmpBi _ children hNoMarks⟩
    rw [← hDecomp, lkEqMarksOk_append, hOptPairs, Bool.and_true]
    exact ⟨hMarks, hOptMarks⟩
  · rw [lkEqPairsOk_append, lkEqPairsOk_append, hOptPairs, Bool.and_true]
    rw [← hInv, hDecomp]
    cases nextA.eqWith cmpBi nextB <;> cases lkEqPairsOk cmpBi st <;>
      cases lkEqPairsOk cmpBi children <;> rfl

theorem lkEqStack_pop_mark {cmpBi target : Bool} {pa pb : BitVec 64} {ma mb : LkExpr}
    {stInit : List LkEqItem}
    (hMarks : LkEqMarksOk cmpBi true (stInit ++ [.mark pa pb ma mb]))
    (hInv : lkEqPairsOk cmpBi (stInit ++ [.mark pa pb ma mb]) = target) :
    ma.eqWith cmpBi mb = true ∧
    LkEqMarksOk cmpBi true stInit ∧
    lkEqPairsOk cmpBi stInit = target ∧
    lkEqStackWeight stInit < lkEqStackWeight (stInit ++ [.mark pa pb ma mb]) := by
  rw [lkEqMarksOk_append] at hMarks
  simp only [lkEqPairsOk, Bool.and_true, LkEqMarksOk] at hMarks
  rw [lkEqPairsOk_append] at hInv; simp only [lkEqPairsOk, Bool.and_true] at hInv
  refine ⟨hMarks.2.1 trivial trivial, hMarks.1, hInv, ?_⟩
  rw [lkEqStackWeight_append]; simp only [lkEqStackWeight, lkEqItemWeight]; omega

theorem lkEqStack_pop_pair {cmpBi target : Bool} {pa pb : BitVec 64} {ea eb : LkExpr}
    {stInit : List LkEqItem}
    (hMarks : LkEqMarksOk cmpBi true (stInit ++ [.pair pa pb ea eb]))
    (hInv : lkEqPairsOk cmpBi (stInit ++ [.pair pa pb ea eb]) = target) :
    LkEqMarksOk cmpBi (ea.eqWith cmpBi eb) stInit ∧
    (ea.eqWith cmpBi eb && lkEqPairsOk cmpBi stInit) = target ∧
    lkExprSize ea + lkExprSize eb + lkEqStackWeight stInit =
      lkEqStackWeight (stInit ++ [.pair pa pb ea eb]) := by
  rw [lkEqMarksOk_append] at hMarks
  simp only [lkEqPairsOk, Bool.and_true, Bool.true_and] at hMarks
  rw [lkEqPairsOk_append] at hInv; simp only [lkEqPairsOk, Bool.and_true] at hInv
  refine ⟨hMarks.1, by rw [Bool.and_comm]; exact hInv, ?_⟩
  rw [lkEqStackWeight_append]; simp only [lkEqStackWeight, lkEqItemWeight]; omega

theorem lkExpr_eqWith_false_of_hash_ne {cmpBi : Bool} {ea eb : LkExpr}
    (h : lkDataHash ea.data ≠ lkDataHash eb.data) : ea.eqWith cmpBi eb = false := by
  cases heq : ea.eqWith cmpBi eb with
  | false => rfl
  | true => exact absurd (lkExpr_eqWith_hash cmpBi ea eb heq) h

theorem lkExpr_eqWith_false_of_tag_ne {cmpBi : Bool} {ea eb : LkExpr}
    (h : lkExprTag ea ≠ lkExprTag eb) : ea.eqWith cmpBi eb = false := by
  cases ea <;> cases eb <;> first | rfl | exact absurd rfl h

theorem lkBinderInfo_toU8_w32_eq_iff (a b : LkBinderInfo) :
    a.toU8.setWidth 32 = b.toU8.setWidth 32 ↔ a = b := by
  cases a <;> cases b <;> decide

theorem lkNondep_w32_eq_iff (a b : Bool) :
    (if a then 1#8 else 0#8).setWidth 32 = (if b then 1#8 else 0#8).setWidth 32 ↔ a = b := by
  cases a <;> cases b <;> decide

theorem lkExprTag_cases (e : LkExpr) :
    lkExprTag e = 0#32 ∨ lkExprTag e = 1#32 ∨ lkExprTag e = 2#32 ∨ lkExprTag e = 3#32 ∨
    lkExprTag e = 4#32 ∨ lkExprTag e = 5#32 ∨ lkExprTag e = 6#32 ∨ lkExprTag e = 7#32 ∨
    lkExprTag e = 8#32 ∨ lkExprTag e = 9#32 ∨ lkExprTag e = 10#32 ∨ lkExprTag e = 11#32 := by
  cases e <;> simp [lkExprTag]

/-! ## 2. Determinism, Lifting, & Framed Call-Lift Helpers -/

private theorem eq2_c64_eq {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem eq2_c64_l2 {p v1 v2 : BitVec 64} {B1 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ B1 ⋆ R1) m) (h2 : (cell64 p v2 ⋆ B2 ⋆ R2) m) : v1 = v2 :=
  eq2_c64_eq (by fperm h1 : (cell64 p v1 ⋆ (B1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (B2 ⋆ R2)) m)

private theorem eq2_c64_r1 {p v1 v2 : BitVec 64} {A1 A2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ R1) m) (h2 : (A2 ⋆ cell64 p v2 ⋆ R2) m) : v1 = v2 :=
  eq2_c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ R2)) m)

private theorem eq2_c64_r2 {p v1 v2 : BitVec 64} {A1 B1 A2 B2 R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ R1) m) (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ R2) m) : v1 = v2 :=
  eq2_c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ R2)) m)

private theorem eq2_c64_r3 {p v1 v2 : BitVec 64} {A1 B1 C1 A2 B2 C2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ cell64 p v1 ⋆ B1 ⋆ C1 ⋆ R1) m)
    (h2 : (A2 ⋆ cell64 p v2 ⋆ B2 ⋆ C2 ⋆ R2) m) : v1 = v2 :=
  eq2_c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ R2)) m)

private theorem eq2_c64_m2 {p v1 v2 : BitVec 64} {A1 B1 C1 A2 B2 C2 R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (A1 ⋆ B1 ⋆ cell64 p v1 ⋆ C1 ⋆ R1) m)
    (h2 : (A2 ⋆ B2 ⋆ cell64 p v2 ⋆ C2 ⋆ R2) m) : v1 = v2 :=
  eq2_c64_eq (by fperm h1 : (cell64 p v1 ⋆ (A1 ⋆ B1 ⋆ C1 ⋆ R1)) m)
    (by fperm h2 : (cell64 p v2 ⋆ (A2 ⋆ B2 ⋆ C2 ⋆ R2)) m)

private theorem eq2_sep_h2 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (A ⋆ (B ⋆ R)) m := by fperm h

private theorem eq2_sep_h3 {A B C R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ R) m) :
    (A ⋆ (B ⋆ C ⋆ R)) m := by fperm h

private theorem eq2_sep_h4 {A B C D R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := by fperm h

private theorem eq2_c8_eq {p : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) p v1 ⋆ R1) m) (h2 : (cell (t := i8) p v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem eq2_hdr_tag_eq {p : BitVec 64} {h1 h2 : LeanObjHdr} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ F1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ F2) m) : h1.tag = h2.tag := by
  have hw : h1.toWord = h2.toWord := eq2_c64_eq hm1 hm2
  have ht1 := leanObjHdr_toWord_tag h1; have ht2 := leanObjHdr_toWord_tag h2
  rw [hw] at ht1
  have h64 : h1.tag.setWidth 64 = h2.tag.setWidth 64 := ht1.symm.trans ht2
  apply BitVec.eq_of_toNat_eq; have hn := congrArg BitVec.toNat h64
  have h1lt : h1.tag.toNat < 2 ^ 64 := Nat.lt_trans h1.tag.isLt (by decide)
  have h2lt : h2.tag.toNat < 2 ^ 64 := Nat.lt_trans h2.tag.isLt (by decide)
  simpa only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] using hn

private theorem eq2_str_det {p : BitVec 64} {sa sb : List UInt8} {m : Mem 64}
    (hsa : lkStringMemAt p sa m) (hsb : lkStringMemAt p sb m) : sa = sb := by
  rcases hsa with ⟨hla, F1, hm1⟩; rcases hsb with ⟨hlb, F2, hm2⟩
  have hsz := eq2_c64_l2 hm1 hm2
  have hlen : sa.length = sb.length := by
    have ht := congrArg BitVec.toNat hsz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hla, Nat.mod_eq_of_lt hlb] at ht
    omega
  exact List.ext_getElem hlen fun _ hk1 hk2 => by
    obtain ⟨_, hc1⟩ := bytes_get_cell hk1 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sa.length + 1)) ⋆ F1) (by fperm hm1)
    obtain ⟨_, hc2⟩ := bytes_get_cell hk2 (by omega)
      (F := cell64 (p + 8#64) (BitVec.ofNat 64 (sb.length + 1)) ⋆ F2) (by fperm hm2)
    exact UInt8.eq_of_toBitVec_eq (eq2_c8_eq hc1 hc2)

private theorem eq2_str_lift {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {p : BitVec 64} {s : List UInt8} (hs : lkStringMemAt p s mR) :
    lkStringMemAt p s m' :=
  let ⟨hlen, R, hm⟩ := hs; ⟨hlen, R ⋆ F, sep_eq_lift hm hF⟩

private theorem lkLevelMemAt_hdr {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {u : LkLevel} {p : BitVec 64} (hu : lkLevelMemAt NatAt m u p) :
    (u = .zero ∧ p = 1#64) ∨
    (isTaggedScalar p = false ∧ ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkLevelTag u ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) := by
  cases u with
  | zero => exact Or.inl ⟨rfl, hu⟩
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨hns, hdr, _, _, ht, _, hm, _⟩
    exact Or.inr ⟨hns, hdr, _, by rw [ht]; rfl, eq2_sep_h3 hm⟩
  | max _ _ | imax _ _ =>
    rcases hu with ⟨hns, hdr, _, _, _, ht, _, hm, _, _⟩
    exact Or.inr ⟨hns, hdr, _, by rw [ht]; rfl, eq2_sep_h4 hm⟩

theorem lkLevelMemDet_of_nat_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2) :
    LkLevelMemDet NatAt m := by
  have hNmDet := lkNameMemDet_of_nat_det (m := m) hNatDet
  intro p l1 l2 h1 h2
  induction l1 generalizing l2 p with
  | zero =>
    subst h1; rcases lkLevelMemAt_hdr h2 with ⟨rfl, _⟩ | ⟨hns, _⟩
    · rfl
    · exact absurd hns (by decide)
  | succ u1 ih =>
    rcases lkLevelMemAt_hdr h1 with ⟨hc, _⟩ | ⟨hns1, _, _, ht1, hm1'⟩
    · cases hc
    rcases lkLevelMemAt_hdr h2 with ⟨rfl, rfl⟩ | ⟨_, _, _, ht2, hm2'⟩
    · exact absurd hns1 (by decide)
    have htag : lkLevelTag (.succ u1) = lkLevelTag l2 := by
      rw [← ht1, ← ht2, eq2_hdr_tag_eq hm1' hm2']
    cases l2 <;> try (simp [lkLevelTag] at htag)
    rcases h1 with ⟨_, _, p1, _, _, _, hm1, hu1⟩; rcases h2 with ⟨_, _, p2, _, _, _, hm2, hu2⟩
    have hp : p1 = p2 := eq2_c64_r2 hm1 hm2
    subst hp; rw [ih p1 _ hu1 hu2]
  | max u1 v1 ihu ihv =>
    rcases lkLevelMemAt_hdr h1 with ⟨hc, _⟩ | ⟨hns1, _, _, ht1, hm1'⟩
    · cases hc
    rcases lkLevelMemAt_hdr h2 with ⟨rfl, rfl⟩ | ⟨_, _, _, ht2, hm2'⟩
    · exact absurd hns1 (by decide)
    have htag : lkLevelTag (.max u1 v1) = lkLevelTag l2 := by
      rw [← ht1, ← ht2, eq2_hdr_tag_eq hm1' hm2']
    cases l2 <;> try (simp [lkLevelTag] at htag)
    rcases h1 with ⟨_, _, p1, q1, _, _, _, hm1, hu1, hv1⟩
    rcases h2 with ⟨_, _, p2, q2, _, _, _, hm2, hu2, hv2⟩
    have hp : p1 = p2 := eq2_c64_r3 hm1 hm2
    have hq : q1 = q2 := eq2_c64_m2 hm1 hm2
    subst hp hq; rw [ihu p1 _ hu1 hu2, ihv q1 _ hv1 hv2]
  | imax u1 v1 ihu ihv =>
    rcases lkLevelMemAt_hdr h1 with ⟨hc, _⟩ | ⟨hns1, _, _, ht1, hm1'⟩
    · cases hc
    rcases lkLevelMemAt_hdr h2 with ⟨rfl, rfl⟩ | ⟨_, _, _, ht2, hm2'⟩
    · exact absurd hns1 (by decide)
    have htag : lkLevelTag (.imax u1 v1) = lkLevelTag l2 := by
      rw [← ht1, ← ht2, eq2_hdr_tag_eq hm1' hm2']
    cases l2 <;> try (simp [lkLevelTag] at htag)
    rcases h1 with ⟨_, _, p1, q1, _, _, _, hm1, hu1, hv1⟩
    rcases h2 with ⟨_, _, p2, q2, _, _, _, hm2, hu2, hv2⟩
    have hp : p1 = p2 := eq2_c64_r3 hm1 hm2
    have hq : q1 = q2 := eq2_c64_m2 hm1 hm2
    subst hp hq; rw [ihu p1 _ hu1 hu2, ihv q1 _ hv1 hv2]
  | param n1 =>
    rcases lkLevelMemAt_hdr h1 with ⟨hc, _⟩ | ⟨hns1, _, _, ht1, hm1'⟩
    · cases hc
    rcases lkLevelMemAt_hdr h2 with ⟨rfl, rfl⟩ | ⟨_, _, _, ht2, hm2'⟩
    · exact absurd hns1 (by decide)
    have htag : lkLevelTag (.param n1) = lkLevelTag l2 := by
      rw [← ht1, ← ht2, eq2_hdr_tag_eq hm1' hm2']
    cases l2 <;> try (simp [lkLevelTag] at htag)
    rcases h1 with ⟨_, _, p1, _, _, _, hm1, hn1⟩; rcases h2 with ⟨_, _, p2, _, _, _, hm2, hn2⟩
    have hp : p1 = p2 := eq2_c64_r2 hm1 hm2
    subst hp; rw [hNmDet _ _ p1 hn1 hn2]
  | mvar n1 =>
    rcases lkLevelMemAt_hdr h1 with ⟨hc, _⟩ | ⟨hns1, _, _, ht1, hm1'⟩
    · cases hc
    rcases lkLevelMemAt_hdr h2 with ⟨rfl, rfl⟩ | ⟨_, _, _, ht2, hm2'⟩
    · exact absurd hns1 (by decide)
    have htag : lkLevelTag (.mvar n1) = lkLevelTag l2 := by
      rw [← ht1, ← ht2, eq2_hdr_tag_eq hm1' hm2']
    cases l2 <;> try (simp [lkLevelTag] at htag)
    rcases h1 with ⟨_, _, p1, _, _, _, hm1, hn1⟩; rcases h2 with ⟨_, _, p2, _, _, _, hm2, hn2⟩
    have hp : p1 = p2 := eq2_c64_r2 hm1 hm2
    subst hp; rw [hNmDet _ _ p1 hn1 hn2]

theorem lkLiteralMemAt_det {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    (hNatDet : ∀ p k1 k2, NatAt p k1 → NatAt p k2 → k1 = k2)
    {p : BitVec 64} {la lb : LkLiteral}
    (ha : lkLiteralMemAt NatAt m la p) (hb : lkLiteralMemAt NatAt m lb p) : la = lb := by
  cases la <;> cases lb
  · rcases ha with ⟨_, _, np1, _, _, hm1, hn1⟩; rcases hb with ⟨_, _, np2, _, _, hm2, hn2⟩
    have hnp : np1 = np2 := eq2_c64_r1 hm1 hm2
    subst hnp; rw [hNatDet np1 _ _ hn1 hn2]
  · rcases ha with ⟨_, _, _, _, ht1, hm1, _⟩; rcases hb with ⟨_, _, _, _, ht2, hm2, _⟩
    have hteq := eq2_hdr_tag_eq (eq2_sep_h2 hm1) (eq2_sep_h2 hm2)
    rw [ht1, ht2] at hteq; exact absurd hteq (by decide)
  · rcases ha with ⟨_, _, _, _, ht1, hm1, _⟩; rcases hb with ⟨_, _, _, _, ht2, hm2, _⟩
    have hteq := eq2_hdr_tag_eq (eq2_sep_h2 hm1) (eq2_sep_h2 hm2)
    rw [ht1, ht2] at hteq; exact absurd hteq (by decide)
  · rcases ha with ⟨_, _, sp1, _, _, hm1, hs1⟩; rcases hb with ⟨_, _, sp2, _, _, hm2, hs2⟩
    have hsp : sp1 = sp2 := eq2_c64_r1 hm1 hm2
    subst hsp; rw [eq2_str_det hs1 hs2]

theorem lkListLevelMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') :
    ∀ {us : List LkLevel} {p : BitVec 64},
      lkListMemAt (fun q u => lkLevelMemAt NatAt mR u q) mR us p →
      lkListMemAt (fun q u => lkLevelMemAt NatAt m' u q) m' us p
  | [], _, h => h
  | _ :: _, _, h =>
    let ⟨hns, hdr, hp, tp, R, ht, hm, hu, hus⟩ := h
    ⟨hns, hdr, hp, tp, R ⋆ F, ht, sep_eq_lift hm hF, lkLevelMemAt_lift_m hF hu,
      lkListLevelMemAt_lift_m hF hus⟩

theorem eq2_cmp_t {P Q : Prop} {b : Bool} (hb : b = true) (h : P) :
    (b = true → P) ∧ (b = false → Q) :=
  ⟨fun _ => h, fun hf => absurd (hb.symm.trans hf) (by decide)⟩

theorem eq2_cmp_f {P Q : Prop} {b : Bool} (hb : b = false) (h : Q) :
    (b = true → P) ∧ (b = false → Q) :=
  ⟨fun ht => absurd (ht.symm.trans hb) (by decide), fun _ => h⟩

theorem eq2_wp_pass7 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J0 : Cont [i64, i64, i64, i64, i64, i32, i32]}
    {entry : Tup Cont [[i64, i64, i64, i64, i64, i32, i32]] → Expr Val Cont rs}
    (he : ∀ J : Cont [i64, i64, i64, i64, i64, i32, i32],
      (∀ v1 v2 v3 v4 v5 v6 v7 m',
        J0 (v1, v2, v3, v4, v5, v6, v7, ()) m' → J (v1, v2, v3, v4, v5, v6, v7, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64, i64, i32, i32]])
      (fun _ => .cons (fun p => .jump J0
        (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
         Arg.var p.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.fst,
         Arg.var p.snd.snd.snd.snd.snd.fst, Arg.var p.snd.snd.snd.snd.snd.snd.fst, ())) .nil)
      entry) m :=
  wp_join_state (ts := [i64, i64, i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2, ()))
    (fun s m' =>
      J0 (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2, ()) m')
    (fun _ _ _ h => h)
    (fun J hJ => he J fun v1 v2 v3 v4 v5 v6 v7 m' h => hJ (v1, v2, v3, v4, v5, v6, v7) m' h)

theorem eq2_wpGet {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (cell64 (p + off) v ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
      (Arg.var p, Arg.imm i, ()) k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  exact ⟨v, R ⋆ F, by rw [hoff]; exact sep_eq_lift hc hF, hk⟩

theorem eq2_wpHash {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {e : LkExpr} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec) (hF : (F ⋆ Eq mR) m')
    (he : lkExprMemAt NatAt IntAt mR e p)
    (hk : wp Γ Q X (k (lkDataHash e.data, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_hash" (Arg.var p, ()) k) m' := by
  apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
  exact lkExprMemAt_hash_lift hF he hk

theorem eq2_wpTag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {e : LkExpr} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hF : (F ⋆ Eq mR) m')
    (he : lkExprMemAt NatAt IntAt mR e p)
    (hk : wp Γ Q X (k (lkExprTag e, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, ()) k) m' := by
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  exact lkExprMemAt_tag_lift hF he hk

theorem eq2_wpIsExcl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} {e : LkExpr} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec) (hF : (F ⋆ Eq mR) m')
    (he : lkExprMemAt NatAt IntAt mR e p)
    (hk : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → wp Γ Q X (k (b, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_is_exclusive" (Arg.var p, ()) k) m' := by
  apply wp_call_of_spec; apply hExcl; dsimp only [vals, Arg.val]
  exact lkExprMemAt_isExclusive_lift hF he hk

theorem eq2_wpBinderInfo {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F R : Mem 64 → Prop} {mR m' : Mem 64} {p : BitVec 64} {hdr : LeanObjHdr}
    {bi : LkBinderInfo} {k : Tup Val [i32] → Expr Val Cont rs}
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec) (hF : (F ⋆ Eq mR) m')
    (hns : isTaggedScalar p = false) (htag : hdr.tag = 6#8 ∨ hdr.tag = 7#8)
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) mR)
    (hk : wp Γ Q X (k (bi.toU8.setWidth 32, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_binder_info" (Arg.var p, ()) k) m' := by
  apply wp_call_of_spec; apply hBI; dsimp only [vals, Arg.val, lkExprBinderInfoSpec]
  refine ⟨hns, hdr, R ⋆ F, ?_⟩; rw [ite_eq_left htag]
  have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i8) (p + 40#64) bi.toU8) ⋆ R) mR := by
    fperm hm
  have hm2 := sep_eq_lift hm1 hF
  exact ⟨bi.toU8, by fperm hm2, hk⟩

theorem eq2_wpLetNondep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F R : Mem 64 → Prop} {mR m' : Mem 64} {p : BitVec 64} {hdr : LeanObjHdr}
    {nd : Bool} {k : Tup Val [i32] → Expr Val Cont rs}
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec) (hF : (F ⋆ Eq mR) m')
    (hns : isTaggedScalar p = false) (htag : hdr.tag = 8#8)
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R) mR)
    (hk : wp Γ Q X (k ((if nd then 1#8 else 0#8).setWidth 32, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_let_nondep" (Arg.var p, ()) k) m' := by
  apply wp_call_of_spec; apply hND; dsimp only [vals, Arg.val, lkExprLetNondepSpec]
  refine ⟨hns, hdr, R ⋆ F, ?_⟩; rw [ite_eq_left htag]
  have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8)) ⋆ R) mR := by fperm hm
  have hm2 := sep_eq_lift hm1 hF
  exact ⟨if nd then 1#8 else 0#8, by fperm hm2, hk⟩

theorem eq2_wpNatBeq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    {pool pa pb : BitVec 64} {na nb : Nat} {k : Tup Val [i64] → Expr Val Cont rs}
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec) (hF : (F ⋆ Eq mR) m')
    (hC : LkNatPairCompat NatAt mR) (ha : NatAt pa na) (hb : NatAt pb nb)
    (hk : wp Γ Q X (k (if na = nb then 1#64 else 0#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m' := by
  apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val, lkNatBeqSpec]
  let ⟨R, hm⟩ := hC.1 pa pb na nb ha hb; exact ⟨na, nb, R ⋆ F, sep_eq_lift hm hF, hk⟩

theorem eq2_wpNEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    {pool pa pb : BitVec 64} {na nb : LkName} {k : Tup Val [i32] → Expr Val Cont rs}
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) (hF : (F ⋆ Eq mR) m')
    (hC : LkNatPairCompat NatAt mR) (ha : lkNameMemAt NatAt mR na pa)
    (hb : lkNameMemAt NatAt mR nb pb)
    (hk : wp Γ Q X (k (if na == nb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m' := by
  apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, lkNameEqSpec]
  exact ⟨NatAt, na, nb, lkNatPairCompat_lift_m hF hC, lkNameMemDet_of_nat_det (m := m') hC.2,
    lkNameMemAt_lift_m hF ha, lkNameMemAt_lift_m hF hb, hk⟩

theorem eq2_wpLitEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    {pool pa pb : BitVec 64} {la lb : LkLiteral} {k : Tup Val [i32] → Expr Val Cont rs}
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec) (hF : (F ⋆ Eq mR) m')
    (hC : LkNatPairCompat NatAt mR) (ha : lkLiteralMemAt NatAt mR la pa)
    (hb : lkLiteralMemAt NatAt mR lb pb)
    (hk : wp Γ Q X (k (if la == lb then 1#32 else 0#32, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i32]) "lk_lit_eq"
      (Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m' := by
  apply wp_call_of_spec; apply hLitEq; dsimp only [vals, Arg.val, lkLitEqSpec]
  by_cases hp : pa = pb
  · subst hp; rw [ite_eq_left rfl]; rw [lkLiteralMemAt_det hC.2 ha hb] at hk; simpa using hk
  rw [ite_eq_right hp]
  have lift2 : ∀ {p v : BitVec 64} {hdr : LeanObjHdr} {R : Mem 64 → Prop},
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) v ⋆ R) mR →
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) v ⋆ (R ⋆ F)) m' :=
    fun {p v hdr R} hm => by
      have h1 := sep_eq_lift (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) v) ⋆ R) mR) hF
      fperm h1
  cases la with
  | natVal na =>
    rcases ha with ⟨hnsa, hdrA, npa, RA, hta, hmA, hna⟩
    cases lb with
    | natVal nb =>
      rcases hb with ⟨hnsb, hdrB, npb, RB, htb, hmB, hnb⟩
      refine ⟨hnsa, hnsb, hdrA, hdrB, npa, npb, RA ⋆ F, RB ⋆ F, lift2 hmA, lift2 hmB, ?_⟩
      rw [hta, htb]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      let ⟨Rn, hmn⟩ := hC.1 npa npb na nb hna hnb
      refine ⟨na, nb, Rn ⋆ F, sep_eq_lift hmn hF, ?_⟩
      by_cases hne : na = nb
      · subst hne; simpa using hk
      · rw [ite_eq_right hne]; dsimp only; rw [ite_eq_right (by decide)]
        have hbf : (LkLiteral.natVal na == LkLiteral.natVal nb) = false :=
          beq_false_of_ne fun h => hne (by injection h)
        rwa [hbf, ite_eq_right (by decide)] at hk
    | strVal sb =>
      rcases hb with ⟨hnsb, hdrB, spb, RB, htb, hmB, _⟩
      refine ⟨hnsa, hnsb, hdrA, hdrB, npa, spb, RA ⋆ F, RB ⋆ F, lift2 hmA, lift2 hmB, ?_⟩
      rw [hta, htb, ite_eq_left (by decide)]
      have hbf : (LkLiteral.natVal na == LkLiteral.strVal sb) = false :=
        beq_false_of_ne (by intro h; cases h)
      rwa [hbf, ite_eq_right (by decide)] at hk
  | strVal sa =>
    rcases ha with ⟨hnsa, hdrA, spa, RA, hta, hmA, hsa⟩
    cases lb with
    | natVal nb =>
      rcases hb with ⟨hnsb, hdrB, npb, RB, htb, hmB, _⟩
      refine ⟨hnsa, hnsb, hdrA, hdrB, spa, npb, RA ⋆ F, RB ⋆ F, lift2 hmA, lift2 hmB, ?_⟩
      rw [hta, htb, ite_eq_left (by decide)]
      have hbf : (LkLiteral.strVal sa == LkLiteral.natVal nb) = false :=
        beq_false_of_ne (by intro h; cases h)
      rwa [hbf, ite_eq_right (by decide)] at hk
    | strVal sb =>
      rcases hb with ⟨hnsb, hdrB, spb, RB, htb, hmB, hsb⟩
      refine ⟨hnsa, hnsb, hdrA, hdrB, spa, spb, RA ⋆ F, RB ⋆ F, lift2 hmA, lift2 hmB, ?_⟩
      rw [hta, htb]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, show (1#8 : BitVec 8) ≠ 0#8 by
        decide]
      dsimp only [lkStringEqSpec]
      have hbeq : (LkLiteral.strVal sa == LkLiteral.strVal sb) = (sa == sb) := by
        by_cases h : sa = sb
        · subst h; simp
        · rw [beq_false_of_ne h, beq_false_of_ne fun he => h (by injection he)]
      rw [hbeq] at hk
      by_cases hsp : spa = spb
      · subst hsp; rw [ite_eq_left rfl]; rw [eq2_str_det hsa hsb] at hk; simpa using hk
      · rw [ite_eq_right hsp]; exact ⟨sa, sb, eq2_str_lift hF hsa, eq2_str_lift hF hsb, hk⟩

theorem eq2_wpLevelEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {rt pool pa pb : BitVec 64} {ua ub : LkLevel}
    {regs : List RegionEntry} {live : AllocMap} {F : Mem 64 → Prop} {mR m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hLevEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hm : (MultiHeapInv rt regs live ⋆ F ⋆ Eq mR) m) (hC : LkNatPairCompat NatAt mR)
    (ha : lkLevelMemAt NatAt mR ua pa) (hb : lkLevelMemAt NatAt mR ub pb)
    (hk : ∀ res regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' →
      (res = (if ua == ub then 1#32 else 0#32) ∨ res = 2#32) → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  obtain ⟨mH, mR1, hmu, hd, hmH, hmR1⟩ := sep_iff.mp (by fperm hm :
    (MultiHeapInv rt regs live ⋆ (F ⋆ Eq mR)) m)
  apply wp_call_of_spec; apply hLevEq; dsimp only [vals, Arg.val, lkLevelEqSpec]
  refine ⟨NatAt, ua, ub, regs, live, mR1, sep_iff.mpr ⟨mH, mR1, hmu, hd, hmH, rfl⟩,
    lkNatPairCompat_lift_m hmR1 hC, lkLevelMemDet_of_nat_det hC.2,
    lkLevelMemAt_lift_m hmR1 ha, lkLevelMemAt_lift_m hmR1 hb, fun res regs' m' hg hm' hr => ?_⟩
  have hm'' : (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' := by
    have h1 := sep_mono (P := Eq mR1) (Q := MultiHeapInv rt regs' live) (fun _ h => h ▸ hmR1)
      (by fperm hm')
    fperm h1
  exact hk res regs' m' hg hm'' hr

theorem eq2_wpLevelListEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {rt pool pa pb : BitVec 64} {ua ub : List LkLevel}
    {regs : List RegionEntry} {live : AllocMap} {F : Mem 64 → Prop} {mR m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec)
    (hm : (MultiHeapInv rt regs live ⋆ F ⋆ Eq mR) m) (hC : LkNatPairCompat NatAt mR)
    (ha : lkListMemAt (fun q u => lkLevelMemAt NatAt mR u q) mR ua pa)
    (hb : lkListMemAt (fun q u => lkLevelMemAt NatAt mR u q) mR ub pb)
    (hk : ∀ res regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' →
      (res = (if ua == ub then 1#32 else 0#32) ∨ res = 2#32) → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_level_list_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  obtain ⟨mH, mR1, hmu, hd, hmH, hmR1⟩ := sep_iff.mp (by fperm hm :
    (MultiHeapInv rt regs live ⋆ (F ⋆ Eq mR)) m)
  apply wp_call_of_spec; apply hLLEq; dsimp only [vals, Arg.val, lkLevelListEqSpec]
  refine ⟨NatAt, ua, ub, regs, live, mR1, sep_iff.mpr ⟨mH, mR1, hmu, hd, hmH, rfl⟩,
    lkNatPairCompat_lift_m hmR1 hC, lkLevelMemDet_of_nat_det hC.2,
    lkListLevelMemAt_lift_m hmR1 ha, lkListLevelMemAt_lift_m hmR1 hb,
    fun res regs' m' hg hm' hr => ?_⟩
  have hm'' : (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' := by
    have h1 := sep_mono (P := Eq mR1) (Q := MultiHeapInv rt regs' live) (fun _ h => h ▸ hmR1)
      (by fperm hm')
    fperm h1
  exact hk res regs' m' hg hm'' hr

theorem eq2_wpMDataEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {rt pool pa pb : BitVec 64} {mda mdb : LkMData}
    {regs : List RegionEntry} {live : AllocMap} {F : Mem 64 → Prop} {mR m : Mem 64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec)
    (hm : (MultiHeapInv rt regs live ⋆ F ⋆ Eq mR) m)
    (hNatC : LkNatPairCompat NatAt mR) (hIntC : LkIntPairCompat IntAt mR)
    (ha : lkMDataMemAt NatAt IntAt mR mda pa) (hb : lkMDataMemAt NatAt IntAt mR mdb pb)
    (hk : ∀ res regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' →
      (res = (if lkMDataBeq mda mdb then 1#32 else 0#32) ∨ res = 2#32) →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i32]) "lk_mdata_eq"
      (Arg.var rt, Arg.var pool, Arg.var pa, Arg.var pb, ()) k) m := by
  obtain ⟨mH, mR1, hmu, hd, hmH, hmR1⟩ := sep_iff.mp (by fperm hm :
    (MultiHeapInv rt regs live ⋆ (F ⋆ Eq mR)) m)
  apply wp_call_of_spec; apply hMdEq; dsimp only [vals, Arg.val, lkMDataEqSpec]
  refine ⟨NatAt, IntAt, mda, mdb, regs, live, mR1, sep_iff.mpr ⟨mH, mR1, hmu, hd, hmH, rfl⟩,
    lkNatPairCompat_lift_m hmR1 hNatC, lkIntPairCompat_lift_m hmR1 hIntC,
    lkMDataMemAt_lift_m hmR1 ha, lkMDataMemAt_lift_m hmR1 hb, fun res regs' m' hg hm' hr => ?_⟩
  have hm'' : (MultiHeapInv rt regs' live ⋆ F ⋆ Eq mR) m' := by
    have h1 := sep_mono (P := Eq mR1) (Q := MultiHeapInv rt regs' live) (fun _ h => h ▸ hmR1)
      (by fperm hm')
    fperm h1
  exact hk res regs' m' hg hm'' hr

/-! ## 3. `EqPsetBuf`, `eqStkLive`, `EqStkWf`, & `LkPtrPairSet` Operations -/

structure EqPsetBuf (psRaw : BitVec 64) (psCap : Nat) where
  entries : BitVec 64
  cap : BitVec 64
  len : BitVec 64
  es : List (BitVec 64 × BitVec 64 × BitVec 64)
  allocCap : Nat

@[expose] def eqStkLive (live0 : AllocMap) (psRaw : BitVec 64) (psCap : Nat)
    (stk : BitVec 64) (stkCap : Nat) (pb : EqPsetBuf psRaw psCap) : AllocMap :=
  let base := (AllocMap.insert live0 psRaw psCap).insert stk stkCap
  if pb.entries = 0#64 then base else AllocMap.insert base pb.entries pb.allocCap

@[expose] def EqPsetBuf.mem {psRaw : BitVec 64} {psCap : Nat} (pb : EqPsetBuf psRaw psCap) :
    Mem 64 → Prop :=
  lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆
    lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆ region (psRaw + 24#64) (psCap - 24)

@[expose] def EqPsetBuf.Wf {psRaw : BitVec 64} {psCap : Nat} (pb : EqPsetBuf psRaw psCap)
    (live0 : AllocMap) (stk : BitVec 64) : Prop :=
  24 ≤ psCap ∧ psCap ≤ 2 ^ 64 ∧ (pb.entries = 0#64 ↔ pb.cap = 0#64) ∧
  pb.len.toNat ≤ pb.cap.toNat ∧ pb.cap.toNat < 2 ^ 59 ∧
  (pb.entries ≠ 0#64 → pb.entries ≠ psRaw ∧ pb.entries ≠ stk ∧ live0 pb.entries = none ∧
    pb.es.length = pb.cap.toNat ∧ lkHmapCountUsed pb.es ≤ pb.len.toNat ∧
    pb.cap.toNat * 24 ≤ pb.allocCap ∧ pb.allocCap ≤ 2 ^ 64)

@[expose] def EqPsetBuf.Has {psRaw : BitVec 64} {psCap : Nat} (pb : EqPsetBuf psRaw psCap)
    (a b : BitVec 64) : Prop :=
  pb.entries ≠ 0#64 ∧ ∃ e ∈ pb.es, e.2.2 = 1#64 ∧ e.1 = a ∧ e.2.1 = b

/-- Soundness invariant on `LkPtrPairSet`: every cached pointer pair `(pa, pb)` denotes
structurally equal `LkExpr`s under `cmpBi`. -/
@[expose] def PsetEqInv {psRaw : BitVec 64} {psCap : Nat} (cmpBi : Bool)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (mR : Mem 64)
    (pb : EqPsetBuf psRaw psCap) : Prop :=
  ∀ pa pb' ea eb, pb.Has pa pb' →
    lkExprMemAt NatAt IntAt mR ea pa → lkExprMemAt NatAt IntAt mR eb pb' →
    ea.eqWith cmpBi eb = true

@[expose] def eqStkMem (rt psRaw stk : BitVec 64) (regs : List RegionEntry)
    (live0 : AllocMap) (psCap stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (bs : List UInt8) (mR : Mem 64) : Mem 64 → Prop :=
  MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆
    bytes stk bs ⋆ pb.mem ⋆ Eq mR

theorem eqStkMem_R {rt psRaw stk : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {bs : List UInt8} {mR m : Mem 64}
    (hm : eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m) :
    ((MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆
      bytes stk bs ⋆ pb.mem) ⋆ Eq mR) m := by
  unfold eqStkMem at hm; fperm hm

structure EqStkWf (regs0 regs : List RegionEntry) (live0 : AllocMap)
    (psRaw cap stk top : BitVec 64) (psCap stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (st : List LkEqItem) (tail : List UInt8) : Prop where
  geom : SameRegionsGeom regs0 regs
  stk0 : stk ≠ 0#64
  nePS : stk ≠ psRaw
  liveStk : live0 stk = none
  pbWf : pb.Wf live0 stk
  stLen : st.length = top.toNat
  topLe : top.toNat ≤ cap.toNat
  capPos : 0 < cap.toNat
  capLe : cap.toNat ≤ 0x01000000
  stkCapLe : 24 * cap.toNat ≤ stkCap
  totLen : 24 * st.length + tail.length = stkCap
  stkFit : stk.toNat + stkCap < 2 ^ 64

theorem EqStkWf.bsLen {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tail : List UInt8}
    (h : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail) :
    (bytes64 (lkTriWords st) ++ tail).length = stkCap := by
  rw [List.length_append, bytes64_length, lkTriWords_length]; have := h.totLen; omega

@[expose] def EqBrkInv (regs0 : List RegionEntry) (live0 : AllocMap) (psRaw : BitVec 64)
    (psCap : Nat) (target : Bool) (stk : BitVec 64) (res : BitVec 32)
    (regs : List RegionEntry) (stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (bs : List UInt8) : Prop :=
  SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ stk ≠ psRaw ∧ live0 stk = none ∧
  bs.length = stkCap ∧ pb.Wf live0 stk ∧ (res = (if target then 1#32 else 0#32) ∨ res = 2#32)

theorem EqStkWf.toBrk {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tail : List UInt8} {target : Bool} {res : BitVec 32}
    (h : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hres : res = (if target then 1#32 else 0#32) ∨ res = 2#32) :
    EqBrkInv regs0 live0 psRaw psCap target stk res regs stkCap pb
      (bytes64 (lkTriWords st) ++ tail) :=
  ⟨h.geom, h.stk0, h.nePS, h.liveStk, h.bsLen, h.pbWf, hres⟩

private theorem eq2_cell3_to_region24 {p a b c : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) ⋆ F) m) :
    (region p 24 ⋆ F) m := by
  have h1 : ((region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) ⋆ F) m :=
    sep_mono (fun _ hx => sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
      (fun _ => cell64_to_region8)) (fun _ => cell64_to_region8) _ hx) hm
  rwa [region_merge_off (n := 16) (by bv_omega) rfl (by decide),
    region_merge_off (n := 24) (by bv_omega) rfl (by decide)] at h1

theorem eq2_region_to_psetHdr {p : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ e0 c0 l0, (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m := by
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega, show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
      show cap - 8 - 8 - 8 = cap - 24 by omega]; ac_rfl
  rw [hsp] at hm
  obtain ⟨e0, hm1⟩ := sep_ex_l.mp (sep_mono (P' := fun m' => ∃ v : BitVec 64, cell64 p v m')
    (fun _ h => region_to_cell_bits (b := 8) h) (by fperm hm : (region p 8 ⋆
      (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m))
  obtain ⟨c0, hm2⟩ := sep_ex_l.mp (sep_mono
    (P' := fun m' => ∃ v : BitVec 64, cell64 (p + 8#64) v m')
    (fun _ h => region_to_cell_bits (b := 8) h) (by fperm hm1 : (region (p + 8#64) 8 ⋆
      (cell64 p e0 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m))
  obtain ⟨l0, hm3⟩ := sep_ex_l.mp (sep_mono
    (P' := fun m' => ∃ v : BitVec 64, cell64 (p + 16#64) v m')
    (fun _ h => region_to_cell_bits (b := 8) h) (by fperm hm2 : (region (p + 16#64) 8 ⋆
      (cell64 p e0 ⋆ cell64 (p + 8#64) c0 ⋆ region (p + 24#64) (cap - 24) ⋆ F)) m))
  exact ⟨e0, c0, l0, by unfold lkPsetHdrMem; fperm hm3⟩

private theorem eq2_psetHdr_to_region {p e0 c0 l0 : BitVec 64} {cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m) :
    (region p cap ⋆ F) m := by
  unfold lkPsetHdrMem at hm
  have h1 := eq2_cell3_to_region24 (by fperm hm :
    ((cell64 p e0 ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) l0) ⋆
      (region (p + 24#64) (cap - 24) ⋆ F)) m)
  have h2 : ((region p 24 ⋆ region (p + 24#64) (cap - 24)) ⋆ F) m := by fperm h1
  rwa [region_merge_off (n := cap) rfl (by omega) hfit] at h2

private theorem eq2_slot24Array_to_region :
    ∀ (p : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (F : Mem 64 → Prop) (m : Mem 64), es.length * 24 ≤ 2 ^ 64 →
      (lkSlot24Array p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by
      simp only [List.length_nil, Nat.zero_mul, region_zero, lkSlot24Array] at hm ⊢; exact hm
  | p, e :: es, F, m, hfit, hm => by
      simp only [lkSlot24Array, lkSlot24Cell] at hm
      have h1 := eq2_cell3_to_region24 (by fperm hm :
        ((cell64 p e.1 ⋆ cell64 (p + 8#64) e.2.1 ⋆ cell64 (p + 16#64) e.2.2) ⋆
          (lkSlot24Array (p + 24#64) es ⋆ F)) m)
      have h2 := eq2_slot24Array_to_region (p + 24#64) es (region p 24 ⋆ F) m
        (by simp at hfit; omega) (by fperm h1)
      have h3 : ((region p 24 ⋆ region (p + 24#64) (es.length * 24)) ⋆ F) m := by fperm h2
      rwa [region_merge_off (n := (e :: es).length * 24) rfl (by simp; omega) hfit] at h3

private theorem eq2_slot24Buf_to_region {p cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : (lkSlot24BufFoot p cap es allocCap ⋆ F) m) : (region p allocCap ⋆ F) m := by
  unfold lkSlot24BufFoot at hm; rw [ite_eq_right he0] at hm
  have h1 := eq2_slot24Array_to_region p es
    (region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ F) m
    (by omega) (by fperm hm)
  rw [hlen] at h1
  have h2 : ((region p (cap.toNat * 24) ⋆
      region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)) ⋆ F) m := by
    fperm h1
  rwa [region_merge_off (n := allocCap) rfl (by omega) hfit] at h2

private theorem eq2_erase_insert_self (M : AllocMap) (p : BitVec 64) (c : Nat)
    (hnone : M p = none) : (AllocMap.insert M p c).erase p = M := by
  funext q; unfold AllocMap.erase AllocMap.insert; by_cases hq : q = p <;> simp [hq, hnone]

private theorem eq2_insert_comm (M : AllocMap) {p q : BitVec 64} {cp cq : Nat} (hne : p ≠ q) :
    (AllocMap.insert (AllocMap.insert M p cp) q cq) =
      AllocMap.insert (AllocMap.insert M q cq) p cp := by
  funext r; unfold AllocMap.insert
  by_cases hrp : r = p; · subst hrp; simp [hne]
  · by_cases hrq : r = q; · subst hrq; simp [hne.symm]
    · simp [hrp, hrq]

theorem eqStkLive_stk_some {live0 : AllocMap} {psRaw stk : BitVec 64} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} (hwf : pb.Wf live0 stk) :
    eqStkLive live0 psRaw psCap stk stkCap pb stk = some stkCap := by
  unfold eqStkLive; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he]; simp [AllocMap.insert]
  · rw [ite_eq_right he]; simp [AllocMap.insert, (hwf.2.2.2.2.2 he).2.1.symm]

theorem eqStkLive_erase_stk {live0 : AllocMap} {psRaw stk : BitVec 64} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none)
    (hwf : pb.Wf live0 stk) :
    (eqStkLive live0 psRaw psCap stk stkCap pb).erase stk =
      if pb.entries = 0#64 then AllocMap.insert live0 psRaw psCap
      else AllocMap.insert (AllocMap.insert live0 psRaw psCap) pb.entries pb.allocCap := by
  unfold eqStkLive; by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he, ite_eq_left he]
    exact eq2_erase_insert_self _ _ _ (by simp [AllocMap.insert, hnePS, hliveStk])
  · rw [ite_eq_right he, ite_eq_right he]; have hneE := (hwf.2.2.2.2.2 he).2.1
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hq : q = stk; · subst hq; simp [hneE.symm, hnePS, hliveStk]
    · by_cases hqe : q = pb.entries; · subst hqe; simp [hneE]
      · simp [hq, hqe]

theorem eqStkLive_realloc {live0 : AllocMap} {psRaw stk np : BitVec 64}
    {psCap stkCap newStkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none) (hwf : pb.Wf live0 stk)
    (hnoneNp : (eqStkLive live0 psRaw psCap stk stkCap pb).erase stk np = none) :
    np ≠ psRaw ∧ live0 np = none ∧ pb.Wf live0 np ∧
    AllocMap.insert ((eqStkLive live0 psRaw psCap stk stkCap pb).erase stk) np newStkCap =
      eqStkLive live0 psRaw psCap np newStkCap pb := by
  rw [eqStkLive_erase_stk hnePS hliveStk hwf] at hnoneNp ⊢
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hnoneNp ⊢
    have hnpPS : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hnoneNp
    exact ⟨hnpPS, by simpa [AllocMap.insert, hnpPS] using hnoneNp,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun h => absurd he h⟩,
      by unfold eqStkLive; rw [ite_eq_left he]⟩
  · rw [ite_eq_right he] at hnoneNp ⊢
    have hnpE : np ≠ pb.entries := fun h => by subst h; simp [AllocMap.insert] at hnoneNp
    have hnpPS : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert, hnpE] at hnoneNp
    refine ⟨hnpPS, by simpa [AllocMap.insert, hnpE, hnpPS] using hnoneNp,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, fun h =>
        let h' := hwf.2.2.2.2.2 h; ⟨h'.1, hnpE.symm, h'.2.2⟩⟩,
      by unfold eqStkLive; rw [ite_eq_right he]; exact eq2_insert_comm _ hnpE.symm⟩

private theorem eqPsetHdr_free_step {rt psRaw : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {psCap : Nat} {mR m : Mem 64} {Q : Post []} {X : XPost}
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none) (hps24 : 24 ≤ psCap)
    (hpsLt : psCap ≤ 2 ^ 64)
    (hm : (MultiHeapInv rt regs (AllocMap.insert live0 psRaw psCap) ⋆
      lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR) m)
    (hQ : ∀ regs' m', SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q () m') :
    c0MheapFreeSpec (rt, psRaw, ()) m Q X := by
  have hmr := eq2_psetHdr_to_region hps24 hpsLt (by fperm hm :
    (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 psRaw psCap) ⋆ Eq mR)) m)
  refine ⟨regs, AllocMap.insert live0 psRaw psCap, Eq mR, ?_⟩; rw [ite_eq_right hps0]
  refine ⟨psCap, by simp [AllocMap.insert], by fperm hmr,
    fun regs' m' hgeom hm' => hQ regs' m' hgeom ?_⟩
  rw [eq2_erase_insert_self _ _ _ hlivePS] at hm'; fperm hm'

theorem eqPset_oom_cleanup {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    {rt psRaw : BitVec 64} {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {psCap : Nat}
    {mR m3 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hgeom1 : SameRegionsGeom regs0 regs1) (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none)
    (hps24 : 24 ≤ psCap) (hpsLt : psCap ≤ 2 ^ 64)
    (hm3 : (MultiHeapInv rt regs1 (AllocMap.insert live0 psRaw psCap) ⋆
      (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR)) m3)
    (hOom : ∀ regs' m', SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (2#32, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (Arg.var rt, Arg.var psRaw, ())
      fun _ => .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
        fun _ => .ret (Arg.imm 2, ())) m3 := by
  apply wp_call_of_spec; apply hPsetDest; dsimp only [vals, Arg.val, lkPsetDestroySpec]
  refine ⟨regs1, AllocMap.insert live0 psRaw psCap, 0#64, 0#64, 0#64,
    region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩; simp only [↓reduceIte]
  refine ⟨by fperm hm3, fun m4 hm4 => ?_⟩
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
  exact eqPsetHdr_free_step hps0 hlivePS hps24 hpsLt (by fperm hm4)
    fun regs3 m5 hgeom3 hm5 => hOom regs3 m5 (SameRegionsGeom.trans hgeom1 hgeom3) hm5

theorem eqPset_brk_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDestroy : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    {rt psRaw stk : BitVec 64} {res : BitVec 32} {target : Bool}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {bs : List UInt8} {mR m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none)
    (hinv : EqBrkInv regs0 live0 psRaw psCap target stk res regs stkCap pb bs)
    (hm : eqStkMem rt psRaw stk regs live0 psCap stkCap pb bs mR m)
    (hQ0 : ∀ r regs' m', SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
      (r = (if target then 1#32 else 0#32) ∨ r = 2#32) → Q (r, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var stk, ())
      fun _ => .call (as := [i64, i64]) (bs := []) "lk_pset_destroy"
        (Arg.var rt, Arg.var psRaw, ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
          fun _ => .ret (Arg.var res, ())) m := by
  rcases hinv with ⟨hgeom, hstk0, hnePS, hliveStk, hlen, hwf, hres⟩
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, eqStkLive live0 psRaw psCap stk stkCap pb, pb.mem ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨stkCap, eqStkLive_stk_some hwf,
    bytes_to_region_sep hlen (by unfold eqStkMem at hm; fperm hm),
    fun regs1 m1 hgeom1 hm1 => ?_⟩
  rw [eqStkLive_erase_stk hnePS hliveStk hwf] at hm1
  apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val, lkPsetDestroySpec]
  have finishPS : ∀ regs2 m2, SameRegionsGeom regs1 regs2 →
      (MultiHeapInv rt regs2 (AllocMap.insert live0 psRaw psCap) ⋆
        lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR) m2 →
      wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var psRaw, ())
        fun _ => .ret (Arg.var res, ())) m2 := fun regs2 m2 hgeom2 hm2 => by
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
    refine eqPsetHdr_free_step hps0 hlivePS hwf.1 hwf.2.1 hm2 fun regs3 m3 hgeom3 hm3 => ?_
    exact hQ0 res regs3 m3 (SameRegionsGeom.trans hgeom (SameRegionsGeom.trans
      (SameRegionsGeom.trans hgeom1 hgeom2) hgeom3)) hm3 hres
  by_cases he : pb.entries = 0#64
  · rw [ite_eq_left he] at hm1
    refine ⟨regs1, AllocMap.insert live0 psRaw psCap, pb.entries, pb.cap, pb.len,
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    rw [ite_eq_left he]; unfold EqPsetBuf.mem lkSlot24BufFoot at hm1; rw [ite_eq_left he] at hm1
    exact ⟨by rw [← he]; fperm hm1, fun m2 hm2 =>
      finishPS regs1 m2 (SameRegionsGeom.refl regs1) (by fperm hm2)⟩
  · rw [ite_eq_right he] at hm1; have hE := hwf.2.2.2.2.2 he; unfold EqPsetBuf.mem at hm1
    have hm1r := eq2_slot24Buf_to_region he hE.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2
      (by fperm hm1 :
      (lkSlot24BufFoot pb.entries pb.cap pb.es pb.allocCap ⋆
        (MultiHeapInv rt regs1 (AllocMap.insert (AllocMap.insert live0 psRaw psCap) pb.entries
          pb.allocCap) ⋆ lkPsetHdrMem psRaw pb.entries pb.cap pb.len ⋆
         region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR)) m1)
    refine ⟨regs1, AllocMap.insert (AllocMap.insert live0 psRaw psCap) pb.entries pb.allocCap,
      pb.entries, pb.cap, pb.len, region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    rw [ite_eq_right he]
    refine ⟨pb.allocCap, by simp [AllocMap.insert], by fperm hm1r, fun regs2 m2 hgeom2 hm2 => ?_⟩
    rw [eq2_erase_insert_self _ _ _ (by simp [AllocMap.insert, hE.1, hE.2.2.1])] at hm2
    exact finishPS regs2 m2 hgeom2 (by fperm hm2)

theorem eqPset_contains_step {psRaw stk a b : BitVec 64} {live0 : AllocMap} {psCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : pb.Wf live0 stk) (hm : (pb.mem ⋆ R) m)
    (hQ : ∀ r : BitVec 32, (r = 0#32 ∨ (r = 1#32 ∧ pb.Has a b)) → Q (r, ()) m) :
    lkPsetContainsSpec (psRaw, a, b, ()) m Q X := by
  dsimp only [lkPsetContainsSpec]
  by_cases he0 : pb.entries = 0#64
  · have hc0 := hwf.2.2.1.mp he0
    refine ⟨pb.entries, pb.cap, pb.len, pb.es, region (psRaw + 24#64) (psCap - 24) ⋆ R,
      fun h => absurd hc0 h, ?_, ?_⟩
    · unfold EqPsetBuf.mem lkSlot24BufFoot at hm
      rw [ite_eq_left he0] at hm; rw [ite_eq_left (Or.inl hc0)]; fperm hm
    · rw [ite_eq_left (Or.inl hc0)]; exact hQ 0#32 (Or.inl rfl)
  · have hc0 : pb.cap ≠ 0#64 := fun h => he0 (hwf.2.2.1.mpr h)
    have hne : ¬ (pb.cap = 0#64 ∨ pb.entries = 0#64) := fun h => h.elim hc0 he0
    have hE := hwf.2.2.2.2.2 he0
    refine ⟨pb.entries, pb.cap, pb.len, pb.es,
      region (pb.entries + BitVec.ofNat 64 (pb.cap.toNat * 24))
        (pb.allocCap - pb.cap.toNat * 24) ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ R,
      fun _ _ => ⟨hE.2.2.2.1, hwf.2.2.2.2.1⟩, ?_, ?_⟩
    · unfold EqPsetBuf.mem lkSlot24BufFoot at hm
      rw [ite_eq_right he0] at hm; rw [ite_eq_right hne]; fperm hm
    · rw [ite_eq_right hne]
      cases hpr : lkPsetProbeAux pb.es (pb.cap - 1#64) a b
          (lkHashPair a b &&& (pb.cap - 1#64)) pb.cap.toNat with
      | false => exact hQ 0#32 (Or.inl rfl)
      | true =>
        exact hQ 1#32 (Or.inr ⟨rfl, he0, lkPsetProbeAux_true_mem _ _ _ _ _ _ hpr⟩)

theorem eqPset_insert_step {rt psRaw stk a b : BitVec 64}
    {regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : pb.Wf live0 stk)
    (hm : (MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ R) m)
    (hQ : ∀ (r : BitVec 32) (regs' : List RegionEntry) (pb' : EqPsetBuf psRaw psCap) (m' : Mem 64),
      SameRegionsGeom regs regs' → pb'.Wf live0 stk →
      (MultiHeapInv rt regs' (eqStkLive live0 psRaw psCap stk stkCap pb') ⋆ pb'.mem ⋆ R) m' →
      ((r = 2#32) ∨ (r = 0#32 ∧ pb.Has a b ∧ (∀ x y, pb'.Has x y ↔ pb.Has x y)) ∨
       (r = 1#32 ∧ ∀ x y, pb'.Has x y ↔ (x = a ∧ y = b) ∨ pb.Has x y)) → Q (r, ()) m') :
    lkPsetInsertStrongSpec (rt, psRaw, a, b, ()) m Q X := by
  dsimp only [lkPsetInsertStrongSpec]
  have hliveE : pb.entries ≠ 0#64 →
      eqStkLive live0 psRaw psCap stk stkCap pb pb.entries = some pb.allocCap := fun he => by
    unfold eqStkLive; rw [ite_eq_right he]; simp [AllocMap.insert]
  refine ⟨regs, eqStkLive live0 psRaw psCap stk stkCap pb, pb.entries, pb.cap, pb.len, pb.es,
    pb.allocCap, region (psRaw + 24#64) (psCap - 24) ⋆ R, hwf.2.2.1, fun he =>
      let hE := hwf.2.2.2.2.2 he
      ⟨hE.2.2.2.1, hwf.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2, hliveE he⟩,
    by unfold EqPsetBuf.mem at hm; fperm hm, ?_⟩
  by_cases hhit : pb.entries ≠ 0#64 ∧
      lkPsetProbeAux pb.es (pb.cap - 1#64) a b (lkHashPair a b &&& (pb.cap - 1#64)) pb.cap.toNat =
        true
  · rw [ite_eq_left hhit]
    exact hQ 0#32 regs pb m (SameRegionsGeom.refl regs) hwf hm
      (Or.inr (Or.inl ⟨rfl, ⟨hhit.1, lkPsetProbeAux_true_mem _ _ _ _ _ _ hhit.2⟩,
        fun _ _ => Iff.rfl⟩))
  rw [ite_eq_right hhit]
  rintro r m' (⟨rfl, _, hm'⟩ | ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1,
    hes1, hcapLt1, hle1, hfit1, _, hcnt1, hmem1, hnoReh, hReh, hmatch⟩)
  · exact hQ 2#32 regs pb m' (SameRegionsGeom.refl regs) hwf
      (by unfold EqPsetBuf.mem; fperm hm') (Or.inl rfl)
  have hBase : entries1 ≠ psRaw ∧ entries1 ≠ stk ∧ live0 entries1 = none ∧
      live1 = eqStkLive live0 psRaw psCap stk stkCap ⟨entries1, cap1, pb.len, es1, allocCap1⟩ ∧
      pb.len.toNat < cap1.toNat := by
    by_cases hre : pb.cap = 0#64 ∨ pb.cap.ult ((pb.len + 1#64) * 2#64) = true
    · obtain ⟨hnone1, hlenLt1, _, hlive1Eq⟩ := hReh hre
      have hneE : pb.entries ≠ 0#64 → entries1 ≠ pb.entries := fun he h => by
        subst h; unfold eqStkLive at hnone1; rw [ite_eq_right he] at hnone1
        simp [AllocMap.insert] at hnone1
      have hbaseNone : ((AllocMap.insert live0 psRaw psCap).insert stk stkCap) entries1 = none := by
        unfold eqStkLive at hnone1; by_cases he : pb.entries = 0#64
        · rwa [ite_eq_left he] at hnone1
        · rw [ite_eq_right he] at hnone1; simpa [AllocMap.insert, hneE he] using hnone1
      have hneStk : entries1 ≠ stk := fun h => by subst h; simp [AllocMap.insert] at hbaseNone
      have hnePS : entries1 ≠ psRaw := fun h => by
        subst h; simp [AllocMap.insert, hneStk] at hbaseNone
      refine ⟨hnePS, hneStk, by simpa [AllocMap.insert, hneStk, hnePS] using hbaseNone, ?_, hlenLt1⟩
      rw [hlive1Eq]; unfold eqStkLive; by_cases he : pb.entries = 0#64
      · rw [ite_eq_left he, ite_eq_left he, ite_eq_right he1]
      · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he1]
        have hE := hwf.2.2.2.2.2 he; funext q; unfold AllocMap.erase AllocMap.insert
        by_cases hq : q = pb.entries; · subst hq; simp [(hneE he).symm, hE.1, hE.2.1, hE.2.2.1]
        · by_cases hq1 : q = entries1; · subst hq1; simp [hneE he]
          · simp [hq, hq1]
    · have hc0 : pb.cap ≠ 0#64 := fun h => hre (Or.inl h)
      have hgf : pb.cap.ult ((pb.len + 1#64) * 2#64) = false :=
        Bool.eq_false_iff.mpr fun h => hre (Or.inr h)
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hnoReh hc0 hgf
      have hE := hwf.2.2.2.2.2 (fun h => hc0 (hwf.2.2.1.mp h))
      have hlen1 : pb.len.toNat < pb.cap.toNat := by
        have := hwf.2.2.2.2.1; have := hwf.2.2.2.1
        have hmul : ((pb.len + 1#64) * 2#64).toNat = (pb.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, bv64_add1_toNat (by omega),
            show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        unfold BitVec.ult at hgf; rw [hmul] at hgf; simp only [decide_eq_false_iff_not] at hgf
        omega
      exact ⟨hE.1, hE.2.1, hE.2.2.1, rfl, hlen1⟩
  obtain ⟨hnePS, hneStk, h0, hlive1Eq, hlenLt1⟩ := hBase
  have hcntLe : lkHmapCountUsed es1 ≤ pb.len.toNat := by
    rw [hcnt1]; split; · exact Nat.zero_le _
    · rename_i he0; exact (hwf.2.2.2.2.2 he0).2.2.2.2.1
  let pbN : EqPsetBuf psRaw psCap := ⟨entries1, cap1, pb.len, es1, allocCap1⟩
  have hwfN : pbN.Wf live0 stk :=
    ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩, by dsimp [pbN]; omega, hcapLt1,
      fun _ => ⟨hnePS, hneStk, h0, hes1, hcntLe, hle1, hfit1⟩⟩
  cases hpr : lkPsetInsProbe es1 cap1 a b with
  | none =>
    rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
    exact hQ 2#32 regs1 pbN m' hgeom1 hwfN
      (by rw [hlive1Eq] at hm'; unfold EqPsetBuf.mem; dsimp only [pbN]; fperm hm') (Or.inl rfl)
  | some opt =>
    cases opt with
    | none =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      exact hQ 0#32 regs1 pbN m' hgeom1 hwfN
        (by rw [hlive1Eq] at hm'; unfold EqPsetBuf.mem; dsimp only [pbN]; fperm hm')
        (Or.inr (Or.inl ⟨rfl, (hmem1 a b).mp (lkPsetInsProbe_some_none_mem hpr), fun x y => by
          unfold EqPsetBuf.Has; dsimp only [pbN]
          simp only [he1, ne_eq, not_false_eq_true, true_and]
          exact hmem1 x y⟩))
    | some dst =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hdstLt, hdst0, hm'⟩
      let pb' : EqPsetBuf psRaw psCap :=
        ⟨entries1, cap1, pb.len + 1#64, es1.set dst.toNat (a, b, 1#64), allocCap1⟩
      have hdstB : dst.toNat < es1.length := by omega
      rw [getD_eq_getElem hdstB] at hdst0
      have hl1 : (pb.len + 1#64).toNat = pb.len.toNat + 1 := bv64_add1_toNat (by omega)
      have hcnt' : lkHmapCountUsed (es1.set dst.toNat (a, b, 1#64)) ≤ (pb.len + 1#64).toNat := by
        rw [lkHmapCountUsed_set_zero hdstB hdst0, hl1]; omega
      refine hQ 1#32 regs1 pb' m' hgeom1 ⟨hwf.1, hwf.2.1,
          ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
          by change (pb.len + 1#64).toNat ≤ cap1.toNat; rw [hl1]; omega, hcapLt1,
          fun _ => ⟨hnePS, hneStk, h0, by dsimp [pb']; simp [hes1], hcnt', hle1, hfit1⟩⟩
        (by rw [hlive1Eq] at hm'; unfold EqPsetBuf.mem; dsimp only [pb']; fperm hm')
        (Or.inr (Or.inr ⟨rfl, fun x y => ?_⟩))
      unfold EqPsetBuf.Has; dsimp only [pb']; simp only [he1, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨e, he, hst, rfl, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he; rw [List.length_set] at hj
        by_cases hji : j = dst.toNat
        · subst hji; rw [List.getElem_set_self] at *; exact Or.inl ⟨rfl, rfl⟩
        · rw [List.getElem_set_ne (Ne.symm hji)] at hst ⊢
          exact Or.inr ((hmem1 _ _).mp ⟨es1[j]'hj, List.getElem_mem hj, hst, rfl, rfl⟩)
      · rintro (⟨rfl, rfl⟩ | hhas)
        · exact ⟨(x, y, 1#64), by
            have h := List.getElem_mem (l := es1.set dst.toNat (x, y, 1#64)) (n := dst.toNat)
              (by simp [hdstB])
            rwa [List.getElem_set_self] at h, rfl, rfl, rfl⟩
        · obtain ⟨e, he, hst, h1, h2⟩ := (hmem1 x y).mpr hhas
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hji : j ≠ dst.toNat := fun heq => by subst heq; rw [hdst0] at hst; cases hst
          exact ⟨es1[j]'hj, by
            have h := List.getElem_mem (l := es1.set dst.toNat (a, b, 1#64)) (n := j) (by simp [hj])
            rwa [List.getElem_set_ne (Ne.symm hji)] at h, hst, h1, h2⟩

theorem psetEqInv_insert {psRaw a b : BitVec 64} {psCap : Nat} {cmpBi : Bool}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mR : Mem 64}
    {pb pb' : EqPsetBuf psRaw psCap} {ea eb : LkExpr}
    (hDet : LkExprMemDet NatAt IntAt mR) (hInv : PsetEqInv cmpBi NatAt IntAt mR pb)
    (ha : lkExprMemAt NatAt IntAt mR ea a) (hb : lkExprMemAt NatAt IntAt mR eb b)
    (heq : ea.eqWith cmpBi eb = true)
    (hHas : ∀ x y, pb'.Has x y → (x = a ∧ y = b) ∨ pb.Has x y) :
    PsetEqInv cmpBi NatAt IntAt mR pb' := by
  intro x y e1 e2 hxy he1 he2
  rcases hHas x y hxy with ⟨rfl, rfl⟩ | hold
  · rw [hDet x e1 ea he1 ha, hDet y e2 eb he2 hb]; exact heq
  · exact hInv x y e1 e2 hold he1 he2

/-! ## 4. 3-Word (`24` B/entry) Stack Push, Pop, & Realloc Helpers -/

private theorem triAddr0 (stk k : BitVec 64) (hk : k.toNat < 2 ^ 59) :
    stk + ((k * (3 : BitVec 64)) * (8 : BitVec 64)) = stk + BitVec.ofNat 64 (24 * k.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (3 : BitVec 64).toNat = 3 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : k.toNat * 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k.toNat * 3 * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 24 * k.toNat < 2 ^ 64)]
  omega

private theorem triAddr1 (stk k : BitVec 64) (hk : k.toNat < 2 ^ 59) :
    stk + (((k * (3 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (24 * k.toNat + 8) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (3 : BitVec 64).toNat = 3 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : k.toNat * 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k.toNat * 3 + 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (k.toNat * 3 + 1) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 24 * k.toNat + 8 < 2 ^ 64)]
  omega

private theorem triAddr2 (stk k : BitVec 64) (hk : k.toNat < 2 ^ 59) :
    stk + (((k * (3 : BitVec 64)) + (2 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (24 * k.toNat + 16) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (3 : BitVec 64).toNat = 3 from rfl, show (2 : BitVec 64).toNat = 2 from rfl,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega : k.toNat * 3 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k.toNat * 3 + 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (k.toNat * 3 + 2) * 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 24 * k.toNat + 16 < 2 ^ 64)]
  omega

@[expose] def LkEqItem.w0 : LkEqItem → BitVec 64
  | .pair pa _ _ _ | .mark pa _ _ _ => pa

@[expose] def LkEqItem.w1 : LkEqItem → BitVec 64
  | .pair _ pb _ _ | .mark _ pb _ _ => pb

@[expose] def LkEqItem.w2 : LkEqItem → BitVec 64
  | .pair _ _ _ _ => 0#64
  | .mark _ _ _ _ => 1#64

private theorem lkEqItem_words_eq (x : LkEqItem) : x.words = [x.w0, x.w1, x.w2] := by
  cases x <;> rfl

theorem lkTriBuf_eq (stk : BitVec 64) (x : LkEqItem) (st : List LkEqItem) (tl : List UInt8)
    (hfit : 24 * (st.length + 1) + tl.length ≤ 2 ^ 64) :
    bytes stk (bytes64 (lkTriWords (st ++ [x])) ++ tl) =
      (bytes stk (bytes64 (lkTriWords st)) ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length)) x.w0 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) x.w1 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) x.w2 ⋆
        bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) tl) := by
  have h1 : (bytes64 (lkTriWords st)).length = 24 * st.length := by
    rw [bytes64_length, lkTriWords_length]; omega
  rw [lkTriWords_append]; simp only [lkTriWords, List.append_nil]
  rw [lkEqItem_words_eq, bytes64_append]
  have hb3 : bytes64 [x.w0, x.w1, x.w2] =
      Int.toBytes 8 x.w0.toInt ++ Int.toBytes 8 x.w1.toInt ++ Int.toBytes 8 x.w2.toInt := by
    simp [bytes64, List.append_assoc]
  rw [hb3]; simp only [List.append_assoc]
  rw [bytes_append_split stk _ _ (24 * st.length) h1 (by simp [Int.toBytes_length, h1]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega),
    bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega)]
  simp only [FC.cell64_eq_bytes, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 8 + 8 = 24 * st.length + 16 by omega,
    show 24 * st.length + 16 + 8 = 24 * (st.length + 1) by omega]; ac_rfl

theorem lkTriBufPopPrep {stk top : BitVec 64} {rawCap : Nat}
    {st : List LkEqItem} {tail : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (htopZ : top ≠ 0#64) (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 59)
    (htotLen : 24 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ G) m) :
    ∃ (stInit : List LkEqItem) (xLast : LkEqItem),
      st = stInit ++ [xLast] ∧ (top - (1 : BitVec 64)).toNat = stInit.length ∧
      stk + (((top - (1 : BitVec 64)) * (3 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (24 * stInit.length) ∧
      stk + ((((top - (1 : BitVec 64)) * (3 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (24 * stInit.length + 8) ∧
      stk + ((((top - (1 : BitVec 64)) * (3 : BitVec 64)) + (2 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (24 * stInit.length + 16) ∧
      let tail' := Int.toBytes 8 xLast.w0.toInt ++ Int.toBytes 8 xLast.w1.toInt ++
        Int.toBytes 8 xLast.w2.toInt ++ tail
      24 * stInit.length + tail'.length = rawCap ∧
      (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length)) xLast.w0 ⋆
        (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 8)) xLast.w1 ⋆
         cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 16)) xLast.w2 ⋆
         bytes stk (bytes64 (lkTriWords stInit)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (stInit.length + 1))) tail ⋆ G)) m ∧
      (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 8)) xLast.w1 ⋆
        (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length)) xLast.w0 ⋆
         cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 16)) xLast.w2 ⋆
         bytes stk (bytes64 (lkTriWords stInit)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (stInit.length + 1))) tail ⋆ G)) m ∧
      (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 16)) xLast.w2 ⋆
        (cell64 (stk + BitVec.ofNat 64 (24 * stInit.length)) xLast.w0 ⋆
         cell64 (stk + BitVec.ofNat 64 (24 * stInit.length + 8)) xLast.w1 ⋆
         bytes stk (bytes64 (lkTriWords stInit)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (stInit.length + 1))) tail ⋆ G)) m ∧
      (bytes stk (bytes64 (lkTriWords stInit) ++ tail') ⋆ G) m := by
  have htopPos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
  obtain ⟨stInit, xLast, hstEq⟩ :=
    list_exists_snoc (show st ≠ [] from fun h => by subst h; simp at hstlen; omega)
  subst hstEq
  have htopSub : (top - (1 : BitVec 64)).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1 : BitVec 64).toNat = 1 from rfl]; simp at hstlen; omega
  have hboth := hm
  rw [lkTriBuf_eq stk xLast stInit tail (by simp at htotLen; omega)] at hboth
  have hstInitLt : stInit.length < 2 ^ 59 := by simp at hstlen; omega
  have hm_end : (bytes stk (bytes64 (lkTriWords stInit) ++
      (Int.toBytes 8 xLast.w0.toInt ++ Int.toBytes 8 xLast.w1.toInt ++
       Int.toBytes 8 xLast.w2.toInt ++ tail)) ⋆ G) m := by
    rw [lkTriWords_append] at hm; simp only [lkTriWords, List.append_nil] at hm
    rw [lkEqItem_words_eq, bytes64_append] at hm
    simpa [bytes64, List.append_assoc] using hm
  exact ⟨stInit, xLast, rfl, htopSub,
    by rw [triAddr0 stk (top - (1 : BitVec 64)) (by rw [htopSub]; exact hstInitLt), htopSub],
    by rw [triAddr1 stk (top - (1 : BitVec 64)) (by rw [htopSub]; exact hstInitLt), htopSub],
    by rw [triAddr2 stk (top - (1 : BitVec 64)) (by rw [htopSub]; exact hstInitLt), htopSub],
    by simp only [List.length_append, Int.toBytes_length]; simp at htotLen; omega,
    by fperm hboth, by fperm hboth, by fperm hboth, hm_end⟩

theorem lkTriBufPushPrep {stk top : BitVec 64} {rawCap : Nat}
    {st : List LkEqItem} {tail : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 59)
    (htail24 : 24 ≤ tail.length) (htotLen : 24 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ G) m) :
    ∃ v0 v1 v2 : BitVec 64,
      stk + ((top * (3 : BitVec 64)) * (8 : BitVec 64)) = stk + BitVec.ofNat 64 (24 * st.length) ∧
      stk + (((top * (3 : BitVec 64)) + (1 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (24 * st.length + 8) ∧
      stk + (((top * (3 : BitVec 64)) + (2 : BitVec 64)) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (24 * st.length + 16) ∧
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
        cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
        (bytes stk (bytes64 (lkTriWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m := by
  have htwLen : (lkTriWords st).length = 3 * st.length := lkTriWords_length st
  obtain ⟨v0, hsp0⟩ := bytes_u64_push_split (stk := stk) (xs := lkTriWords st) (tail := tail)
    (F := G) (by omega) (by rw [htwLen]; omega) hm
  rw [show 8 * (lkTriWords st).length = 24 * st.length by rw [htwLen]; omega,
    show 8 * ((lkTriWords st).length + 1) = 24 * st.length + 8 by rw [htwLen]; omega] at hsp0
  have ht1 : 8 ≤ (tail.drop 8).length := by rw [List.length_drop]; omega
  rw [bytes_prefix (stk + BitVec.ofNat 64 (24 * st.length + 8)) (tail.drop 8) 8 ht1
    (by rw [List.length_drop]; omega), List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 8 + 8 = 24 * st.length + 16 by omega] at hsp0
  obtain ⟨v1, hsp1⟩ := sep_ex_l.mp (sep_mono
    (P' := fun m' => ∃ v : BitVec 64, cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v m')
    (fun _ h => bytes8_to_cell64 (List.length_take_of_le ht1) h) (by fperm hsp0 :
      (bytes (stk + BitVec.ofNat 64 (24 * st.length + 8)) ((tail.drop 8).take 8) ⋆
        (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆ bytes stk (bytes64 (lkTriWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * st.length + 16)) (tail.drop 16) ⋆ G)) m))
  have ht2 : 8 ≤ (tail.drop 16).length := by rw [List.length_drop]; omega
  rw [bytes_prefix (stk + BitVec.ofNat 64 (24 * st.length + 16)) (tail.drop 16) 8 ht2
    (by rw [List.length_drop]; omega), List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 24 * st.length + 16 + 8 = 24 * (st.length + 1) by omega] at hsp1
  obtain ⟨v2, hsp2⟩ := sep_ex_l.mp (sep_mono
    (P' := fun m' => ∃ v : BitVec 64, cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v m')
    (fun _ h => bytes8_to_cell64 (List.length_take_of_le ht2) h) (by fperm hsp1 :
      (bytes (stk + BitVec.ofNat 64 (24 * st.length + 16)) ((tail.drop 16).take 8) ⋆
        (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆
         cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
         bytes stk (bytes64 (lkTriWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m))
  exact ⟨v0, v1, v2, by rw [triAddr0 stk top htopLt, hstlen],
    by rw [triAddr1 stk top htopLt, hstlen], by rw [triAddr2 stk top htopLt, hstlen],
    by fperm hsp2⟩

theorem lkTriBufPushFinish {stk : BitVec 64} {rawCap : Nat} {x : LkEqItem}
    {st : List LkEqItem} {tail : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (htail24 : 24 ≤ tail.length) (htotLen : 24 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) x.w0 ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) x.w1 ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) x.w2 ⋆
      (bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m) :
    (bytes stk (bytes64 (lkTriWords (st ++ [x])) ++ tail.drop 24) ⋆ G) m := by
  rw [lkTriBuf_eq stk x st (tail.drop 24) (by rw [List.length_drop]; omega)]; fperm hm

abbrev eq2Op2 {rs : List Ty} (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ ⟨c, (a, b, ())⟩ k

abbrev eq2Cmp64 {rs : List Ty} (o : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ ⟨OpCode.cmp o i64 Ty.bool rfl, (a, b, ())⟩ k

abbrev eq2Cmp32 {rs : List Ty} (o : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ ⟨OpCode.cmp o i32 Ty.bool rfl, (a, b, ())⟩ k

abbrev eq2PushMarkExpr {rs : List Ty} (stk top ca cb : BitVec 64)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  eq2Op2 (.mul i64) (Arg.var top) (Arg.imm 3) fun p1 =>
  eq2Op2 (.mul i64) (Arg.var p1.fst) (Arg.imm 8) fun p2 =>
  eq2Op2 (.add i64) (Arg.var stk) (Arg.var p2.fst) fun p3 =>
  .store (t := i64) (Arg.var ca) (Arg.var p3.fst)
    (eq2Op2 (.add i64) (Arg.var p1.fst) (Arg.imm 1) fun p4 =>
     eq2Op2 (.mul i64) (Arg.var p4.fst) (Arg.imm 8) fun p5 =>
     eq2Op2 (.add i64) (Arg.var stk) (Arg.var p5.fst) fun p6 =>
     .store (t := i64) (Arg.var cb) (Arg.var p6.fst)
       (eq2Op2 (.add i64) (Arg.var p1.fst) (Arg.imm 2) fun p7 =>
        eq2Op2 (.mul i64) (Arg.var p7.fst) (Arg.imm 8) fun p8 =>
        eq2Op2 (.add i64) (Arg.var stk) (Arg.var p8.fst) fun p9 =>
        .store (t := i64) (Arg.imm 1) (Arg.var p9.fst)
          (eq2Op2 (.add i64) (Arg.var top) (Arg.imm 1) k)))

abbrev eq2PushPairGetExpr {rs : List Ty} (stk top ca cb : BitVec 64) (idx : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont rs) : Expr Val Cont rs :=
  eq2Op2 (.mul i64) (Arg.var top) (Arg.imm 3) fun p1 =>
  eq2Op2 (.mul i64) (Arg.var p1.fst) (Arg.imm 8) fun p2 =>
  eq2Op2 (.add i64) (Arg.var stk) (Arg.var p2.fst) fun p3 =>
  .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var ca, Arg.imm idx, ()) fun p4 =>
  .store (t := i64) (Arg.var p4.fst) (Arg.var p3.fst)
    (eq2Op2 (.add i64) (Arg.var p1.fst) (Arg.imm 1) fun p5 =>
     eq2Op2 (.mul i64) (Arg.var p5.fst) (Arg.imm 8) fun p6 =>
     eq2Op2 (.add i64) (Arg.var stk) (Arg.var p6.fst) fun p7 =>
     .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var cb, Arg.imm idx, ()) fun p8 =>
     .store (t := i64) (Arg.var p8.fst) (Arg.var p7.fst)
       (eq2Op2 (.add i64) (Arg.var p1.fst) (Arg.imm 2) fun p9 =>
        eq2Op2 (.mul i64) (Arg.var p9.fst) (Arg.imm 8) fun p10 =>
        eq2Op2 (.add i64) (Arg.var stk) (Arg.var p10.fst) fun p11 =>
        .store (t := i64) (Arg.imm 0) (Arg.var p11.fst)
          (eq2Op2 (.add i64) (Arg.var top) (Arg.imm 1) k)))

abbrev eq2ReallocAddExpr {rs : List Ty} (rt cap stk top : BitVec 64) (k : Nat)
    (oomE : Expr Val Cont rs) (resA doneA : Arg Val i32)
    (Jre : Cont [i64, i64, i32, i32]) : Expr Val Cont rs :=
  eq2Op2 (.add i64) (Arg.var top) (Arg.imm (BitVec.ofNat 64 k)) fun p1 =>
  eq2Cmp64 .ugt (Arg.var p1.fst) (Arg.var cap) fun p2 =>
  .jnz (Arg.var p2.fst)
    (eq2Op2 (.shl i64) (Arg.var cap) (Arg.imm 1) fun p3 =>
     eq2Op2 (.add i64) (Arg.var p3.fst) (Arg.imm (BitVec.ofNat 64 k)) fun p4 =>
     eq2Cmp64 .ule (Arg.var p4.fst) (Arg.var cap) fun p5 =>
     .jnz (Arg.var p5.fst) oomE
       (eq2Cmp64 .ugt (Arg.var p4.fst) (Arg.imm 0x01000000) fun p6 =>
        .jnz (Arg.var p6.fst) oomE
          (eq2Op2 (.mul i64) (Arg.var p4.fst) (Arg.imm 24) fun p7 =>
           .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
             (Arg.var rt, Arg.var stk, Arg.var p7.fst, ()) fun p8 =>
           eq2Cmp64 .eq (Arg.var p8.fst) (Arg.imm 0) fun p9 =>
           .jnz (Arg.var p9.fst) oomE
             (.jump Jre (Arg.var p4.fst, Arg.var p8.fst, resA, doneA, ())))))
    (.jump Jre (Arg.var cap, Arg.var stk, resA, doneA, ()))

abbrev eq2ReallocEqExpr {rs : List Ty} (rt cap stk top : BitVec 64)
    (oomE : Expr Val Cont rs) (resA doneA : Arg Val i32)
    (Jre : Cont [i64, i64, i32, i32]) : Expr Val Cont rs :=
  eq2Cmp64 .eq (Arg.var top) (Arg.var cap) fun p1 =>
  .jnz (Arg.var p1.fst)
    (eq2Op2 (.shl i64) (Arg.var cap) (Arg.imm 1) fun p2 =>
     eq2Cmp64 .ule (Arg.var p2.fst) (Arg.var cap) fun p3 =>
     .jnz (Arg.var p3.fst) oomE
       (eq2Cmp64 .ugt (Arg.var p2.fst) (Arg.imm 0x01000000) fun p4 =>
        .jnz (Arg.var p4.fst) oomE
          (eq2Op2 (.mul i64) (Arg.var p2.fst) (Arg.imm 24) fun p5 =>
           .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
             (Arg.var rt, Arg.var stk, Arg.var p5.fst, ()) fun p6 =>
           eq2Cmp64 .eq (Arg.var p6.fst) (Arg.imm 0) fun p7 =>
           .jnz (Arg.var p7.fst) oomE
             (.jump Jre (Arg.var p2.fst, Arg.var p6.fst, resA, doneA, ())))))
    (.jump Jre (Arg.var cap, Arg.var stk, resA, doneA, ()))

local macro "eq2_op3" : tactic =>
  `(tactic| rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val] <;>
    rw [wp] <;> dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val])

/-- Executes the 3-word push of a deferred memoization marker `(pa, pb, 1)` onto `stk`. -/
theorem lkTriBufPushMarkStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stk top pa pb : BitVec 64} {ea eb : LkExpr} {rawCap : Nat}
    {st : List LkEqItem} {tail : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 59)
    (htail24 : 24 ≤ tail.length) (htotLen : 24 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm : (bytes stk (bytes64 (lkTriWords st) ++ tail) ⋆ G) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ m',
      (bytes stk (bytes64 (lkTriWords (st ++ [.mark pa pb ea eb])) ++ tail.drop 24) ⋆ G) m' →
      wp Γ Q X (k (top + 1#64, ())) m') :
    wp Γ Q X (eq2PushMarkExpr stk top pa pb k) m := by
  obtain ⟨v0, v1, v2, ha0, ha1, ha2, hsp⟩ := lkTriBufPushPrep hstlen htopLt htail24 htotLen hfit hm
  dsimp only [eq2PushMarkExpr, eq2Op2]; eq2_op3; rw [wp]; dsimp only [vals, Arg.val]
  refine store_cell64_step _ pa (by fperm hsp :
    (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
       bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m)
    ha0 fun m1 hm1 => ?_
  eq2_op3; rw [wp]; dsimp only [vals, Arg.val]
  refine store_cell64_step _ pb (by fperm hm1 :
    (cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) pa ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
       bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m1)
    ha1 fun m2 hm2 => ?_
  eq2_op3; rw [wp]; dsimp only [vals, Arg.val]
  refine store_cell64_step _ 1#64 (by fperm hm2 :
    (cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) pa ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) pb ⋆
       bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m2)
    ha2 fun m3 hm3 => ?_
  rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact hk m3 (lkTriBufPushFinish (x := .mark pa pb ea eb) htail24 htotLen hfit
    (by dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2]; fperm hm3))

/-- Executes the 3-word push of a child pair `(lk_ctor_get(ca, idx), lk_ctor_get(cb, idx), 0)`. -/
theorem lkTriBufPushPairGetStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt psRaw stk top ca cb va vb off : BitVec 64} {idx : BitVec 32} {ea eb : LkExpr}
    {regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {RA RB : Mem 64 → Prop} {mR m : Mem 64}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoffA : ca + 8#64 + (idx.setWidth 64 <<< 3) = ca + off)
    (hoffB : cb + 8#64 + (idx.setWidth 64 <<< 3) = cb + off)
    (hcA : (cell64 (ca + off) va ⋆ RA) mR) (hcB : (cell64 (cb + off) vb ⋆ RB) mR)
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 59)
    (htail24 : 24 ≤ tail.length) (htotLen : 24 * st.length + tail.length = stkCap)
    (hfit : stk.toNat + stkCap < 2 ^ 64)
    (hm : eqStkMem rt psRaw stk regs live0 psCap stkCap pb
      (bytes64 (lkTriWords st) ++ tail) mR m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ m',
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb
        (bytes64 (lkTriWords (st ++ [.pair va vb ea eb])) ++ tail.drop 24) mR m' →
      wp Γ Q X (k (top + 1#64, ())) m') :
    wp Γ Q X (eq2PushPairGetExpr stk top ca cb idx k) m := by
  let G := MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ Eq mR
  obtain ⟨v0, v1, v2, ha0, ha1, ha2, hsp⟩ :=
    lkTriBufPushPrep (G := G) hstlen htopLt htail24 htotLen hfit
      (by unfold eqStkMem at hm; dsimp only [G]; fperm hm)
  dsimp only [eq2PushPairGetExpr, eq2Op2]; eq2_op3
  refine eq2_wpGet hGet hoffA hcA (eqStkMem_R hm) ?_
  rw [wp]; dsimp only [vals, Arg.val]
  refine store_cell64_step _ va (by fperm hsp :
    (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) v0 ⋆
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
       bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m)
    ha0 fun m1 hm1 => ?_
  eq2_op3
  have hm1R : ((cell64 (stk + BitVec.ofNat 64 (24 * st.length)) va ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
      cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
      bytes stk (bytes64 (lkTriWords st)) ⋆
      bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆
      MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem) ⋆ Eq mR) m1 := by
    dsimp only [G] at hm1; fperm hm1
  refine eq2_wpGet hGet hoffB hcB hm1R ?_
  rw [wp]; dsimp only [vals, Arg.val]
  refine store_cell64_step _ vb (by fperm hm1 :
    (cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) v1 ⋆
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) va ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
       bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m1)
    ha1 fun m2 hm2 => ?_
  eq2_op3; rw [wp]; dsimp only [vals, Arg.val]
  refine store_cell64_step _ 0#64 (by fperm hm2 :
    (cell64 (stk + BitVec.ofNat 64 (24 * st.length + 16)) v2 ⋆
      (cell64 (stk + BitVec.ofNat 64 (24 * st.length)) va ⋆
       cell64 (stk + BitVec.ofNat 64 (24 * st.length + 8)) vb ⋆
       bytes stk (bytes64 (lkTriWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (24 * (st.length + 1))) (tail.drop 24) ⋆ G)) m2)
    ha2 fun m3 hm3 => ?_
  rw [wp]; dsimp only [Op.wp, OpCode.wp, lift2, vals, Arg.val]
  have hm3' := lkTriBufPushFinish (G := G) (x := .pair va vb ea eb) htail24 htotLen hfit
    (by dsimp only [LkEqItem.w0, LkEqItem.w1, LkEqItem.w2]; fperm hm3)
  exact hk m3 (by unfold eqStkMem; dsimp only [G] at hm3'; fperm hm3')

private theorem lkTriReallocArithK {cap : BitVec 64} {k : Nat}
    (hk : k ≤ 4) (hcapPos : 0 < cap.toNat) (hcapLe : cap.toNat ≤ 0x01000000) :
    let ncap := (cap <<< (1 : BitVec 64)) + BitVec.ofNat 64 k
    ncap.toNat = 2 * cap.toNat + k ∧ ncap.ule cap = false ∧
    (ncap * 24#64).toNat = 24 * (2 * cap.toNat + k) ∧ ncap * 24#64 ≠ 0#64 := by
  dsimp only
  have hsh : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hncap : ((cap <<< (1 : BitVec 64)) + BitVec.ofNat 64 k).toNat = 2 * cap.toNat + k := by
    rw [BitVec.toNat_add, hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hsz : (((cap <<< (1 : BitVec 64)) + BitVec.ofNat 64 k) * 24#64).toNat =
      24 * (2 * cap.toNat + k) := by
    rw [BitVec.toNat_mul, hncap, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mul_comm _ 24, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have := congrArg BitVec.toNat h; rw [hsz] at this; simp at this; omega⟩

private theorem lkTriReallocCall {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top ncap : BitVec 64} {need : Nat}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mR m1 : Mem 64} {oomE : Expr Val Cont rs} {resV doneV : BitVec 32}
    {Jre : Cont [i64, i64, i32, i32]}
    (hwf : EqStkWf regs0 regs1 live0 psRaw cap stk top psCap stkCap pb st tail)
    (hm1 : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
      (bytes64 (lkTriWords st) ++ tail) mR m1)
    (hncapLe : ncap.toNat ≤ 0x01000000) (hncapPos : 0 < ncap.toNat)
    (hneedLe : top.toNat + need ≤ ncap.toNat)
    (hnewSz : (ncap * 24#64).toNat = 24 * ncap.toNat) (hnewSzNe : ncap * 24#64 ≠ 0#64)
    (hOom : ∀ m', eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
        (bytes64 (lkTriWords st) ++ tail) mR m' → wp Γ Q X oomE m')
    (hOk : ∀ cap' stk' regs2 stkCap' tail' m2,
      EqStkWf regs0 regs2 live0 psRaw cap' stk' top psCap stkCap' pb st tail' →
      top.toNat + need ≤ cap'.toNat →
      eqStkMem rt psRaw stk' regs2 live0 psCap stkCap' pb
        (bytes64 (lkTriWords st) ++ tail') mR m2 →
      Jre (cap', stk', resV, doneV, ()) m2) :
    ∃ P E, Γ "c0_mheap_realloc" [i64, i64, i64] [i64] (rt, stk, ncap * 24, ()) m1 P E ∧
      (∀ (r : Tup Val [i64]) (m' : Mem 64), P r m' →
        (decide (r.fst = 0) = true → wp Γ Q X oomE m') ∧
        (decide (r.fst = 0) = false → Jre (ncap, r.fst, resV, doneV, ()) m')) ∧
      ∀ g cs xs m', E g cs xs m' → X g cs xs m' := by
  refine ⟨_, _, hRealloc _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => False.elim h⟩
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hwf.stk0]
  refine ⟨regs1, eqStkLive live0 psRaw psCap stk stkCap pb, pb.mem ⋆ Eq mR, stkCap,
    bytes64 (lkTriWords st) ++ tail, eqStkLive_stk_some hwf.pbWf, hwf.bsLen,
    by unfold eqStkMem at hm1; fperm hm1, ?_⟩
  split; · rename_i hz; exact absurd hz hnewSzNe
  · rintro np m2 (⟨rfl, _, hm2⟩ | ⟨regs2, newCap, bs', hgeom2, hnp0, _, hnewLe, _, _, _,
      hfit', hnoneNp, hbsLen', hpre', hm2⟩)
    · exact eq2_cmp_t (by decide) (hOom m2 (by unfold eqStkMem; fperm hm2))
    · obtain ⟨hnePS', hliveNp, hpbWf', hliveEq⟩ :=
        eqStkLive_realloc hwf.nePS hwf.liveStk hwf.pbWf hnoneNp
      rw [hliveEq] at hm2
      have htwLen : 8 * (lkTriWords st).length = 24 * st.length := by rw [lkTriWords_length]; omega
      have hnewLe' : 24 * ncap.toNat ≤ newCap := by
        change (ncap * 24#64).toNat ≤ newCap at hnewLe; rwa [hnewSz] at hnewLe
      have hbsEq : bs' = bytes64 (lkTriWords st) ++ bs'.drop (24 * st.length) := by
        have := hwf.totLen; have := hwf.stLen; have := hwf.topLe
        rw [← htwLen]; exact bytes_u64_realloc_eq hpre' (by omega)
          (by change _ ≤ (ncap * 24#64).toNat; rw [hnewSz]; omega)
      rw [hbsEq] at hm2
      exact eq2_cmp_f (decide_eq_false hnp0)
        (hOk ncap np regs2 newCap (bs'.drop (24 * st.length)) m2
          ⟨SameRegionsGeom.trans hwf.geom hgeom2, hnp0, hnePS', hliveNp, hpbWf', hwf.stLen,
            by omega, hncapPos, hncapLe, hnewLe',
            by rw [List.length_drop, hbsLen']; have := hwf.stLen; omega, hfit'⟩
          hneedLe (by unfold eqStkMem; fperm hm2))

/-- 3-word stack realloc helper for `if (top + k > cap) { ncap = (cap << 1) + k; ... }`. -/
theorem lkTriBufReallocAdd {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top : BitVec 64} {k : Nat}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mR m1 : Mem 64} {oomE : Expr Val Cont rs} {resArg doneArg : Arg Val i32}
    {Jre : Cont [i64, i64, i32, i32]} (hk : k ≤ 4)
    (hwf : EqStkWf regs0 regs1 live0 psRaw cap stk top psCap stkCap pb st tail)
    (hm1 : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
      (bytes64 (lkTriWords st) ++ tail) mR m1)
    (hOom : ∀ m', eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
        (bytes64 (lkTriWords st) ++ tail) mR m' → wp Γ Q X oomE m')
    (hOk : ∀ cap' stk' regs2 stkCap' tail' m2,
      EqStkWf regs0 regs2 live0 psRaw cap' stk' top psCap stkCap' pb st tail' →
      top.toNat + k ≤ cap'.toNat →
      eqStkMem rt psRaw stk' regs2 live0 psCap stkCap' pb
        (bytes64 (lkTriWords st) ++ tail') mR m2 →
      Jre (cap', stk', resArg.val, doneArg.val, ()) m2) :
    wp Γ Q X (eq2ReallocAddExpr rt cap stk top k oomE resArg doneArg Jre) m1 := by
  have htopK : (top + BitVec.ofNat 64 k).toNat = top.toNat + k := by
    have := hwf.topLe; have := hwf.capLe
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  dsimp only [eq2ReallocAddExpr, eq2Op2, eq2Cmp64, wp, Op.wp, OpCode.wp, lift2, liftCmp,
    CmpOp.evalBits, vals, Arg.val]
  by_cases hgrow : cap.toNat < top.toNat + k
  · have hltT : cap.ult (top + BitVec.ofNat 64 k) = true := by
      unfold BitVec.ult; rw [htopK, decide_eq_true_eq]; exact hgrow
    refine eq2_cmp_t hltT ?_
    obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ := lkTriReallocArithK hk hwf.capPos hwf.capLe
    let ncap := (cap <<< (1 : BitVec 64)) + BitVec.ofNat 64 k
    refine eq2_cmp_f hncapUleF ?_
    by_cases hbig : 0x01000000 < ncap.toNat
    · have hugtT : (0x01000000#64 : BitVec 64).ult ncap = true := by
        unfold BitVec.ult; rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl,
          decide_eq_true_eq]; exact hbig
      exact eq2_cmp_t hugtT (hOom m1 hm1)
    · have hugtF : (0x01000000#64 : BitVec 64).ult ncap = false := by
        unfold BitVec.ult; rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl,
          decide_eq_false_iff_not]; exact hbig
      refine eq2_cmp_f hugtF ?_
      exact lkTriReallocCall (ncap := ncap) hRealloc hwf hm1 (by omega)
        (by dsimp only [ncap]; rw [hncap]; have := hwf.capPos; omega)
        (by dsimp only [ncap]; rw [hncap]; have := hwf.topLe; omega)
        (by dsimp only [ncap]; rw [hncap]; exact hnewSz) hnewSzNe hOom hOk
  · have hltF : cap.ult (top + BitVec.ofNat 64 k) = false := by
      unfold BitVec.ult; rw [htopK, decide_eq_false_iff_not]; exact hgrow
    exact eq2_cmp_f hltF (hOk cap stk regs1 stkCap tail m1 hwf (by omega) hm1)

/-- 3-word stack realloc helper for `if (top == cap) { ncap = cap << 1; ... }`. -/
theorem lkTriBufReallocEq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top : BitVec 64}
    {regs0 regs1 : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mR m1 : Mem 64} {oomE : Expr Val Cont rs} {resArg doneArg : Arg Val i32}
    {Jre : Cont [i64, i64, i32, i32]}
    (hwf : EqStkWf regs0 regs1 live0 psRaw cap stk top psCap stkCap pb st tail)
    (hm1 : eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
      (bytes64 (lkTriWords st) ++ tail) mR m1)
    (hOom : ∀ m', eqStkMem rt psRaw stk regs1 live0 psCap stkCap pb
        (bytes64 (lkTriWords st) ++ tail) mR m' → wp Γ Q X oomE m')
    (hOk : ∀ cap' stk' regs2 stkCap' tail' m2,
      EqStkWf regs0 regs2 live0 psRaw cap' stk' top psCap stkCap' pb st tail' →
      top.toNat + 1 ≤ cap'.toNat →
      eqStkMem rt psRaw stk' regs2 live0 psCap stkCap' pb
        (bytes64 (lkTriWords st) ++ tail') mR m2 →
      Jre (cap', stk', resArg.val, doneArg.val, ()) m2) :
    wp Γ Q X (eq2ReallocEqExpr rt cap stk top oomE resArg doneArg Jre) m1 := by
  dsimp only [eq2ReallocEqExpr, eq2Op2, eq2Cmp64, wp, Op.wp, OpCode.wp, lift2, liftCmp,
    CmpOp.evalBits, vals, Arg.val]
  by_cases heq : top = cap
  · subst heq; refine eq2_cmp_t (beq_self_eq_true top) ?_
    have hsh : (top <<< (1 : BitVec 64)).toNat = 2 * top.toNat := by
      have := hwf.capLe
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have hnewSz : ((top <<< (1 : BitVec 64)) * 24#64).toNat = 24 * (2 * top.toNat) := by
      have := hwf.capLe
      rw [BitVec.toNat_mul, hsh, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mul_comm _ 24, Nat.mod_eq_of_lt (by omega)]
    have hnewSzNe : (top <<< (1 : BitVec 64)) * 24#64 ≠ 0#64 := fun h => by
      have ht := congrArg BitVec.toNat h; rw [hnewSz] at ht; have := hwf.capPos
      change 24 * (2 * top.toNat) = 0 at ht; omega
    let ncap := top <<< (1 : BitVec 64)
    have huleF : ncap.ule top = false := by
      have := hwf.capPos; unfold BitVec.ule; dsimp only [ncap]; rw [hsh]
      exact decide_eq_false (by omega)
    refine eq2_cmp_f huleF ?_
    by_cases hbig : 0x01000000 < ncap.toNat
    · have hugtT : (0x01000000#64 : BitVec 64).ult ncap = true := by
        unfold BitVec.ult; rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl,
          decide_eq_true_eq]; exact hbig
      exact eq2_cmp_t hugtT (hOom m1 hm1)
    · have hugtF : (0x01000000#64 : BitVec 64).ult ncap = false := by
        unfold BitVec.ult; rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000 from rfl,
          decide_eq_false_iff_not]; exact hbig
      refine eq2_cmp_f hugtF ?_
      exact lkTriReallocCall (ncap := ncap) hRealloc hwf hm1 (by omega)
        (by dsimp only [ncap]; rw [hsh]; have := hwf.capPos; omega)
        (by dsimp only [ncap]; rw [hsh]; have := hwf.capPos; omega)
        (by dsimp only [ncap]; rw [hsh]; exact hnewSz) hnewSzNe hOom hOk
  · refine eq2_cmp_f (beq_false_of_ne heq) ?_
    have hlt : top.toNat < cap.toNat := by
      have := hwf.topLe; have hne : top.toNat ≠ cap.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      omega
    exact hOk cap stk regs1 stkCap tail m1 hwf (by omega) hm1

/-! ## 5. Separation Field Pickers, Loop State, & Optional Memo-Push Helpers -/

theorem pk1_0 {H C0 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ D ⋆ R) m) : (C0 ⋆ (H ⋆ D ⋆ R)) m := by fperm h
theorem pk2_0 {H C0 C1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ D ⋆ R) m) : (C0 ⋆ (H ⋆ C1 ⋆ D ⋆ R)) m := by fperm h
theorem pk2_1 {H C0 C1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ D ⋆ R) m) : (C1 ⋆ (H ⋆ C0 ⋆ D ⋆ R)) m := by fperm h
theorem pk3_0 {H C0 C1 C2 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ R) m) : (C0 ⋆ (H ⋆ C1 ⋆ C2 ⋆ D ⋆ R)) m := by fperm h
theorem pk3_1 {H C0 C1 C2 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ R) m) : (C1 ⋆ (H ⋆ C0 ⋆ C2 ⋆ D ⋆ R)) m := by fperm h
theorem pk3_2 {H C0 C1 C2 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ R) m) : (C2 ⋆ (H ⋆ C0 ⋆ C1 ⋆ D ⋆ R)) m := by fperm h
theorem pkB3_0 {H C0 C1 C2 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ B ⋆ R) m) : (C0 ⋆ (H ⋆ C1 ⋆ C2 ⋆ D ⋆ B ⋆ R)) m := by fperm h
theorem pkB3_1 {H C0 C1 C2 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ B ⋆ R) m) : (C1 ⋆ (H ⋆ C0 ⋆ C2 ⋆ D ⋆ B ⋆ R)) m := by fperm h
theorem pkB3_2 {H C0 C1 C2 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ B ⋆ R) m) : (C2 ⋆ (H ⋆ C0 ⋆ C1 ⋆ D ⋆ B ⋆ R)) m := by fperm h
theorem pkB3_bi {H C0 C1 C2 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ B ⋆ R) m) : (H ⋆ B ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ R)) m := by fperm h
theorem pkB4_0 {H C0 C1 C2 C3 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R) m) : (C0 ⋆ (H ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R)) m := by
  fperm h
theorem pkB4_1 {H C0 C1 C2 C3 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R) m) : (C1 ⋆ (H ⋆ C0 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R)) m := by
  fperm h
theorem pkB4_2 {H C0 C1 C2 C3 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R) m) : (C2 ⋆ (H ⋆ C0 ⋆ C1 ⋆ C3 ⋆ D ⋆ B ⋆ R)) m := by
  fperm h
theorem pkB4_3 {H C0 C1 C2 C3 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R) m) : (C3 ⋆ (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ D ⋆ B ⋆ R)) m := by
  fperm h
theorem pkB4_nd {H C0 C1 C2 C3 D B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ B ⋆ R) m) : (H ⋆ B ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ D ⋆ R)) m := by
  fperm h

structure EqActive (rt psRaw : BitVec 64) (cmpBi target : Bool)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
    (regs0 : List RegionEntry) (live0 : AllocMap) (psCap : Nat) (mR : Mem 64)
    (cap stk top ca cb : BitVec 64) (curA curB : LkExpr) (st : List LkEqItem)
    (regs : List RegionEntry) (stkCap : Nat) (pb : EqPsetBuf psRaw psCap)
    (tail : List UInt8) (m : Mem 64) : Prop where
  wf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail
  psetOk : PsetEqInv cmpBi NatAt IntAt mR pb
  memA : lkExprMemAt NatAt IntAt mR curA ca
  memB : lkExprMemAt NatAt IntAt mR curB cb
  stMem : EqStackMem NatAt IntAt mR st
  marksOk : LkEqMarksOk cmpBi (curA.eqWith cmpBi curB) st
  pairsEq : (curA.eqWith cmpBi curB && lkEqPairsOk cmpBi st) = target
  mem : eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tail) mR m

abbrev EqLoopSt (psRaw : BitVec 64) (psCap : Nat) :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
    LkExpr × LkExpr × List LkEqItem × List RegionEntry × Nat × EqPsetBuf psRaw psCap × List UInt8

@[expose] def EqLoopMeas {psRaw : BitVec 64} {psCap : Nat} (s : EqLoopSt psRaw psCap) : Nat :=
  let (_, _, _, _, _, _, done, curA, curB, st, _, _, _, _) := s
  if done ≠ 0#32 then 0 else lkExprSize curA + lkExprSize curB + lkEqStackWeight st + 1

@[expose] def EqLoopInv (rt psRaw : BitVec 64) (cmpBi target : Bool)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
    (regs0 : List RegionEntry) (live0 : AllocMap) (psCap : Nat) (mR : Mem 64)
    (s : EqLoopSt psRaw psCap) (m : Mem 64) : Prop :=
  let (cap, stk, top, ca, cb, res, done, curA, curB, st, regs, stkCap, pb, tail) := s
  if done = 0#32 then
    EqActive rt psRaw cmpBi target NatAt IntAt regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m
  else
    EqBrkInv regs0 live0 psRaw psCap target stk res regs stkCap pb tail ∧
    eqStkMem rt psRaw stk regs live0 psCap stkCap pb tail mR m

/-- Shared WP step for `if (memo != 0) { pushMark(ca, cb); top += 1; }` given `top + need ≤ cap`. -/
theorem eq2OptPushMarkAdd_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt psRaw cap stk top ca cb : BitVec 64} {memo : BitVec 32} {ea eb : LkExpr}
    {need : Nat} {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mR m : Mem 64} {Jm : Cont [i64]}
    (hneed : 1 ≤ need) (htopNeed : top.toNat + need ≤ cap.toNat)
    (hwf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hm : eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tail) mR m)
    (hOk : ∀ topM stM tailM m',
      EqStkWf regs0 regs live0 psRaw cap stk topM psCap stkCap pb stM tailM →
      topM.toNat + (need - 1) ≤ cap.toNat →
      stM = st ++ (if memo != 0#32 then [.mark ca cb ea eb] else []) →
      eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords stM) ++ tailM) mR m' →
      Jm (topM, ()) m') :
    wp Γ Q X (eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
      .jnz (Arg.var pm.fst)
        (eq2PushMarkExpr stk top ca cb fun p => .jump Jm (Arg.var p.fst, ()))
        (.jump Jm (Arg.var top, ()))) m := by
  dsimp only [eq2Cmp32]
  rw [wp]; dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
  rw [wp]; dsimp only [vals, Arg.val]
  by_cases hm0 : memo = 0#32
  · subst hm0; exact eq2_cmp_f (by decide) (hOk top st tail m hwf (by omega) (by simp) hm)
  · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
    have htopLt : top.toNat < 2 ^ 59 := by have := hwf.capLe; omega
    have htail24 : 24 ≤ tail.length := by
      have := hwf.totLen; have := hwf.stLen; have := hwf.stkCapLe; omega
    let G := MultiHeapInv rt regs (eqStkLive live0 psRaw psCap stk stkCap pb) ⋆ pb.mem ⋆ Eq mR
    refine lkTriBufPushMarkStep (G := G) (ea := ea) (eb := eb)
      hwf.stLen htopLt htail24 hwf.totLen hwf.stkFit
      (by unfold eqStkMem at hm; dsimp only [G]; fperm hm) fun m' hm' => ?_
    have htop1 : (top + 1#64).toNat = top.toNat + 1 := bv64_add1_toNat (by omega)
    have hwfM : EqStkWf regs0 regs live0 psRaw cap stk (top + 1#64) psCap stkCap pb
        (st ++ [.mark ca cb ea eb]) (tail.drop 24) :=
      ⟨hwf.geom, hwf.stk0, hwf.nePS, hwf.liveStk, hwf.pbWf, by simp [hwf.stLen, htop1],
       by rw [htop1]; omega, hwf.capPos, hwf.capLe, hwf.stkCapLe,
       by simp [List.length_drop]; have := hwf.totLen; omega, hwf.stkFit⟩
    exact hOk (top + 1#64) (st ++ [.mark ca cb ea eb]) (tail.drop 24) m' hwfM
      (by rw [htop1]; omega) (by simp [bne_iff_ne.mpr hm0])
      (by unfold eqStkMem; dsimp only [G] at hm'; fperm hm')

/-- Shared WP step for `if (memo != 0) { if (top == cap) realloc; pushMark(ca, cb); }`
(used in `mdata` and `proj`). -/
theorem eq2OptPushMarkEq_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top ca cb : BitVec 64} {res done memo : BitVec 32} {ea eb : LkExpr}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {st : List LkEqItem} {tail : List UInt8}
    {mR m : Mem 64} {oomE : Expr Val Cont rs} {Jm : Cont [i64, i64, i64, i32, i32]}
    (hwf : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hm : eqStkMem rt psRaw stk regs live0 psCap stkCap pb (bytes64 (lkTriWords st) ++ tail) mR m)
    (hOom : ∀ m', eqStkMem rt psRaw stk regs live0 psCap stkCap pb
        (bytes64 (lkTriWords st) ++ tail) mR m' → wp Γ Q X oomE m')
    (hOk : ∀ cap' stk' top' st' regs' stkCap' tail' m',
      EqStkWf regs0 regs' live0 psRaw cap' stk' top' psCap stkCap' pb st' tail' →
      st' = st ++ (if memo != 0#32 then [.mark ca cb ea eb] else []) →
      eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
        (bytes64 (lkTriWords st') ++ tail') mR m' →
      Jm (cap', stk', top', res, done, ()) m') :
    wp Γ Q X (eq2Cmp32 .ne (Arg.var memo) (Arg.imm 0) fun pm =>
      .jnz (Arg.var pm.fst)
        (.group (sig := [[i64, i64, i32, i32]])
          (fun _ => .cons (fun pg =>
            eq2PushMarkExpr pg.snd.fst top ca cb fun pt =>
            .jump Jm (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var pt.fst,
              Arg.var pg.snd.snd.fst, Arg.var pg.snd.snd.snd.fst, ())) .nil)
          fun Jg => eq2ReallocEqExpr rt cap stk top oomE (Arg.var res) (Arg.var done) Jg.fst)
        (.jump Jm (Arg.var cap, Arg.var stk, Arg.var top, Arg.var res, Arg.var done, ()))) m := by
  dsimp only [eq2Cmp32]
  rw [wp]; dsimp only [Op.wp, OpCode.wp, liftCmp, CmpOp.evalBits, vals, Arg.val]
  rw [wp]; dsimp only [vals, Arg.val]
  by_cases hm0 : memo = 0#32
  · subst hm0; exact eq2_cmp_f (by decide)
      (hOk cap stk top st regs stkCap tail m hwf (by simp) hm)
  · refine eq2_cmp_t (bne_iff_ne.mpr hm0) ?_
    refine wp_join_state (ts := [i64, i64, i32, i32])
      (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
      (fun s => (s.1, s.2.1, res, done, ()))
      (fun s m3 =>
        let (cap', stk', regs', stkCap', tail') := s
        EqStkWf regs0 regs' live0 psRaw cap' stk' top psCap stkCap' pb st tail' ∧
        top.toNat + 1 ≤ cap'.toNat ∧
        eqStkMem rt psRaw stk' regs' live0 psCap stkCap' pb
          (bytes64 (lkTriWords st) ++ tail') mR m3) ?_ fun Jg hJg => ?_
    · rintro _ ⟨cap', stk', regs', stkCap', tail'⟩ m3 ⟨hwf', htop1, hm3⟩
      have htopLt : top.toNat < 2 ^ 59 := by have := hwf'.capLe; omega
      have htail24 : 24 ≤ tail'.length := by
        have := hwf'.totLen; have := hwf'.stLen; have := hwf'.stkCapLe; omega
      let G := MultiHeapInv rt regs' (eqStkLive live0 psRaw psCap stk' stkCap' pb) ⋆ pb.mem ⋆ Eq mR
      refine lkTriBufPushMarkStep (G := G) (ea := ea) (eb := eb)
        hwf'.stLen htopLt htail24 hwf'.totLen hwf'.stkFit
        (by unfold eqStkMem at hm3; dsimp only [G]; fperm hm3) fun m4 hm4 => ?_
      have htop1' : (top + 1#64).toNat = top.toNat + 1 := bv64_add1_toNat (by omega)
      have hwfM : EqStkWf regs0 regs' live0 psRaw cap' stk' (top + 1#64) psCap stkCap' pb
          (st ++ [.mark ca cb ea eb]) (tail'.drop 24) :=
        ⟨hwf'.geom, hwf'.stk0, hwf'.nePS, hwf'.liveStk, hwf'.pbWf, by simp [hwf'.stLen, htop1'],
         by rw [htop1']; omega, hwf'.capPos, hwf'.capLe, hwf'.stkCapLe,
         by simp [List.length_drop]; have := hwf'.totLen; omega, hwf'.stkFit⟩
      exact hOk cap' stk' (top + 1#64) (st ++ [.mark ca cb ea eb]) regs' stkCap' (tail'.drop 24) m4
        hwfM (by simp [bne_iff_ne.mpr hm0])
        (by unfold eqStkMem; dsimp only [G] at hm4; fperm hm4)
    · exact lkTriBufReallocEq hRealloc hwf hm hOom
        fun cap' stk' regs' stkCap' tail' m3 hwf' htop1 hm3 =>
          hJg (cap', stk', regs', stkCap', tail') m3 ⟨hwf', htop1, hm3⟩

theorem EqStkWf.withGeom {regs0 regs regs' : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tail : List UInt8}
    (h : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hg : SameRegionsGeom regs regs') :
    EqStkWf regs0 regs' live0 psRaw cap stk top psCap stkCap pb st tail :=
  ⟨SameRegionsGeom.trans h.geom hg, h.stk0, h.nePS, h.liveStk, h.pbWf, h.stLen, h.topLe,
   h.capPos, h.capLe, h.stkCapLe, h.totLen, h.stkFit⟩

theorem EqStkWf.withPset {regs0 regs regs' : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb pb' : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tail : List UInt8}
    (h : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hg : SameRegionsGeom regs regs') (hpb : pb'.Wf live0 stk) :
    EqStkWf regs0 regs' live0 psRaw cap stk top psCap stkCap pb' st tail :=
  ⟨SameRegionsGeom.trans h.geom hg, h.stk0, h.nePS, h.liveStk, hpb, h.stLen, h.topLe,
   h.capPos, h.capLe, h.stkCapLe, h.totLen, h.stkFit⟩

theorem EqStkWf.push1 {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : EqPsetBuf psRaw psCap}
    {st : List LkEqItem} {tail : List UInt8} (x : LkEqItem)
    (h : EqStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (h1 : top.toNat + 1 ≤ cap.toNat) :
    EqStkWf regs0 regs live0 psRaw cap stk (top + 1#64) psCap stkCap pb
      (st ++ [x]) (tail.drop 24) := by
  have ht1 : (top + 1#64).toNat = top.toNat + 1 := bv64_add1_toNat (by have := h.capLe; omega)
  exact ⟨h.geom, h.stk0, h.nePS, h.liveStk, h.pbWf, by simp [h.stLen, ht1], by rw [ht1]; omega,
    h.capPos, h.capLe, h.stkCapLe,
    by simp [List.length_drop]; have := h.totLen; have := h.stLen; have := h.stkCapLe; omega,
    h.stkFit⟩

theorem eqStackMem_push {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {mR : Mem 64} {ca cb : BitVec 64} {curA curB : LkExpr} {st xs : List LkEqItem} {b : Bool}
    (hst : EqStackMem NatAt IntAt mR st) (ha : lkExprMemAt NatAt IntAt mR curA ca)
    (hb : lkExprMemAt NatAt IntAt mR curB cb) (hxs : EqStackMem NatAt IntAt mR xs) :
    EqStackMem NatAt IntAt mR (st ++ (if b then [.mark ca cb curA curB] else []) ++ xs) := by
  intro x hx; rw [List.mem_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact hst x hx
  · cases b <;> simp at hx; subst hx; exact ⟨ha, hb⟩
  · exact hxs x hx

theorem EqActive.toBrkFalse {rt psRaw cap stk top ca cb : BitVec 64} {cmpBi target : Bool}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {regs0 regs : List RegionEntry} {live0 : AllocMap} {psCap stkCap : Nat}
    {pb : EqPsetBuf psRaw psCap} {curA curB : LkExpr} {st : List LkEqItem} {tail : List UInt8}
    {mR m : Mem 64}
    (hAct : EqActive rt psRaw cmpBi target NatAt IntAt regs0 live0 psCap mR
      cap stk top ca cb curA curB st regs stkCap pb tail m)
    (hf : curA.eqWith cmpBi curB = false) :
    EqBrkInv regs0 live0 psRaw psCap target stk 0#32 regs stkCap pb
      (bytes64 (lkTriWords st) ++ tail) := by
  have htgF : target = false := by have := hAct.pairsEq; rw [hf] at this; simpa using this.symm
  exact hAct.wf.toBrk (Or.inl (by rw [htgF]; rfl))

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
